import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32217 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3514795) (lf 16778215474) (lf 286731)) (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965257) (lf 9372081032898448162936) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 9224119711366920847372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25839664226315) (lf 819734301515366416) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 91270269943828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731871803) (lf 115458251046926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119309428007049) (lf 918829986596020270) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 7822239238048180518958) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 141301337702450) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1126015363751493652) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609754) (lf 6862900443329807499280) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1468216364308684866) (lf 8855392018564662329398) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66527500509225) (lf 1107960283042856968) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506473) (lf 1098962979258777626) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 137452242026566) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 8855256896282189807644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1522266157712302146) (lf 891801246032773128) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511255) (lf 8560235083095773691916) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113810124955783) (lf 783709902542848024) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633258007) (lf 8043744273325080887326) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368537) (lf 108862456250390) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513306) (lf 180244) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738707979) (lf 963870381587218467) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 9298113871936450363438) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 17248878696) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 891802890870751254) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 8043681215233716191248) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 7896134307331279798330) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 108860778528776) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 9076897047244492931098) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261243017) (lf 3342711) (lf 9076843034835289964626) (lf 110512261243017)) (node (lf 11879702695) (lf 9298122869240100470812) (lf 11879702695) (lf 11879702695)) (node (lf 64327135158293) (lf 10805673996) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 747675606019391502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849072136) (lf 927827290380328988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7896026211044618059816) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 1107974029354909722) (lf 16846135515) (lf 16846135515)) (node (lf 16980353213) (lf 747687700647411732) (lf 16980353213) (lf 16980353213))) (node (node (lf 981886983952629915) (lf 1117002666804314179) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 7822257255745224917044) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 1157562557281550418) (lf 1810641) (lf 1810641)) (node (lf 3326231) (lf 13288128534) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 9371657641756916432920) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045320) (lf 9150512912042392404040) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 138554573095084) (lf 693631310173995020) (lf 138554573095084) (lf 138554573095084)) (node (lf 3424585) (lf 115459727441956) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 8043564129339985739806) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 1157516373229092878) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 7748371179367729233934) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243039678521868309) (lf 963857187447791646) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 67624059232307) (lf 9150512894450206359592) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820749) (lf 141298384650278) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 115454224252948) (lf 1056881) (lf 1056881))) (node (node (lf 8117414157133615939724) (lf 1135024762163740739) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 7896044233139708969014) (lf 1564833) (lf 1564833)) (node (lf 16443580645) (lf 78074452492296) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 90170288537626) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 9150548947436481200212) (lf 5436465223) (lf 5436465223)) (node (lf 1648386739964330030) (lf 84671790792716) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3539285) (lf 127554489745446) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1107994367903711282) (lf 1204357)) (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448521) (lf 134151224172660) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 1044912086343630860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43433863553039) (lf 918813493921603600) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9150422816960100646942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 141303619682324) (lf 5973385289) (lf 5973385289)) (node (lf 67627146502203) (lf 137448483930126) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 972878685320454280) (lf 1080959575597277230) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 135250735710258) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1126035154961088532) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 6420223621556246741008) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 9298140897932261146678) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843598065704) (lf 6125057697579801018376) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506477) (lf 115459056353306) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 137453047332946) (lf 40134926016521)) (node (lf 1450157) (lf 7822257242551085383708) (lf 1450157) (lf 1450157)) (node (lf 133605361361107) (lf 1098966828892192776) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923154006) (lf 693632409685622798) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 927828394321764486) (lf 954846689523949592) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322663) (lf 9371927861033094037534) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 127554154201110) (lf 1794139) (lf 1794139)) (node (lf 1144052310303523002) (lf 134148203397140) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10404369013426501148682) (lf 1144014369366499382) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 9298122879135705120814) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 17248993398) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 11140382742) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681447600162) (lf 5829873772398985314328) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 99135754527527676485877768) (lf 9298122885732774887482) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052578913616040) (lf 135249057988616) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408193) (lf 91270471270436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 9371927859933582409756) (lf 12819226767) (lf 12819226767)) (node (lf 134704738771155) (lf 1098966829160628236) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 1125977980355657742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6493974569610265067656) (lf 1116978477548462108) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639145) (lf 7379535391378320605224) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066907) (lf 1157516374705487908) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523833439) (lf 945846087204503572) (lf 8523833439) (lf 8523833439))) (node (node (lf 15944730714125) (lf 963882476215304259) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 9298059832039456702516) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1157560360539963508) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 16509747222) (lf 3473689) (lf 3473689))) (node (node (lf 100617059377319) (lf 6715425574329711493144) (lf 100617059377319) (lf 100617059377319)) (node (lf 1786060) (lf 9150548940839411433544) (lf 1786060) (lf 1786060)) (node (lf 8523751531) (lf 891789696731086860) (lf 8523751531) (lf 8523751531)) (node (lf 3440973) (lf 137449960325156) (lf 3440973) (lf 3440973)))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 7822230222052832739358) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 17248141326) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 91268994875406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47830836387863) (lf 1134993975838007326) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 9150548923247225389096) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241755165) (lf 1157533967026012198) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 13288128532) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870935) (lf 1144034160575987779) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9297996782744185028662) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 74768267247624) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 9076536759274302636058) (lf 3178789) (lf 3178789))) (node (node (lf 89464347826477860678582280) (lf 6641539521041959993372) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448519) (lf 9298140915524447191126) (lf 14027448519) (lf 14027448519)) (node (lf 16175145137) (lf 9224065668171392303116) (lf 16175145137) (lf 16175145137)) (node (lf 3539287) (lf 9076689888258703278118) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 11074084997) (lf 3178857) (lf 1108000964973576242) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 6862972507520915324956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948557) (lf 141296371138568) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 115458116829196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448981879765196810) (lf 981863889644314640) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 8043681222930297585694) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 141297579147286) (lf 5973286937) (lf 5973286937)) (node (lf 13946306040904549089338) (lf 9076743918260092289038) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 32437673631771) (lf 927840484519862324) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9150485876150976970798) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 13288874054) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 10334978070) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 7822194185559232315408) (lf 1319071) (lf 1319071)) (node (lf 127008023109831) (lf 9372026953419035902006) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608430249) (lf 9224110701968642834440) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195187) (lf 137449289236506) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 135256305746036) (lf 92918464454791)) (node (lf 12684992653) (lf 9297996768450533867548) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 1125988426656464904) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672243) (lf 9529622542) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1187857) (lf 1143997876692082712) (lf 1187857) (lf 1187857)) (node (lf 135252279746726) (lf 7600842277067709333544) (lf 135252279746726) (lf 135252279746726)) (node (lf 12765696389844770185298) (lf 141303753916438) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020102025499227619388) (lf 84665750994964) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 120407060603027) (lf 963872580610580538) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 9371927869829187059758) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 1157552660871446598) (lf 1056849) (lf 1056849)) (node (lf 3522833) (lf 1107976775717404694) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 8043483061248158040088) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502125705) (lf 9298140900131284402234) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517069) (lf 9076743914961557405704) (lf 16980517069) (lf 16980517069)) (node (lf 3522881) (lf 9076545771971115532324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3195259) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 6862945487022662680606) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 88520215658510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968232630) (lf 84671925010446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7674638256168252833928) (lf 783713201077731358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 17248321572) (lf 14698569883) (lf 14698569883)) (node (lf 1153061709118619838) (lf 891803990382395412) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129237069837) (lf 1144027563506122819) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 8855392017465150701620) (lf 499769) (lf 499769)) (node (lf 9445732885817342951584) (lf 6051162634893771505672) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244315) (lf 1098993765584617494) (lf 3244315) (lf 3244315))) (node (node (lf 127005338427527) (lf 7896026202248525037592) (lf 127005338427527) (lf 127005338427527)) (node (lf 1495245659191222284) (lf 9372062992111659581512) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8523751471) (lf 738667307118805004) (lf 8523751471) (lf 8523751471)) (node (lf 3162451) (lf 9224263839749136498724) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 6863008537417445982238) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804653068499) (lf 1157552657113350158) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302006923448) (lf 9529868302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033067543) (lf 954855485616971816) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845889723) (lf 9372026945722454507560) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 1157559255793827878) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 16509747220) (lf 3219847) (lf 3219847))) (node (node (lf 52231030431771) (lf 1144050653250650179) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9150485880549023481910) (lf 2105529) (lf 2105529)) (node (lf 16577781959) (lf 9126969352) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 7748380193164053757978) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 7526983236581629083676) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972559) (lf 9298276023513268551766) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 7305649320498383061004) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 9224317884044176670758) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 11208302727) (lf 3244399) (lf 115462009143366) (lf 11208302727)) (node (lf 1425580) (lf 8043591149838238384156) (lf 1425580) (lf 1425580)) (node (lf 1728595) (lf 747686057956655112) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 137448349712396) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113809185431687) (lf 1143993478645571600) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 8855364983772758523934) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 141298384551958) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 84664140349460) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738724379) (lf 900819985864613942) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 9150512897748741242926) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 14094180434) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 1125984577425457174) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 7896026197850478526480) (lf 303139) (lf 303139)) (node (lf 963883583378350214) (lf 8043681238323460374586) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136905372803241) (lf 891787497708077064) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 8560235090792355086362) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325701) (lf 3228023) (lf 9002956972751445442630) (lf 92919001325701)) (node (lf 3288719399) (lf 8043699236229295472668) (lf 3288719399) (lf 3288719399)) (node (lf 1089988771796639890) (lf 88520081457164) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672215) (lf 1107963581577723918) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44533509398537) (lf 837755297094647836) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 9297942731852075089960) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844703002650) (lf 1157516374034399258) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599029) (lf 1044919782924828692) (lf 16980599029) (lf 16980599029))) (node (node (lf 120409073901723) (lf 954873077803057219) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 9298276001523035996206) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 1157562556476244038) (lf 1827025) (lf 1827025)) (node (lf 3326229) (lf 115454224252950) (lf 3326229) (lf 3326229))) (node (node (lf 1026915284316102788) (lf 6862900447727854010392) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 972891882211819656) (lf 9372026955618059157562) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980418733) (lf 639588116256112652) (lf 16980418733) (lf 16980418733)) (node (lf 3260743) (lf 1044925280483164196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 24740957888523) (lf 3309947) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1157509776159227918) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 6125057700878335901710) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 900806791725080606) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 7896107275837910876200) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 1157560355171254308) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 1107976775717404692) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 981902372551442499) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 9150666023434607001652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 9076428662987640897544) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1126034055449444374) (lf 3440925) (lf 3440925))) (node (node (lf 1035927981128999046) (lf 7896134288639582126104) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1810637) (lf 9371909873022863589454) (lf 1810637) (lf 1810637)) (node (lf 8523472943) (lf 891789696731103244) (lf 8523472943) (lf 8523472943)) (node (lf 3293523) (lf 1044926379994791974) (lf 3293523) (lf 3293523)))) (node (node (node (lf 918828892453732493) (lf 711647910458277904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436873762) (lf 9371765731446508404766) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 999917878962176198) (lf 1157560353694859278) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979483) (lf 1098956382189010958) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84626873552489231146975240) (lf 1144006672785104936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 9150395804158429397038) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1318962) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 1126008766681628692) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550798350) (lf 6715317483540607893520) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 9150512902146787754038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 1107960283042840584) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 10335174682) (lf 3260711) (lf 3260711))) (node (node (lf 128105521160359) (lf 8043492070646436053020) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 9372081016405773746266) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 9224110704167666089996) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3408225) (lf 14093533234) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548875) (lf 3539297) (lf 945864778902454322) (lf 548875)) (node (lf 128105521160357) (lf 6715371533333206204444) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 88520082333708) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 9395650572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43431850270731) (lf 837748700024881168) (lf 43431850270731) (lf 43431850270731)) (node (lf 64324987412501) (lf 7896044219945569435678) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 141298384551956) (lf 1777753) (lf 1777753)) (node (lf 69827243630683) (lf 127552879132686) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 101165808427144) (lf 927837185984978990) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 127554154201138) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1099005860212703252) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104910) (lf 7895918111459421437968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762355195970) (lf 9371900852629469298742) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1621361844068098120) (lf 693629112761401352) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522857) (lf 1107970178647736346) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3375473) (lf 127557442535506) (lf 1122313)) (node (lf 1351112876781576204) (lf 9371765730346996776988) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1522266157846519874) (lf 1157533965012746248) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511223) (lf 9076897039547911536652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113811198697607) (lf 819738699561877528) (lf 113811198697607) (lf 113811198697607)) (node (lf 65424633159703) (lf 8855419026968287068190) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 141300532297750) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513274) (lf 108856348950548) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10404224882845128286218) (lf 963870381587324982) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 9371900848231422787630) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 16375881844) (lf 14966972575) (lf 14966972575)) (node (lf 3260687) (lf 945846087204503574) (lf 3260687) (lf 3260687))) (node (node (lf 10773132750418941878306) (lf 7896134284241535614992) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 57729259986953) (lf 9150512904345811009594) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 115457848393736) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 9224470999834437779482) (lf 3506491) (lf 3506491)))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 9076897078030818508882) (lf 6198790635083801870468)) (node (lf 11879702671) (lf 8855419025868775440412) (lf 11879702671) (lf 11879702671)) (node (lf 12544200349672429731860) (lf 17248124940) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805995245751) (lf 78068681195534) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849055752) (lf 954848888547205148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 8855256902879259574312) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 1157560354500165658) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345000124) (lf 90163309215764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983818403986) (lf 1135017065582231619) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 8043618184630142189620) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 1157559260223012968) (lf 2105565) (lf 2105565)) (node (lf 3375385) (lf 14093533206) (lf 3375385) (lf 3375385))) (node (node (lf 1324083581899038754) (lf 6715371531134182948888) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14698537165) (lf 9298086864632337252424) (lf 14698537165) (lf 14698537165)) (node (lf 131956697825452) (lf 738667307118788620) (lf 131956697825452) (lf 131956697825452)) (node (lf 3457353) (lf 127554355527716) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797112474236461066) (lf 3441021) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702673) (lf 8855220868584682405918) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 88520215904270) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 9076536752677232869390) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039680132481045) (lf 981871586225709086) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 67624193450035) (lf 9298086847040151207976) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369941) (lf 11141390374) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 127550328553492) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853224588) (lf 1144031961552699427) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 8043618185729653817398) (lf 2105535) (lf 2105535)) (node (lf 15638241445) (lf 7748272096877392019464) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 7305649328194964455450) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181903) (lf 9298239993616737894484) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 134151559610406) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1126008766681628722) (lf 1204359)) (node (lf 8560081976655523119240) (lf 6862963500321660567580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948559) (lf 137449759055994) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 1098955282677383180) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603750411) (lf 927820693310562320) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 9297996769550045495326) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 141303753916436) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445885018) (lf 7748524301755060109326) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 972878685320454280) (lf 1116988373153112110) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 141303753916466) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 738675003700232214) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 7379454313390888255504) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 9371927874227233570870) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 738665109035188232) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522861) (lf 127553684439066) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 134155988795496) (lf 40134926082057)) (node (lf 12684992677) (lf 8043618171436002656284) (lf 12684992677) (lf 12684992677)) (node (lf 120410819158163) (lf 1157559253780561928) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537923153974) (lf 738668406630416398) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 927837190414786694) (lf 963853888912908312) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 104465954168998) (lf 9372026940224896368670) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626206978075) (lf 141302814277654) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 135247849242644) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 900822184887869498) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 16778535034) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 891803990382395414) (lf 3440913) (lf 3440913))) (node (node (lf 1315079681447624741) (lf 6715317487938654404632) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101532535098593320968) (lf 9371909862027747311674) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1007723) (lf 137448081276936) (lf 1007723) (lf 1007723)) (node (lf 3440961) (lf 7305658340891777351716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793767399558) (lf 3539321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015105872015) (lf 9372026939125384740892) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206611) (lf 1107974028415385612) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805189939383) (lf 6051225688587089690638) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7674566190327676371080) (lf 1134992876326379548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 7600896320263237877800) (lf 12416639129) (lf 12416639129)) (node (lf 16846151899) (lf 90170758414372) (lf 16846151899) (lf 16846151899)) (node (lf 8523800671) (lf 1044925280483049492) (lf 8523800671) (lf 8523800671))) (node (node (lf 33537051025429) (lf 1135019264605519939) (lf 33537051025429) (lf 33537051025429)) (node (lf 516157) (lf 8855364995867386429492) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 1157562559563251828) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 16778215446) (lf 3490073) (lf 3490073))) (node (node (lf 96218610196615) (lf 7822230218754297856024) (lf 96218610196615) (lf 96218610196615)) (node (lf 1786062) (lf 9371909869724328706120) (lf 1786062) (lf 1786062)) (node (lf 7584178255) (lf 945832893064839180) (lf 7584178255) (lf 7584178255)) (node (lf 3457357) (lf 7748524313849688014884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 7896017198347805163550) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415315) (lf 891801246435426318) (lf 135804250415315) (lf 135804250415315)) (node (lf 136904835801273) (lf 7305658328797149446158) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47832447000599) (lf 1144001175226966046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107355) (lf 9371909852132142661672) (lf 12685107355) (lf 12685107355)) (node (lf 8389369885) (lf 1157540564095877158) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 14093533204) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915351) (lf 1117024657037197379) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 9371783759039157452854) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 738665108095533064) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 9224110711864247484442) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678565896) (lf 6715326497336932417564) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448463) (lf 9371927891819419615318) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011328954544) (lf 6125057699778824273932) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3359067) (lf 9224263840848648126502) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 11074117765) (lf 3211625) (lf 1126015363751493682) (lf 11074117765)) (node (lf 12550791341) (lf 8043564128240474112028) (lf 12550791341) (lf 12550791341)) (node (lf 14027432081) (lf 88519813021704) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 127552744914956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961593105863934074890) (lf 1080943082922860560) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134153036562613) (lf 8043699237328807100446) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 90170758299670) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140467) (lf 9224416950041839468558) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 50029859676187) (lf 963869282075697204) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9298059828740921819182) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 13288611910) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 945840589646282774) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 8855220860888101011472) (lf 1319069) (lf 1319069)) (node (lf 118211393151111) (lf 9298276005921082507318) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899593) (lf 91268592222216) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277107) (lf 8560181047596826542106) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 137455329034356) (lf 110510650499207)) (node (lf 1548461) (lf 9371783744745506291740) (lf 1548461) (lf 1548461)) (node (lf 133605361344659) (lf 725157614727577612) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775538391) (lf 891790796242714638) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9346855575561) (lf 711654507528044572) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 8043564134837543878696) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765570287955625000986) (lf 137449758998550) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 114852675792889672658288700) (lf 10334978068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073885339) (lf 981886979388497978) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 9150666020136072118318) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 1157559257941311558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178773) (lf 1125991174495322134) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 6198817661073102192664) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 9371927876426256826426) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517037) (lf 9224416946743304585224) (lf 16980517037) (lf 16980517037)) (node (lf 3547567) (lf 9224119724561060380708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 7379454321087469649950) (lf 7583703087) (lf 7583703087)) (node (lf 134154915848402) (lf 141296773791758) (lf 134154915848402) (lf 134154915848402)) (node (lf 9150697582724241866934) (lf 7748326143371455447054) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 810734798842003486) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9371783751342576058408) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 1044925284308811812) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099733975230) (lf 945847186716147732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663781805736280084) (lf 963886874261880899) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499761) (lf 9150539922645040398388) (lf 499761) (lf 499761)) (node (lf 876611) (lf 630578717978099720) (lf 876611) (lf 876611)) (node (lf 3277083) (lf 1108000964973576214) (lf 3277083) (lf 3277083))) (node (node (lf 819750800968704134) (lf 9371765728147973521432) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495245659191222284) (lf 8855401038958056620110) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 7583948847) (lf 747674506507763724) (lf 7583948847) (lf 7583948847)) (node (lf 3195219) (lf 9076743930354720194596) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112711552966797) (lf 684626310546522128) (lf 112711552966797) (lf 112711552966797)) (node (lf 11289668611578937106466) (lf 7379517371482252951582) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 135804116164807) (lf 1098966829294845966) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854496202495295672) (lf 891790796242960398) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252047979033116695) (lf 963862685005930536) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845856923) (lf 9372062974519473537064) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 1107976778603741222) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 16778215444) (lf 3227907) (lf 3227907))) (node (node (lf 34636696838159) (lf 7895891089861657165840) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 16577781927) (lf 945830694041583624) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8560036932408750424090) (lf 3162407) (lf 3162407))) (node (node (lf 97318121824393) (lf 7600770212876601507868) (lf 97318121824393) (lf 97318121824393)) (node (lf 999913480378695822) (lf 9372062999808240975958) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 7748371178268217606156) (lf 16846348531) (lf 16846348531)) (node (lf 3539291) (lf 9224471006431507546150) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 13355786375) (lf 3260783) (lf 127556637229126) (lf 13355786375)) (node (lf 1523884) (lf 6863008536317934354460) (lf 1523884) (lf 1523884)) (node (lf 50033618231379) (lf 88519813251080) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 7748524300655548481548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938927759) (lf 702645109250031640) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 9371873817837565493278) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 10804936726) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857147) (lf 90162369576980) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 32437673615371) (lf 918834384642531382) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 9298086850338686091310) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 14093918290) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 747687700647411734) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 9371765723749927010320) (lf 319523) (lf 319523)) (node (lf 1035941177416278150) (lf 8855337977568157040698) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506789159081) (lf 945830694041829384) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 9002956948562189631514) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261111941) (lf 3252619) (lf 9076743949046417866822) (lf 110512261111941)) (node (lf 4228243495) (lf 8043708243428550230044) (lf 4228243495) (lf 4228243495)) (node (lf 1089990970819895442) (lf 725164211797442572) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672183) (lf 1125977980355641358) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82208726765350394861289480) (lf 900805692213190684) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 9371729708147047514152) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 10805788698) (lf 14832853203) (lf 14832853203)) (node (lf 139105067245789) (lf 1098962979258581012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120409073868947) (lf 963880277192015939) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 9372062977818008420398) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 1157552661676752978) (lf 2105567) (lf 2105567)) (node (lf 3211543) (lf 134148203626518) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682362613892) (lf 7379409281792660979736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1044949476249747592) (lf 9372062984415078187066) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369609389) (lf 78074720927756) (lf 15369609389) (lf 15369609389)) (node (lf 3293511) (lf 1107975676205875236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42333143932939) (lf 3342715) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703081) (lf 8043555122140730982430) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470535) (lf 738678859104550926) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 738668407570071566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801155093) (lf 918821190502998046) (lf 46732801155093) (lf 46732801155093)) (node (lf 9150418326558640242840) (lf 8855337967672552390696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869901) (lf 1125990077601628196) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 1125991174495322132) (lf 1056895) (lf 1056895))) (node (node (lf 846764701413228684) (lf 1080981565829988419) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 9298239976024551850036) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 9224002615577585745928) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1126035154961088534) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981531652230) (lf 7896161310237346398232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738445) (lf 9150666037728258162766) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367212622) (lf 1107962482066112524) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3342675) (lf 1125991174495420454) (lf 3342675) (lf 3342675)))) (node (node (node (lf 918828892453707908) (lf 756683904920084496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101266) (lf 1157562552718147598) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979451) (lf 1107963581577969678) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210772) (lf 963864884029186092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 2105394) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1044950569250865172) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550765582) (lf 6862891436130552741904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 581699) (lf 9298086854736732602422) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 738665108095549448) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 891797393312727066) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448841) (lf 9298276037806919712880) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 91268860657676) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 15570108466) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 141841429446666) (lf 3162467) (lf 1044943972181000242) (lf 141841429446666)) (node (lf 128104447385737) (lf 6862945485923151052828) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 10805583894) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 891789696731332620) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25840603766799) (lf 900799095143424016) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661720085) (lf 8043618172535514284062) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 10804936724) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630651) (lf 134149948997646) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 118757994471560) (lf 963865983540813870) (lf 118757994471560) (lf 118757994471560)) (node (lf 8389107765) (lf 8855256906177794457646) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 141302814277682) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 1108013059601661972) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609742) (lf 8043492064049366286352) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849154) (lf 8855401025763917086774) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1621361844068098088) (lf 84671522357256) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391789) (lf 1125984577425653786) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 134154512400466) (lf 22541666230281)) (node (lf 1351112876580175884) (lf 7379535384781250838556) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 120410953392339) (lf 945844441561317384) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 9224479999337111142412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198828687) (lf 837753098071392280) (lf 113811198828687) (lf 113811198828687)) (node (lf 93694038668630720082395158) (lf 9150566932148176764958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 115459526115350) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 115454224023572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404368998033204142090) (lf 1116992771199623222) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 17248977012) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 1107975676205760534) (lf 3293455) (lf 3293455))) (node (node (lf 1315075283132653602) (lf 8043744265628499492880) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12101532535098593321030) (lf 8043735281518988918842) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9150634525732254580904) (lf 127552476479496) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 9224480007033692536858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3424633) (lf 9224480049914646020200) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 891801246301208588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 9529638926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 79724190736521) (lf 963856087936163868) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 9150404808059149271080) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 1157562553523453978) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 11006148628) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621714) (lf 1144024264971190339) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 9297996781644673400884) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 1157560359734657128) (lf 1810593) (lf 1810593)) (node (lf 3408153) (lf 15570108438) (lf 3408153) (lf 3408153))) (node (node (lf 1324087979945549858) (lf 7379454317788934766616) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14631420108) (lf 9371873840927309676616) (lf 14631420108) (lf 14631420108)) (node (lf 138554572898476) (lf 76969169551372) (lf 138554572898476) (lf 138554572898476)) (node (lf 3490121) (lf 134151425392676) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9887797121270329483274) (lf 3473789) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686383) (lf 6715425577628246376478) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 141296774037518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 9224110705267177717774) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1243039680132513813) (lf 1080950779504255006) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624193450011) (lf 9371873823335123632168) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820701) (lf 17248337958) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 135247849472020) (lf 2105597) (lf 2105597))) (node (node (lf 1302559) (lf 1144031961552699459) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 8855274924974350483510) (lf 1548473) (lf 1548473)) (node (lf 2007269) (lf 9076437670186895654920) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 7748371185964799000602) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989263) (lf 9372026969911710318676) (lf 6375989263) (lf 6375989263)) (node (lf 7584161873) (lf 7748326142271943819276) (lf 7584161873) (lf 7584161873)) (node (lf 3408215) (lf 135251071254566) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 9798992004) (lf 3309923) (lf 1044950569250865202) (lf 9798992004)) (node (lf 8560118005452542083208) (lf 8043555121041219354652) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448465) (lf 725156514947497992) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 1107962482066341900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43432789794827) (lf 954842291477438480) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460773) (lf 9371783745845017919518) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 137449758998548) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445884986) (lf 9224263827654508593166) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1269787) (lf 1144009971319988270) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7600959373956556062766) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 141304022384690) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 747682203089190934) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 7895963147455695224848) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 90169080578056) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457327) (lf 134150754304026) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 135255500439656) (lf 1188989886728896521)) (node (lf 11611185293) (lf 8855274910680699322396) (lf 11611185293) (lf 11611185293)) (node (lf 133605361377491) (lf 1107974028146950152) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 747675606019375118) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837191354318991) (lf 1080947480969371672) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1107989974287311014) (lf 7379472340983537303592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626341195803) (lf 141303619682326) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084829) (lf 137447140933652) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120407194837147) (lf 918836583665786938) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 9150566940944269787182) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 17249026170) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 945847186716147734) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 6862891440528599253016) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 8855419042361449857082) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517093) (lf 7748524298456525225992) (lf 16980517093) (lf 16980517093)) (node (lf 3473729) (lf 7748380198661611896868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767399556) (lf 3162491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 855780697969049742) (lf 6420223629252828135454) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269854716114) (lf 1125988426924900364) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363734) (lf 6125012664882062114830) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252850316) (lf 1144000075715338268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 8043618178033072422952) (lf 16711622839) (lf 16711622839)) (node (lf 14967070875) (lf 141298250432548) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634616894) (lf 1107975676205760532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51129237069845) (lf 1144026463994478659) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 9371873829932193398836) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 1126035157578367094) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 1098987168514752534) (lf 3522841) (lf 3522841))) (node (node (lf 127005338443943) (lf 7896017195049270280216) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 7584178223) (lf 1098955282677137420) (lf 7584178223) (lf 7584178223)) (node (lf 3539277) (lf 9002902910864219226148) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415303) (lf 1157533965415399438) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 9076545759876487626766) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447049751) (lf 900812289283219496) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845873339) (lf 8855419032465845207080) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 1044926383820439590) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 15570108436) (lf 3187075) (lf 3187075))) (node (node (lf 34636696870927) (lf 1144046255204073507) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 7896107283534492270646) (lf 1515697) (lf 1515697)) (node (lf 15638257863) (lf 747672307484491784) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 747682203894595610) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335525) (lf 6862900449926877265948) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972615) (lf 9150666042126304673878) (lf 14966972615) (lf 14966972615)) (node (lf 16577896691) (lf 738667308058443788) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 9002956955159259398182) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90169349832837) (lf 3309929) (lf 1099005860212703282) (lf 90169349832837)) (node (lf 12483674284) (lf 6862999529118679597084) (lf 12483674284) (lf 12483674284)) (node (lf 16174948553) (lf 141296371154952) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 134149814779916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961593105864873598986) (lf 1116971880478695440) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134152768102564) (lf 7896134291938117009438) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 141298250317846) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 9224470993237368012814) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 32437539397643) (lf 1116991671687995444) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 7896134300734210031662) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 17248600134) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 1044919782924828694) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 7379517363785671557136) (lf 1319065) (lf 1319065)) (node (lf 127007486173319) (lf 9372062982216054931510) (lf 127007486173319) (lf 127007486173319)) (node (lf 128108474212521) (lf 9224119709167897591816) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309875) (lf 9002902905366661087258) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261111943) (lf 3342709) (lf 137455463252086) (lf 110512261111943)) (node (lf 1417357) (lf 7896107269240841109532) (lf 1417357) (lf 1417357)) (node (lf 1089990970954121427) (lf 88520081440780) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775538359) (lf 945833992576466958) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 26939175837705) (lf 756690503801831452) (lf 26939175837705) (lf 26939175837705)) (node (lf 135252682399910) (lf 8855220874082240544808) (lf 135252682399910) (lf 135252682399910)) (node (lf 104576584825608357357961242) (lf 141304022384662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227422780) (lf 891797393312530452) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 102815008776339) (lf 1116994970222878778) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 1107994370789785670) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 409622) (lf 3277077) (lf 3277077))) (node (node (lf 810742502202318980) (lf 6641539518842936737816) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906121) (lf 9150666026733141884986) (lf 128107668906121) (lf 128107668906121)) (node (lf 16174915757) (lf 639588114242846732) (lf 16174915757) (lf 16174915757)) (node (lf 3162439) (lf 11006263332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 3244411) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 7895963155152276619294) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283858) (lf 88520215674894) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372063017957162926262) (lf 9002704740385986658318) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14094123155) (lf 819741998096760862) (lf 14094123155) (lf 14094123155)) (node (lf 12416524441) (lf 7600959370658021179432) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 1098968479837356068) (lf 16846119067) (lf 16846119067)) (node (lf 1153061709118423230) (lf 1044926379994693652) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85837127663781805736280076) (lf 1117009263874179139) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 9371900851529957670964) (lf 466993) (lf 466993)) (node (lf 194620672196642) (lf 76974940848136) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293467) (lf 1126027458379579414) (lf 3293467) (lf 3293467))) (node (node (lf 1035927981531660455) (lf 8043618169236979400728) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1712333) (lf 9150548944137946316878) (lf 1712333) (lf 1712333)) (node (lf 8523702351) (lf 76969169567756) (lf 8523702351) (lf 8523702351)) (node (lf 3227987) (lf 11140481062) (lf 3227987) (lf 3227987)))) (node (node (node (lf 774704907479523460) (lf 684626312694005776) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1378131176279400482) (lf 7896026205547059920926) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804653068487) (lf 1157559254183215118) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 945833992576712718) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1080956277062393896) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 8043618180232095678508) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 1157560355305472038) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 945864778902454292) (lf 3252619) (lf 3252619))) (node (node (lf 52228882882575) (lf 5829873768000938803216) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 7896134305132256542774) (lf 2105521) (lf 2105521)) (node (lf 15503777959) (lf 1044909887320129544) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 9076545766473557393434) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289447) (lf 7822131141761518780444) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 9298239996915272777818) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 9002749775282748817420) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 9224480013630762303526) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11208351879) (lf 3285391) (lf 134153707094086) (lf 11208351879)) (node (lf 1523886) (lf 7896026204447548293148) (lf 1523886) (lf 1523886)) (node (lf 12470404365078758056002) (lf 10805641224) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040562678857908) (lf 9076689873965052117004) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113810124972175) (lf 711652308504789016) (lf 113810124972175) (lf 113810124972175)) (node (lf 30239992635415) (lf 7896161313535881281566) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 17247387670) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 91262015422484) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859659787) (lf 927841584031490102) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 9371873826633658515502) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 17248698450) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 90163309215766) (lf 3162383) (lf 3162383))) (node (node (lf 417827) (lf 8043618164838932889616) (lf 417827) (lf 417827)) (node (lf 1035945575462789254) (lf 9150485882748046737466) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835670185) (lf 1044909887320375304) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473719) (lf 9076743924857162055706) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110511187435657) (lf 3277175) (lf 9076897071433748742214) (lf 110511187435657)) (node (lf 3154436111) (lf 8043735265026314502172) (lf 3154436111) (lf 3154436111)) (node (lf 1089990970954113170) (lf 747686058225090572) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775440055) (lf 693632409685639182) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 82209907356971112272592904) (lf 900805692213452828) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 9297969753449839362088) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139091) (lf 1157533966220705818) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 1107970178647539732) (lf 16980549853) (lf 16980549853))) (node (node (lf 837756402579759250) (lf 1080973869248479299) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 7896026217641687826484) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 1108000967859552338) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 135247849472022) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631049348) (lf 7895918115857467949080) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1044953874296258696) (lf 9372080998813587701818) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980222125) (lf 7748272099076415275020) (lf 16980222125) (lf 16980222125)) (node (lf 3342663) (lf 1125990074983792676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 6862972508620426952734) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 1157515273717448718) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 90169483231246) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801187861) (lf 927828389891956766) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1157562554194542628) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 409620) (lf 1056893) (lf 1056893))) (node (node (lf 990879889489084556) (lf 1117010363385823299) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564857) (lf 9372026952319524274228) (lf 1564857) (lf 1564857)) (node (lf 16242229476) (lf 6051171642093026263048) (lf 16242229476) (lf 16242229476)) (node (lf 3490077) (lf 6125057707475405668378) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 9371909843336049639448) (lf 1384489) (lf 1384489)) (node (lf 1679501) (lf 9372026966613175435342) (lf 1679501) (lf 1679501)) (node (lf 1648386740367212590) (lf 6051225687487578062860) (lf 1648386740367212590) (lf 1648386740367212590)) (node (lf 3391829) (lf 108862791794726) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171471) (lf 756683906732064784) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 7527109338470707314718) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108004270019068102) (lf 17247158292) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732002907) (lf 1125977980355887118) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 84628054252200188107210760) (lf 819750794189783086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 7379517380278345973806) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 108862456250418) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1098993765584617492) (lf 3318163) (lf 3318163))) (node (node (lf 855771900802187406) (lf 8043483056850111528976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 680003) (lf 9371873831031705026614) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 9126985736) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 945840589646479386) (lf 3326247) (lf 3326247))) (node (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 7748380185467472363532) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 16375513138) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1098987168514752562) (lf 1106053)) (node (lf 6789194545579406164104) (lf 7379454319987958022172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 141300532297761) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 945832893065084940) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43432789811215) (lf 900799095143686160) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 8855274911780210950174) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 1318932) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 135249460641806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118759605141657) (lf 981880382318731310) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094009373) (lf 9150404811357684154414) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 141303619682354) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 1126034055449444372) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 9371657637358869921808) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 9298122883533751631926) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621357445551554600) (lf 7748326140072920563720) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457325) (lf 108861986488346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 135254024044626) (lf 40133852274697)) (node (lf 11879686309) (lf 7527109337371195686940) (lf 11879686309) (lf 11879686309)) (node (lf 118211795902611) (lf 1157552656710696968) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975031351) (lf 78066802130958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206245908614) (lf 918817891968114712) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 9298140884738121613342) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 141301337702422) (lf 16711884953) (lf 16711884953)) (node (lf 1135045111048782010) (lf 127550328324116) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10404369013426366930954) (lf 1135007169977540662) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 9150548926545760272430) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 16510099574) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 1125990074983677974) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681179164706) (lf 9372026932528314974224) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 12101460473106039095304) (lf 8043744288718243676218) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9150666052579047833768) (lf 134149546344456) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375425) (lf 747687701452734500) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 9224480056511715786868) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 9298140883638609985564) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262711230484) (lf 1044923633632083980) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310323383) (lf 1107963581577740302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 97316511015049) (lf 981870486714081308) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639157) (lf 9371765736944066543656) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356819) (lf 747687708901818404) (lf 138003676356819) (lf 138003676356819)) (node (lf 8523833463) (lf 891802890870751252) (lf 8523833463) (lf 8523833463))) (node (node (lf 1286173) (lf 927853678659469347) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7822320306140008218676) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 1157562558757945448) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 16375513110) (lf 3424537) (lf 3424537))) (node (node (lf 1324087980348203042) (lf 7895963151853741735960) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1687756) (lf 8855401035659521736776) (lf 1687756) (lf 1687756)) (node (lf 138553767592108) (lf 9395404812) (lf 138553767592108) (lf 138553767592108)) (node (lf 3391821) (lf 135250937036836) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9887797121271134789642) (lf 3506557) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 10805690382) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 747675606824828942) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30238650343447) (lf 1116979577060089886) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949019) (lf 8855401018067335692328) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 891803996489564198) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 137447141163028) (lf 2105593) (lf 2105593))) (node (node (lf 17044242358287) (lf 1117012562409111619) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 9150422830154240180278) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 9224011622776840503304) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 9002749782979330211866) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322848423588720590862) (lf 9372081013107238862932) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 9076491715581447454732) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3424599) (lf 137450094542886) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 9463472261) (lf 3342691) (lf 1098993765584617522) (lf 9463472261)) (node (lf 8560118009301034123400) (lf 9297933718055750565916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432137) (lf 1157503178686709768) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 108861046964236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863667727) (lf 963849490866397200) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 7896107270340352737310) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 88521021014038) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 8560235084195285319694) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 17044376608779) (lf 900818886352986164) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107373) (lf 8855337970971087274030) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 13288128545) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 84665750994966) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 8855193839290336739344) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 9298239977124063477814) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915945) (lf 9002749773083725561864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 135250265948186) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 137454523727976) (lf 1188989886728962057)) (node (lf 1417381) (lf 9150422815860589019164) (lf 1417381) (lf 1417381)) (node (lf 120410953375891) (lf 1157560353292206088) (lf 120410953375891) (lf 120410953375891)) (node (lf 1684415537855774774) (lf 78068681179150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 927837191354310790) (lf 1116976278525206552) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135252682408119) (lf 7379481348182792060968) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072694811) (lf 135250735710230) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619420) (lf 747682203089190932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 102814874558611) (lf 927843783054745658) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 9298140893534214635566) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 1157540566243360838) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 1098969576328445974) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 7895909108658213191704) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906183) (lf 9150566947541339553850) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175112365) (lf 8560235080896750436360) (lf 16175112365) (lf 16175112365)) (node (lf 3506497) (lf 9002758795676143108132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 6715371534432717832222) (lf 3288719405) (lf 3288719405)) (node (lf 120960776315090) (lf 1157562552583929868) (lf 120960776315090) (lf 120960776315090)) (node (lf 9372063017957968363702) (lf 693632411296284686) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674638256168252850312) (lf 756691603313459230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 8855274917277769089064) (lf 12416622761) (lf 12416622761)) (node (lf 16846119123) (lf 11007172644) (lf 16846119123) (lf 16846119123)) (node (lf 1153061709118619870) (lf 11140382740) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 33537051025421) (lf 963883575726948419) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 7896161325630509187124) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 1157562559697469558) (lf 1712289) (lf 1712289)) (node (lf 3195163) (lf 1044950569250865174) (lf 3195163) (lf 3195163))) (node (node (lf 127005875364007) (lf 7379517368183718068248) (lf 127005875364007) (lf 127005875364007)) (node (lf 182525104881741) (lf 9372026963314640552008) (lf 182525104881741) (lf 182525104881741)) (node (lf 8523751503) (lf 693631310174011404) (lf 8523751503) (lf 8523751503)) (node (lf 3359055) (lf 9076689887159191650340) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 9371756724247253647390) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 1157540562485264398) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 9224119712466432475150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252030385236410391) (lf 927833887450095656) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325083) (lf 9298239969427482083368) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 1157552658723962918) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 16375513108) (lf 3195139) (lf 3195139))) (node (node (lf 52228882915343) (lf 1144046255204073539) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 8855337975369133785142) (lf 1515681) (lf 1515681)) (node (lf 15638257831) (lf 74770146295816) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 91269800181786) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 7379409283991684235292) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 9372026971011221946454) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 90169349013516) (lf 16846332147) (lf 16846332147)) (node (lf 3440987) (lf 9076743931454231822374) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 9597689991) (lf 3211631) (lf 1126035154961088562) (lf 9597689991)) (node (lf 12483674284) (lf 7822230220953321111580) (lf 12483674284) (lf 12483674284)) (node (lf 14027399313) (lf 725164211529007112) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 135249326424076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96216999387271) (lf 1134986279256612880) (lf 96216999387271) (lf 96216999387271)) (node (lf 134153036538020) (lf 8043708244528061857822) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 91270269943830) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 9224480000436622770190) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50029725442059) (lf 1144013269854871604) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058205) (lf 8855364992568851546158) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 14093533217) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 1107970178647539734) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 7527091316375616405520) (lf 1319057) (lf 1319057)) (node (lf 1035945575865450695) (lf 9372080996614564446262) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803273) (lf 9127215112) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 9076689881661633511450) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454789) (lf 3211639) (lf 8560235114981610897478) (lf 92918464454789)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 141296639574028) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204444672231) (lf 1098956382188765198) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 44531361882121) (lf 783712101566103580) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655849) (lf 9150368779262130241576) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770185242) (lf 747686059164614682) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14020102025498824769596) (lf 945840589646282772) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 120407194820755) (lf 1144016568389754938) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 9372026949020989390894) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 1157560357452955718) (lf 1827033) (lf 1827033)) (node (lf 3293461) (lf 108856349179926) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682631073957) (lf 6715326495137909162008) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874766045382) (lf 9298239979323086733370) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16980418765) (lf 6051171644292049518604) (lf 16980418765) (lf 16980418765)) (node (lf 3211591) (lf 891802890870865956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 15944059559947) (lf 3277179) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 134155184308437) (lf 141296773808142) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372058511608756486326) (lf 9224065669270903930894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004497941) (lf 837756396606275614) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 7822320299542938452008) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 1157559255659610148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061708849987774) (lf 1098969576328445972) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85837127663781805736230924) (lf 1144030862041055299) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056825) (lf 9371909858729212428340) (lf 1056825) (lf 1056825)) (node (lf 1892581) (lf 9002641686692668473352) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1108019656671526934) (lf 3391773) (lf 3391773))) (node (node (lf 1035923583082487942) (lf 7896107267041817853976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027432077) (lf 9298122896727891165262) (lf 14027432077) (lf 14027432077)) (node (lf 8523702319) (lf 9395421196) (lf 8523702319) (lf 8523702319)) (node (lf 3277139) (lf 945847186716246054) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918820095555379332) (lf 702640711203520528) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1378133375302656034) (lf 8043600158137004769310) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 9076798002144061571270) (lf 1107974028549603342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979499) (lf 1044913185855258638) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 13745439023113) (lf 1116985074618228776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1157562554328760358) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1098987168514752532) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798358) (lf 6641530507245635469328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8855364996966898057270) (lf 2105505) (lf 2105505)) (node (lf 1108013067185733798) (lf 1098953083653881864) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3227943) (lf 9224119719063502241818) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465225) (lf 9372026973210245202010) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 9076536751577721241612) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 13288128562) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 13355835527) (lf 3309935) (lf 135253218738246) (lf 13355835527)) (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 1522263958689046594) (lf 17248092168) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2023543) (lf 9224263826554996965388) (lf 2023543) (lf 2023543))) (node (node (lf 113811198713999) (lf 756688304778575896) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 8043735266125826129950) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885013) (lf 1318934) (lf 16711885013) (lf 16711885013)) (node (lf 138005018534075) (lf 3355623444) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50031738740763) (lf 954863182198366262) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9150539919346505515054) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 15570575464) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 11006148630) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 7896107262643771342864) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 8043699252721969889338) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052579048063176) (lf 1098953083654127624) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 9076843004048964386842) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261177481) (lf 3309943) (lf 9003056058540317540434) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 8043744272225569259548) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 88520081686540) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 738668406630432782) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072140) (lf 918820090991370268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 7379517376979811090472) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439131) (lf 1157552657918656538) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549821) (lf 1125984577425457172) (lf 16980549821) (lf 16980549821))) (node (node (lf 981871590655615122) (lf 1117002666804314147) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 1157560358258262098) (lf 1810649) (lf 1810649)) (node (lf 3293463) (lf 137447141163030) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 8043492068447412797464) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 8855365006862502707272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554573095116) (lf 9224011624975863758860) (lf 138554573095116) (lf 138554573095116)) (node (lf 3375433) (lf 108862657576996) (lf 3375433) (lf 3375433)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 7600842271570151194654) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 747686058359308302) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 7305649321597894688782) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243022086335823893) (lf 954849988058832926) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 33539064487963) (lf 8855364989270316662824) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869853) (lf 91270270042150) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 108856349179924) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224602) (lf 1135024762163740707) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 9372080995515052818484) (lf 1564849) (lf 1564849)) (node (lf 1908965) (lf 639585917232857096) (lf 1908965) (lf 1908965)) (node (lf 3522845) (lf 738675004639838234) (lf 3522845) (lf 3522845))) (node (node (lf 26940786663461) (lf 9372026936926361485336) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 9372062995410194464846) (lf 1695823) (lf 1695823)) (node (lf 1648379043382935598) (lf 693631311784656908) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3424597) (lf 115459861659686) (lf 3424597) (lf 3424597)))) (node (node (node (lf 17043571204107) (lf 783705504496336912) (lf 17043571204107) (lf 17043571204107)) (node (lf 29140480991253) (lf 7600896314765679738910) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568621101254) (lf 141297579147284) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002875) (lf 108861181181966) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 84628054252200188107194376) (lf 900815587818102830) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 7600878309163263246382) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 141300532297778) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1108000964973576212) (lf 3326211) (lf 3326211))) (node (node (lf 999887088878043278) (lf 6715326490739862650896) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 7896161326730020814902) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 945830694041600008) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 1044919782925025306) (lf 3424553) (lf 3424553))) (node (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448785) (lf 9372081028500401651824) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 9076545758776975998988) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 16509747250) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p32217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a823bec77d217a0e0a889c29d212d4446069800ca21f0a1c0d4510d8dc614842a8510b8b3219ca884c267035a081a507d10905fe0bec507510994160c245184b8b881e0ee25b5c6250c42288c5b581191715441e1b1853b03054416097800ca207064c0af50ff832613cc87f51018bde157287fc5150aa143f629d853d06f143ee2f982aea1f31ea41ac50f787160032328c6510ab6195276cc29d1db143d62f9864ca1e71c2c40150f183920aaa877c705108943b61ac82210f5243ae4308784a1d3064c27e807302c1439e29984430ff21f7643087dc8fff1c243ff85328f0f1e1c415886490d721b4435473b90a61cea3a8c83b0ea143966688ccf06f1438e20c80d499bb16743394cdb99b633741bc50e1832a04242a48378a1bf17cc2ae50dd835a0c5414850db8abe157286cc31504ce0de2081c195020505f60c8817c9907127420783c09903320464183788213065408450d783220cec0be50d58eaa1fd442c50d3812a43463bb90cf90761c823cfc86d0f3d4336430875697f30d64414882b0f591f563ea8bbd90762152568c22d00e91f8e43687e28f9f21b43e74acfa162070a39ec8070aa91a2640e873c8cff15341bb837500d6033233bc6e50dc619dc33f86850d122fe2564c6e90dce2b44564857b159d1a0e2fa90a08cef1b943718677176619f45de46778d0619dc5d850cb8fea1eea380c77d08461c043ed50c9802e02a2863d0890ee543163798750a1231ba43739090a1871c043be50c18efa42fe1c290bd8e021ef284ec37d0dd91d3e0b38129012a1d3c38fc8530e3d425e0cd909d038d1e4e0cd829f212e423a37cc7930df242ee37b8004a16b1ba4373857f0b022e32839c37d20e542462bf858117d941ce22e86ed870a108c3db88530fa51a7e37286e30d3e1a9435085590ab617bc2f986ed19f51bae37580048ddb0b740cd86e90dce1b942e08d33043e42d48488cd70f1e1bb43b481a503ba168483950b583363344841908b03360a040d4508f8336423a848c19b2122341a84fc45117051dc638087708d3f1a7c67d442186fa1082832c05120c9419e1b8836b052534ce37486e5213d2d6e002906703511cce42787328d3f133c25486e50dc61a7c2ad86a305ba2d6c3788d1c96fb01440a4812696ef17642e88b768de3156c2ab819b0dce1b941b8836b06fa42d4211842108b210fc30990bb04f21e443c986f10df21dd440590a918ea2df42b58d43038a077483981e51856004414981ba96fb0df40df819b0dd21b8c1b88363055a352422e8d3307de42cc3108b9116fa172c2aa50a9833642a285dc6e70dc60a6c14f86511a9142d62ad855703361b9c37287d90dfa1e5413b827b0c2a3492830c37d0bfe17f413b90ab08412f8e3fa87d896b734741be855709521ba437386e50dc62f8c3c987950df21bf440587d9084241845ad90bb17fa172c85a8bdea1772d6c2fd86e50dc60dc41b586010bfa2d7e1498b5e96b717ec37486e506e20dac2e485d5217618042fe829316b542ee37486e70dca42d45ed4be385ba12a40cd86e90dce1b94371827717c642ec85e8bfb180217448538b38a17b0df430090b8a16f42dc2aa50bb86fa180c85cc555084242de405881d0fad2f8e37486e70dca1b8c5f190b70b9a42e48538b3aa17317ec37286e30a92150c30085ff08a22f9a85bc6e90dce1b943718bfd0bfe2ffa5f1c5fb0dd21b942a485430b92175c85b86010bfe11445f150b78dd21b9c3728b33214f084c2e0509f845e170234fc4cf214e17bc2f9869f213e347285ac3c30b7d42ce37486e70dc62e545c685cf16f1427e84f8d24a15f173c5ba509fa15e06fc1b18371055a066c254909f0df21de410e8237038d427e1be86e70dca1e4c3eb8275213e1082858c5550eea214c40350af86fa12a40cd829f1a9242c4138821b21661be43eb90af084142ce10f876d045e06a466c50b1853e35241be84a903361ba437386e3215e10843eb87d90df21bf4405879504ee42c45dd8bb50b921552858c6e90dca1b8c2ff8555177a17245db50af8882322a853c4cf0dca1b8c35182dd214d42b61be842304f242ae3ec87f50f2942a611e81c6a14f06fc0cd86e70dc6152429d837106c60aac32790a708f642ac85482790f221bc43ba819b0dd21b8c0e385d70b9a2e42855c6e70dc60df449289291246188469f50a983364202853c29f212542960f181c4a147066c14f90818aaa420413c50a18dce1b8c1b883630556193a84fc6010c062e4a84ec7750de21e4413c509b81b6322284cc14901c909ce0cd8273212f071c84ad0510f21424e14e8cb0a1233524847c29f04f142364058554a1171e3c844c84f0ed1421e84190810aa9421637386e506e20dac1478614a1070a0413b4717909e1c5a840c80b20ff20743c946f390761bca83ec0c5002e02aa83dc627167541e63128bdea0ef33440f18d20a0eb007c006507399ae078c6a150718de60012837c6e70dc611cc326506d838e416e82d8774a0d7155440690698dfa1bec00250678ed2213c37550658292019a831c017001941860cd8554a0bf0e1482ec7b720b71bc4377c6ef000941662aa838520af201c82ac8530f6d1bd637a880990121552829c83b10114146429877496b31ba437385810afe2d62827c19b038d41362b9864ea09706741395049833a09d220ec37d0839) (ReplayFast.packedGroup 6 0x3f44d3874704a21c1439580ba806b00cc11682188067305464c86e90dc60dd41b88207192a078457840318dc61ba489489df006a00c404b8099043201ac1e340318dc61b9c3748bfd0a9a14ec1bb837506e20d8c0678019006600c40c289e10b4e2aac8b48caa806b1b8c374837506c6269c3bf838f0046005c00d8019006a2f3c20182210af21ca41268b368e531b8c374853b06c60ddc0c28aab0dce2ff489489df058a124c0c680550db2094404280c318ae1cac8af87050c3e211432f42218dc61ba44d3877f071e00d45e784030032008c1ba83710412067c37186e92252277c0c680550dca2ffc1168af70612095c11080c30f0a2184394438f8efe1b8c37489a72252277c1c790f7179e009c8ad8c0f18461ba4371854d0a760fcc1f18bdca2b7002c37486e706ea0dc400e8ac7182a081c8af85630ad6167a87bc6e30dd244a44ef89a70efe0e3c2a4854d07710e3e00580070dd21b8c373853b06ee0dd41b88363003e00840c2820f040e2aac2b68563071e167c5f790f701d22f740438c568eff1b8c37489a70016001c89489df031a0154578802504b2459c613877f0e0a1cac06180bb07f201f45ee90f722b51dfe12c80250dc61b9c3748bfd058a124c0c686d90a9a15243a3877f108a03f48b583bf0af207a432f81bf0c3e457a8b5c00b000e1ba4371853b06ee0d8c87b801f17ba303c0c280871555459e37186e9134e2bc412c912913be00943738bfd058a124c0c680550a760ddc1b88363002e006c00c81851556459c061872b0e0a1d1c07e916981ce0aac02051678dc61ba42a6853b07f20fcc5ee5165831a03fc06191638e8e211c39551618a9a15241ba8371041e0efc613515f8dd21b8c2a4853b06e20d8c23f82b322bb2fbc0758040871f1ba4371854d06ee0dd41c9801b071e2f740678bcf134e009c0438c0ea2b71b8c374854d06ea0ddc06789a70a92100c1dc8bce8f3721b43cd5159858a197407f915790924556400874aa2a7007400651518616055a161c5ff0585449660f8d150746348256ecd0719e20dc41b18cad055644924f0c6e90dc627842bd8adc93c31ba437189e1179d452e8a587f6a29f14cc396c747108e1fea383c7070e59453638587f2a29721b43b0514981fe2dcc0ab51478c5e1e4441bc853106d45161739080a28706640ce8ccca2830a84020513f8dce1b8c2b8864ea27b15a430a513b81a2269a56ec58115e127862be8adc93bb278431289dca27311e43264c278dd21b9c2d386e317fa277c5788bcf0b0200ac61350939a16424c67a51358dd21b9c2a6854906ea0dc410383b90ade167a899c2f50439426e2ff909aa2630dc41b5828ea24f1ba4373856f03f61682892c29d00811cc63858730a0af415c2aa509f8dce1b942a485430c2a185c2f8844e972f15341bb8375007e03425cac29f0d3e353a5c8c5630dd21b9c2b781f10b412e0e14f8040900b20142aa4b738eae21843a247c38e0e20a22d4c5fb0531169e2d485570b4d187641587c28c2f18742ac8616958f0dd41b88209041e288e00890628f071c2c3c14205840a06e2247c5f10ab9010637186e7172a1b945cb85490a8644cc020855f0aca350c2fe84571705010637186e7172a15242a1848f0082122c2278b8293a7097420285e685870c1435b4041891e1ba437285bf0b821b8c2a1837706d6427c0208a2300e6058a020d1330dc61b9c5ca86e917221b945cb86d90a920ddc1b884eb06161adc59f885f06aa0b0c1628703158e274c412810b0bce01042008b72a13f1b8c3738b950dca2e5c2a485430bf617f484f4b3f861613ac33086b71337210c413c86110bd123e37486e50b7e170489986e30dce2e545c88b970db2150c1bb836b091e2b1c161825b167e44943308843108a1c0c382885f104e179c29684050d6e266c185806b224d449637186e7172a124c89489d2967f1b9437186e7172a2e5c1b8836b0bf617fc59f8d33053144862a6837706ea01ac068448f8dd21b942e086e706e20dac24785f122621852247c6e322421ba437285c106e20dac2479137167d123e37186e7172a2dcc24786e90dca16fc2e09133172e1b642ff8305057e1984421870310be1adc2758a2300e64492890c6e90dca170437186e7172a2e5c1b891210a9a15242f8855d0b2244d2899c6e30dce2e543748b910dca15342a485790afa15ec5638b73226644e42b285f10b8244d689a83b6a2731b8c3738b950dca2e5c3748b910afa2b1c1b891390b82448686e8b3f0bfe341c69986e30dce2e543728b97167e17fc89051398dc61b9c5ca86e5172e0dc41b5856705222cfc2ff8d072243448466b5137835a0a62899d1330dc61b9c5ca86e5172e15242a1844d170617f4692474d8e161d32899c6e90dca159489985c0a26b1b9c372837506e2157430a8575035a0822899c5490a86113c37186e7172a1ba45c8857d158e1b941b8836b0c3a44c60d6828ea25f00ec00650cda19a210a896c84f100944ae2b385c0a25315241bb8371020d44963719129224a288a894c54306ee0dac0b1512782c6288a892c6e30a920ddc1b8836b0526041c6448b3f01ae274a891c36b06c61a7c17a512184fe322288fc5f7222944760f18af08def108c00287d7103a1bda88dc54d0a92003c1e05119805a1dcc387c84f0e1d445e85881c6a22b1b9437190bd899e)) (q (ReplayFast.packedGroup 6 0x277c0748bef084a113a02ac6e30dce1ba45fe837706e2152408389df058a15341ba803101a2269c3728bff0616062c36c8099012e1c0c61b8c110f5202d41ac40338dca1b8c3748bff061613ac3738bfd0db20dc41b580550e06217c01982c30d6e16a45ae40338dc61ba408580bd16ba035c019410b833e015438187990dca1b8c3748bff06161b9c5fe810b16ba02f605e85fb20cd042e2ff82bf051102f637486e300aa1c0c42f86e517fe0c2c27586d90d6d026637186e910be1b945ff830b09d61b9c5fe86d90bfa1ada04bc6e90dc615241bb837101b2042c4ef40558dc61ba40c580310dce2ff436c854d0a92150c1bb83750e8a210c89489df09260b1407e80fb004603640688be5134e009c5e783c108ae17ec2bc8660806744a44ef40318dca1b8c3748bff0dce2ff402a912913be063424982c500662d7404b823b012e026437186e9017a2aac018912913be06342a1837706d6057c0869105049e00345dc885d02620c9c3868bf70ec2141c0bb424f8dca1b8c3748bff0dce2ff40198b5d0bfe0c1404c80310db244140068bb902622fdc26e86810d65025e37286e30dd22ffc3738bfd00662d742ff8099017a2aac018912913be0b1424980550db20dc41b180e700820abc30f865d10861c0c3ab842b1496093c00680d3012d10ae0c684eb01ae4542127c54306ee0dac0af4033806602641b8836b20ce0a3c2b4822d037104ae0c69148806700cc1b8836b051e0a4c5c881ef035a17ec37286e30dd22ffc57b8309017a2aac01980310dce2ff489489df058a124c0c686d90a9a15241b8836307822f3c8928575073604ac0e48b370662093c1ac87ab0e0a211432e838f8c3e0aba095c6e50dc61ba45ff8309017a2aac01980310dce2ff489489df058a124c0c686d90082076c073832d0256269c12b8027044b0d6407e87ab0443211c3a3412b8a9a0ddc1ba809f019d026637186e92252277c1ba837106d6004c0078099025608442b08155851e427a04cc6e50dc61ba45ff86e717fa15242a1837106d60262095c00f22521ba4373854d0a92309c88d83b90ada15842d040bd86e20d8c05e82af006600c437186e92252277c3728bff0dce2ff42a6854906e20dac2b9812b001a004c007828f16ba17fc04b85f520de0ee45e78c27224a44d42b08d24812f1b9c37285490a86025c227861682571b8c37483630a760ddc0c0810d0c3e1b9c5fe912913be0b14249818d00aa1b945ff86d90256034c525809709d60c2c2fd8155219a197205ec0330dc61ba489489df0dce02f42b9864f0bda17d404bc6e50dc61ba45ff86e717fa15242a1837106d60a4c2288096817b010401980310dc61b9c3748bfd2252277c3728bff06e20dac110800d0026003c05e828f0c4a2d745f785ff044908ee52584eb01ae45445b980fa84731eac1ac42258a9214ec1bb837506e20d8c0c2847f0aea07640ed8211014a0e6c2ca909f195a30ac07b8c8884431b8c37386e917fa152429d837706c608843128bef08f6034c0c042218dc61ba489489df0a9214ec11080d3196211ec11242218a760ddc1b181808257150c1bb836b0256057a05ecd0b0dd21b8c1b8836b00260a3c66c8c8b04fe2d7201ac2f5177100ce05e80310dc61ba489489df06e20dac019800d006a088414986e90dce1b9437185490a760dc41b1856904720aac309804101d62fbc2138479227e11ea110c6e90dce1b943718b5d044215a411c861484431b9437186e917fe1b9c5fe85ff15b900d637186e90dca2ffc3738bfd22622d742ff8add225200cc37186e913be00d401880bd001a44c411086e717fa1b942a4854306ee0dd41b8836b06c6185c11c86150aae1584104844f008610ac069842721420314350815f05ea2fbc1558c5916d631e2110c6e50dc61ba45ff86e717fa2d742ff89df0a9a15241ba8371040e2bc46138221047218542b083c084731ba437185490a760dc41b185ed0be20acc23d915c844b03ac5f7422199e2335c0f08c2a817b1b8c374912913be1b945ff86e717fa15342a4854306ea0dc41b58013001e081c613911b077215b42d085610133115c14c809797ca426c5ae403580661b8c374912913be14ec1bb837106c601f40c29169155500ce1ba8363012e093401880350dc61b9c3748bfd2252277c1628493031a01541ba837100fa00cc011800f018a03f44d38043008a1d1c1d9870504121cac11680bb04ae2bda019c0330442305464c86e90dc60dd41b88cab041e026204bcc990dc61b9c3748bfd2252277c162818d00aa1b945ff86d9166e08f411d823918ae025c019819f045a2bdc18490ec8133079457840358dc61b9c3748bfd2252277c1628493031a1b945ff86d906e20dac01a802301fa1d2c3848849013215e433085fb0bfe0a4c5ae40998dc61b9c3748bfd2252277c1628493031a00d401180fd0e8a1c0c3c28c9906ea0dc465580990412447464a40998dc61ba402a86e517fe067c1168af70612089201ac36301320dd41268034813332646519129013208dc05e9161006608862b18d32817b01f401886e30dce1ba45fe912913be0b14249818d00aa25bc4b68023001e031407e89a7008601143a381dd07421c140e1872b0ef602f437e83f90f760e0204cc6e30dd22cdc01a809780fa1b8c37386e917fa44a44ef82c50926063402a8023018a) (ReplayFast.packedGroup 6 0x352c140876119b51bee5778bd2822b0d8c1b882ad1a7234dc6748b7319fd01b61bd836306e20ab4374804117a61b1c67b8cc50336071c570877b0fea1eec37d8385000a173c0288115189e01b45104bd39a9e33d46858cc305ce425a5e8c3630a9214ec1b5821d05ea2f1e0698bb988fe2ee2588caf3162234da579cb0315e52d7637386e30a9a14ec1ba836b06c631ec6308c6d18ca066c1bd8bb3049a0fcc10e85ab05ba0bd45e38c6f179e2d7422c8b6b96d619425aec37b03362d725e7c4a907952dde3748b76978f087416e8c6501a62f1c5e6c64b17712f2e2e88bda95bb1ba43718add16292f1e3748c57053a2dde84b8b7700812ece5d98c7a977708dc84b4bb5806a11e43284b9b8dce1b8c0188bf30af62f2a5bfcb750c462f5254ec6e90dce2fb43118b8493b715242a1845106ee0dc4083853b08ee34dc69f8c8b19623524220845f153a2dfc07389da962334bc2308ca2960711742318ca695cf1ba45734aef9606326484982a119c12bb64f086e90dce298c33d8ac9176a16045cd4a638dd21b9c3728a6283831ba437281c10ba22bbc33c8aec95e734fc22f8cb095cf2b9c8488bc693c31b9c371803113c22bcc2bf8bd08fab1a443ea8422961f2ae45878b32957315f42bf8b1095671b943718abb157219e45594ab596662ad4587c581161d2ee62ad84d108792ece1b18371055a318463c8c6516e71b1c5c14b7195d23512575c6e70dc600c45f9857d15d52dbe6a78d390dd2152429d847f196a118c1508b848de341843784b6b853642025b4c45916bf0dec82f4b5da16e108a561c6e90dce2b0c85a8b6f0afa2dc259bc7d908452c9e1bd8d4f1a1a350414f845d0e02071a586ccd9002230ba581d093053e0a8c64e4ae19a9e1e4c6864ac599de015484b8d0495871ba43738ac3158a15ec55f4adfa162071256acadf15c215ec56a4af38dce1b8c4f08af295ef1b1c2f043bd8dce1b8c1de4af18dd21b9c58c8b170af62c32574ccab1a0a1b1c8a04add97b217445e943bd877a2b74311862116052b7637186e7077a01043128b2a902f214c40b4ad3a182071a567c57b15d12aae14f8d0095372fa433d8bea901f203c2aa4a9980220032531cbfb15de16045e64a5f8dca01045b1867916d1292e34386810c01264e2e78993010e298a524c5d90ba600c2519c19b159d1c8637486e315362a642e88a5e8de72c345e285d1177d01360b38095000a1bcc390404b809a001c0254a018316036416080fe93bf009c12b805d22c9277613480cc934f145c36b43bd960e41ec59343bb8776151c1de499b881e13bc2a8496d882e033242fc6e505a6183c33741638326058a422c30b0d69210e2f987028f57125c28d84090aa10a261b6835d05111d9e299914b02f512d624483a682ef062c283811301da05dc25a914d0ecd1ea60c5830700ba055a3ccc281050e3b7a3c2c005218a048a396c2c5092614cc39680fa8efb1df40e2477f848e08723aec5710eb91d862b38d328c03042c69286e50dc61b9c600810b0a92150c22b8be706e20dac3008b5e8ebb17d4837475781b21394095472f90021cba3a5c25d080a02fa3a3c3770a9a0dd4068801701991ca6655845f1a751c362a68549076d1c2e007800c8e1317c484247058bda1584381c56b0ab916462c8855c82ab13ac8a887030d6d042e0aa810a8e07219c37ec8010eb916a668590ad1a7d140e1cf83990ada0f020aac22f02a9122e37386e313b9111e2f6855c82ab15941b8836b02a90e3e2ba82bf8aca157204bc097149228cc08f8a00812f025c546811317650a262ba824c849f0fbc1e5423b8dca1b8c35241318e161d9a085c6e90dca02f62b285c0816b2fe42f3409980621b9c3718bbb0afa2b4a04bc11902222aa202accef1a8a00ce14f8d0480631ba4371854306ee0dac018803302c6292a019c6e50dc61ba45ff830b09d61b9c5fe854906ee0dc4019810d012e008c02a8be50132122c0c582c501b203fc5b98152812f1ba43718033021a025c02a8be4812f1b8c37386e917fa0dd41b1836b06e243844ef84930dca2ffc18584eb031617f406c81530eb21c143ef844680ab1b8c374803300aa2fdc26885490a86113a02ac6e90dc601542808bef0a9214ec2818bdd06c60ddc2838aab030a0fbc23c8033014a11fc2fa84a901a610ec2a18219079216ec117908508ad0156019810d00aa00c437486e30a920ddc1b88107186e025c4ef40558dd21b8c2a4837706e20dac08389df01ae2d7414782930ad234ca01ac37106c60aac2b982ae806700cc37486e50dc614ec1bb837106c60604555805517ee044c89489df01ce010401a8cc521f61a8201ac6e50dc61ba45ff836b06c619d43408034812f1b8c37386e917fa0b1424986e517fe0c2c275818b00621b642a6837706ea054c3ab87030e8a1fe407f8533004602dc89d40558dc61ba42a4837706e2026437186e900aa025c5f280d918fd026608389de812f1b8c37483630a7600cc1bb818115561b945ff86e717fa1b642a4854309260b140748bef084a11ec26b861f0cea025c2fd844c812f0c2c27586b31336197202ac6e30dd20d8c29d803306ee0604555816903161b945ff86e717fa1b642a48371012e2f942fe848b020e01544ef802301ce03648ac838f0081025e37186e906c614ec1bb8181155615242a18371020e))) (q (q (ReplayFast.packedGroup 6 0x1f41b18375049a14ec2a683f30dd21b9c67789db0de627843a387bb8ba21eea3a3c6e90dce2b52378c03900fa0d8c1ba824d0a7615341f98371055a152423b86e70dca1b8c10e82dd0e8e045455b848b047e0f8c0cd823d077a2c7458c8b1b1a161bc469f4747807201f41b18375049a087417987472246276a55bc07d06c60dd4126853b0a9a0fcc2a48477022a0f8c56e4ab395da1b9c3728ae30cf62b2c2be8ba2847f34e411f8d4e8917122c67a4aaf972a34323a3c55b0dca1b8c35082f30952448c674874719e9276e1f18ce88f3b1ba43718b150f1b2c942e78b2a8ed32acc55c8ab70af62aba245cce908ba33aa04cc6e70132122a3a3d07319d508fe22e8d4081331b9c5739091159d00e62ad86e50dc600e435084cf00721b8c2ad86e50d4608fc63280990ae631e40ce857518da0dec35084a905ba155c3738c6f08ba108c3ec87f50f2a09dc13d861518a60a0c63a46d9833a09e2217c37b070108fe371855b0dca00e435182f30a760ddc1b181810dc6156c37280390d421d1c351403981320dac1b18769048e1b6410e82f5007215cc2ba85490a762ee201cc363013215cc1b882af01321da412382190db2007400685750ade1c341b585730a9214ec23b821f037e0dd41b881d3035e08448a1802300720a3c2178d2d0b5608fc6858c8b161a09fc195423f847e0ef23b4c0990aea156c2ab86e90dce1b9463d8c6d18ca16ac1bd819d0b821d8410f8c5d065609ec140861518e91b6600580990ae615d42b781bf0ab6155c37386e506ee152429d837106d60d8c1238219043a0bd409d80d3026a041c23b8035014e074c1e4806b22422e5c0f7828f0c2a276c1de8d2d047f2ba43638b9b008208fc58182a11945122e5738bc90afa2b62217c37b1a290cae0d48555225a1da211fc6e30db2180401880410916094c195818d057208fc3c6882b0f5a1e741ac82a5060a03ac5ab4099961e02642b8842f16922eca510c36306e20ab45778a2115862dc25a4c56d158e15c41b18371055a1ba437283ef16922d646a78cf51a162bbc5bb867b171e173c5bd4b598ae20d8c1b882ad0ada1ba43638cf71a8e343414f8ac321660e3431090af17092d262b8836306e20ab4577804080671b1c02089e1006633ba217c0990ae20dc41b182ad1766093c1f78b49085e2bbc02090b31a5218848578a9c969315c41b18371055a15b42ad85570dce1b942a4854315de0104227861321662d146a38d4f0cb6352a5a2c6c71a51297e52f8a4b0dca010452f867b1711026604c8b0f8d3e3392571cae30afe2f0a3a3c5570dd21b942df85c1046a0f0c10980af0e8e02b2564c5d10b9e2af61bd90c1209d1bce37486e30de51bd637286e30dea292c5d5867917512ad641d8818953701042e78b8490ab1b1c34847bb8b022f6a37ac6e50dc62a6c5d342758d221bd442a409996ba09d404c81aa8f6b067484047098b561552325c37115e507061ef83ca83571b9c37185490a762ed204cc56b013233a46988cff0356034c3258ac70e1a2b0c14e8ca2835734e467f8ce906d60d8c17a8cbd043a0b9c11b9113194502662b585570dd21b9c37286e30132034c563870d0c96194422c8a210f7606ac6778ce113c207043da82dd0e12429c559c6e90dce2ad2384cce1033a0dec2ab85cf070a1edc3b088530e1233243c8908319e11ed6563870d19de278467085570dca0dc41b58ac904e219ec3b0870905222d245ac8abc838306742d5845906f6292482c41ab88b2034c3868ac70aae1ba437281ab1a0a27840e087b5214e278437486e704322dcc55a47b593c2086c5b98aec8357034c3868ac70aae1ba4372829d195627840e081ab214e1ba437384d1161e2aca0d5cac70e1a0a7465589e106f6086c5648aed043e09c42e783850f6a1d844278c950ed2078c0d541c189a207023ddc45906f62b0c6778d0503361eec16e909704f22924531d0bf0f2d288667b8d4715a62b0a325c0d31799026637386e3013200d4328442786f6066c88b415f85ce32fa04cc36b06c60bd42b5855b0aae1b9c37286e306ee150c29d837506e2192c0c08a21013233dc6778ce119720b9c564842f084e057c6408613012e33c41498b4481330d8c22c836b05ea086c37486e515a602646828b6516e6298c5db8ac90cf210bc5d64a638dd21b94525867b17ea10bc563870d14c52dce0cd821f06f6173c1c287b50ec2213c666876903c606925b2cd0506ea0dc43b082090e1a278204cc55b0aae1b9c372837106d60a746558c9105ce0264564842f084e31f43098293195a2d161418b450cf22d0a564c6e7158e1c345648aed0afe15f45ce409999560dd41b8809915e71d841044ad39a1a0a7465a4a2186d60d8c17a837b0f7633dc6708cb90b5606748a247bb8082116410e823706f61ba4372819b038e1dec3fa87bb070a0e0c1ef85cf07422d945c7867b1a8e2b0c1e5842f158d09d637486e50a9214ec1b88363055a04541bd827508ee2bbc5798041170e2e1451089210d8e173c2e88ad319ed28861b18371055a01046a78cf51a1634fc37d804103361ba437386e5046e174410e8b8f171a0b74378c6790de109d62a4853b178e09d237dc67b212d09d65e8823706c60dc415686fb15de156c2ab86e70dca0dd41b8836b06c601043638cf71a1a066c0e3877510a61e4413a827b0c2a) (ReplayFast.packedGroup 6 0x1b9c2ae85f1043a08dc0af87630b5634346a78d4b053e196c02085c917191d8e1bd81bf0336155440388530eea2bbc8274725846e1bca33bc5490a7611dc0df819b0dca0dd41b8836313260ab433b810d043a08dc126807d15de2c4402081c716c22e1c3bd83290cf60bfc3fa82e90e7e1e8443087630de634dc6038ca30d9605e407946f3837e2bbc1b18371055a152429d847716221ba43794677837e0d8c1b882ad0a9214ec23b80390336150c1b5869f09ae045410e823702be086c33b8d0d198a353c570823f164e0f2414f811921d2287233bc53b0a861a7c26b81bf06c60dc415686e90dce19dc37a8a5f0e4a330c69f8d0b05ce12bc5d78bad0afa28ca4c9c5490a7611dc0df86e906e20d8c156912305e604541de823715de2c44379ca9b0de50ef60df912305e6152429d8477022a0d8c1b882ad05ba264c4d18a49077a342c5778b76934706fc08a85490a7611dc4c98b1115b9264e0df836306e20ab42a4853b08ee1ba41ef8aef16221bcc42bc0410ba22e1241ec0b3012519fe0ce867e8f77298c13c479da0aa1e4232ac0330dce1b8c2a4853b06e20d8c15584790ca9185e67a819d19d20dec37286e30a9214ec23b8ceb09160e143db88530f221f4c211841f0952185c13b82dd14961a9467b4617887e1b9c372827b0c2e33c432d860317e11e3616e90968e8f434c827472588ba2aaa379caef16222af2378c03321b50e0682e83808cff0a040d1415f9a8e057c682438d86c60dc41568aef0082448c34f86e70dca2f4c1c6862108c62e4c33d8cb486ef1fd439241af83320caa02ac463070900e61bd837d1a5d00ce01c83710aea00cc1ba856d15e500e629d854d007201f41bb83f30066073402a821d0e4206ba316cad319ed0e361b18371055a1b9c2a4853b15de11fc0208b610c422d9a1bbc03900fa14ec2a683f300aa1c841b1803900fa0dd412681af0439073e53a8087133106ae00d8a98809b014c02640358dce1b8c01a9079008100d6310862716f100ce02a803900fa153429d80330ade15d41f981ab1a622b546828035046e1c840ce803906f632fc029804d195500d6019856f035615cc6a2821d035e0bcc6a3803515d106ae01985750a76153401c807d07e615cc0e78d3707c606ac04441cf806615d429d854d007201f41f981cf13c2022437883e30d8e34e20e7c033035715d42b7870c806700e403e837506c60934019415f82be2b1204cc65b0c5902263748747011216042be8bbe81131ba43738bdb0afe2f02019c055007201f437486e70dc60ddc10c8033013215b42b88cf51a8a08f43b4838903560f1c390867f220e264c0444099806600e403e854d0a7602643ce8cf50ad60fcc4ed81ab19dd0266019821d00721e346748cf506f615ac4ed8ab707420e043db8853100e33840d7819d039d00ce02a80990de60e3488f8032871b187c1b88363055900ce2b683bd071a1da40198d468de7026430f803900fa153429d837106c61e741f989db055a1bca3cec21d00aa00e403e854d0a76448c1f9872189a20f2a379c6f315fd1c262fe8b228de71b9c3718b1d0c462c6204cc21d00721ba437380990ada169c1d0878d19d2276c670837b070206743db8853100e06bc0e7c2f30e1233da0d7c36b06c61bc417a40998c3e087401c807d06ee1bcc3c68a49013206bc179910719721c840b38c9881330e240e780988f1b08f401c46f38c3e15da378c0550ab64452325c81d107906a60cc81a8872b207442b41ab8dd21b9c5588b190afa2c5a044c031167615f455d4055811215d41ba856d06e22bcc0448575161e02242b883630aea0dc415681ab007201f41ba824d043a0b7402a84590ada06bc1de8cf51a162bbc84b41af8dce1b8c524823d19de33d467b86c700622f7c2be8ae4835700e403e80890aea0d8c1ba824d043215b41bb854d06e20e241ca81ab0412083c11681af019a44a402241ab807201f4044857506c60dd4126805508b215c42b68371039e08f43b481ab1a89073e1b8836319de33d44f08627055a2b0a02ac03900fa02242ba836306ea09342b8856d06ee15342a4853b06e2086410e81cf00aa0824107822d035e006c066800d0c9611ec1ef86f08c970ddc29d8363026a060a02ac1cf07be00e403e80890aea0d8c1ba824d043a0b742b8856d0c960e34524876919de34ec1e5819b0952341402a90ac8c97073c01c807d011215d41b18375049a1ba43718a490f19073e04481cf06ea15d42b6864a839f00e403e80890aea0d8c1ba824d0ae215b4371809915ba0e340e78cef1a8a08f458e86c70d3e351a0e7c6f30dd21b9c3ce89e0813300e403e857506c60dd412685710ada0dc41c48391013233bc6a2823d03570ab41de40898a7600e403e81ab0dc6156c37281cf0d460bcc2b9854908ee0ddc8838b1101111e763a387bb15e1022629d854d007201f41f983c70aae1ba437290a7007201f410c879d0cfe022454a80851345073e0d585731622073a559caed13c2173c55941cf83562ae410e81cd039e152429d857308ee15bc5654ad587c634c2565c70d15952b3e5bf8bd8957306ac2b98b110aae1ba437290a715712b2e696809916e12ae61b5836305ea152429d81ab0ae611dc2a6803900fa0fcc10c8add078e0f2c33f81390de31e74044c089011e260a0d5c1ab0de11da63738768956f)) (q (ReplayFast.packedGroup 6 0xd601a8089007217d4378403580720224019803500db17dc86d4035811216a401a40418b562bda01ac1150072153429d837506d60d8c01a83f3049a1c84899403580720224019806d07960e3401c806d0e420dac1b182f5043a08dc577836306e20ab402090b317a6188401a85cf153901b61b1803901120dac32a84d105ea087410d823701461a0c036800c871b10b486d406d95de01b45e98463071a3262341c0330866436a32ac0390792022401986e90dce15241b583630caa0bd4069855f0b3e16845c58017225d19561b18371055a2bbc52f8d0d0eea33da11fc37b0dd900e6044823f007217cc37840398d0608fc01c869f19d100e611f836306e20ab42a4853b08ee00e43748b1115de01044908b850caa12a434f8cf519d6173c83946558dca1b8c35282dd0d3e33842e49080847f02242d48655011216a411f81148ddb066c3be423f847e1a0e2d48088847f195404485a9047d172e20285330ffa20ac41489d28b5300cc37486e70a9a15242af859f224e0ee211fc5490a7611dc374837106c60ab42d48cf71a1a353c11f829f00822b245c245a986c60dc415685490a7611dc3728aef162201044908b870d8e19ec33c85a8877b0b740afc21f043500c62ea85cb0061022668a815f077a1b8c2fa86e5217a022230bc247003a02ba044c033077a057c2fa86e70dc6193422c837b0d061bb40448d471a0a31c42d5819d07c64162044c53b0a9a057c1de85f500661a0c37683f30dce1b8c327836b06c61c8417a870d043a0724559861701111bb6019855d0a92150c1ba837106d60d8c123801d0efe08640eb82f50362034c108800d006e029c15f8457027210ea0afc3bd00661b9c37185490a76057c2f991388cef0674856415f8cee057c22c853b0a9a0fcc1bd86f31a8231ec1f186ec8de714ec2a683f306f616ac1e584a90de606742aa8807101a214c3fa87b70fb20e141f1842318dd1bce1bd8d0110ae31920afc53b0a9a19dc1f983bd00661b9c371864d0ab2057c6a3872918e20f8c392899282bf057c29d854d0cee0fcc1bd83cb09521bcc6a08cb518f6117c42b46f3877a1b9c371853b0a9a0fcc328829b06f615242d586f3033a420416e821d03920edc55946f38b561bcc1f18c6482bf14ec2a6867707e60ef41bd815f06ea0d8c67b8ce119d6093463085ab07c6087416e87a108b21bb65e786ec8f43067437386e316d519de01985490a760dac1b18677048e00740e3821d05ba0bd423c87bb07be1e823ddc3cb027202ba3d0c29b06f61e846a08d0d196a067422f87ba8f430a6c1bd85ab0f6a1bce1bd86e50dc6340464e845f0dda0e143db8853100e15544af867912c519de32a83bc8917067401986e70dc6193c14d8676877b1b94371848b077a17dc85e43bd89160ef40af854d0a9214ec1b583631a9e351c67b8d0d0f42067466282f5043a091c1f98c7b07c6014c1db8b691345122e52483cb0952122c3798d451a7631c41f190728de729241e584a90916152429d847706f61bcc1f18c6518de31e40ce845d0fad1bce52483cb095214ec2a4847706f61bcc69f8b110dd91bce1b88363055e00d230bc3e318f5122e3798a49079612a42a4853b08ee0dec0af8cef19c2122c6758617033a1f5e21187d7103a202c38685550baa2e6a524c53b0a9a0fcc1ef86f30c2f057c677861719c1268e01a86e90dce022452481c915ba2bc43108bca8e4b1ba437290a715b900d601a86e70dc62b3a1dec54d0a760dac1b18675077a1c943d082f5043a091c1f9853b0a9211fc2a683b71346292c1f18c689347351465586c708c6268a525cb4514931b9c371803117be15ec5e2472582be15342a4837506e233bc3928cf49443058c4edc2350435264e37286e317ae2e8433d8bd88f43153429d87210de60fca37ac211006e029a1decb11077a152429d847706f615343d086f5043a12a412383f31326268e371854d0a922f641f18c71076e2e6a3d0c5490a7611dc1bd854d05ba1bcc1f983cb09521e844c9c6c71a7e31e442bc3e30dd91e862d5837b0dc62f641f187d518dd1bce019837106c60abc0e343bd8a9214ec23b815f06ea0dc46778cf509161b1c5798aea84f301c400641c7848e00740ed415f877a057c34f8d3882bf1bcc01981bf0336057c1de837b0d3e1b9c2ac86e30c9e0a6c3268459038e214c3c887d30d06156437386e30066193422c864f053634346a0827908460b7425483c90b76086a379c3bd037e0dc41b182ad0de6447c6868aaf0eeb01046a78cb516de118c56446f38a9214ec23b81bf06c60dc415686e915de2c4442b86f28ec70bcc10e43bd82be15640df819b00661b9c37183bd0f4216ac327864d0536116467f8683007234bc33bc555101a42043fa8a4b166d0ef60af855900661b9c37186770779071e1bd819b038d0ef61de821d046e16ac3b143bda2460ef406984d11325071e3db8775070a29240e346778c9e193422c829b06f6066c2d589a30cee0e124d1c5ab06f6066c82b42758b561b1c13a4993837e153429d83cb07e61c345638d211a521b1c4f047a19a6206fc2a6854906ea0dc469b87258d8e1d8410483b713c119de5249116877b1c941de415f837e00cc0af86830ca9057e33b815f01a606fc2a6853b223e1c841f98ac70e1a28820afd123037e1a7c08a836306e20ab433b80330dd2) (ReplayFast.packedGroup 6 0x196c69446fb847a070a34fcd210dd215342a4837506e208441e08c1f13c21da40f380b30ba2263a321c05320d118b611a82188c03159c2ae441d904e1eb220dc701209d0ab60198035055a00840eb81dd162a0a6c08586e90dca15642e0821f045e334410e81a505ba1db467d907f0502412a156c2ad006a15342a485430a760dac1b18ce5047a2c3434f83ef003e08743dd82f4855b00d401982ad162a0a6c01081d70dd21b942ac85c1043e16fc37385490a8610743008d25083634a4363862d1a5a2ce42fb844d0dda2c7c3018af88837349401986e50a92150c3ae85f30c8634742268d2d19f60e7c1e18b2f0cf22ca420d8b208c5b1804692865b1a422e4467d881d19a118062f785ed168a34b220ec033006a0ab401081d70dd21b942ac85c10dce1b8c3008b3b083a042e0858d24883b17ec2ff86ed15f50ab601a86e70dc615242a1841d0c022cec156875d0bda18b2156cd29083a0ab2316cd25089a1c22156cce506e20d8c1568b8319f5107637486e70dca15242a1837106c610742f785f70be60ab46728cfb1a521134692829f16022c1c2fe8b08883b0dc41b182ab0ab21b9437485bf006a1b9c37186fb0eba17b43288aef15fe18b420e8b351666200467d441d8c5a116401986e90dce1b942e7841d16722c6c1c3859f162615ec6778cab053a341220ec5cf0dce19e420e8b2d07862c6257fcd07195a0a74678441d8cf217f44008d0119c20df420e819b15fb2f8c59f48018cf22004653829d19d52bbe01986e90dce1b945838b051612173c57f83870b3e2bf42bd8d471a76350c682867910011bee3728aef16121bec3638d2c8df72bbc6a78d0b0df633d2580cb810ba22c025a4c29d0f6901960278064967f17242aa4b31a1561082597c6e70dca1b8c5988b2d165e200633d8800966f0694595c76b20a2071238ac7150f792c9e0f78b22964b0f741e34b238032075a58ec2cd0ce12c5e10e83c7014a2c4258ac02103b52c461a28182961f127424a8396961b319c6348550960717dc26980d30875161632d858495ef098c0684af388ba0e12578ccab19520de2576c82721f12bae14d81d895d3134c0698ab895cf0d9c1b6829295cb0a8436c4ae3830202ba570c31504be0de256ec64b0ef12b462b78ad095ab11741c14ad388160e6a568c1f103ad2b3e2098774934f0a0c4d34acb88b20e12564c56d07352b1e35386a306861df215ac2cd0cdd0ac615a835d05612b1616e908e958708dc82744c783ca071225ec4bd098e154255dd08914bd2ae62fb843c956f1c6c0334ab386be0db41574ab1a1960e0a557cf8d08823aca555c441083d2a762f78a9b8ac2157254cc2a113bd298e162865494bf07840d24a4b8546413a3b2c76506b12036406883e8f471d943d14a498952108a500c2810351277e140904893bb078451949d387460e0a4d3c2a12091268e0f781b49327196c302496d901a15524b1d06912bf1e54824492185920aba436d04901b6107a430c2832091215e349855c90a71f5c3c7484f88ba1184790484788823b12422c45907be0e7a41dc1dd03ad20ce5f1876e906309fc40c482b88820a0c414c41f21564122032c0b320e21c64032481d850220668248813a11606a2408c37d000920365f1841e8e030df438047d586fa1f52405c40313bd201e01982be8e5b0634396417789be05da0aac18b02a9200e36e8b3e900306748304757891a1d5a3fec48d140112d61fd84b48ff71b7442242c38dbe0b0a3fcc6e722151fd616790d88fe30b2487847b38dce3372330c6df0cc1197e36f865e82a7062c0a941578316055a366c6db0d9902ee0c780ba8cbb1b7c32e46b18dba1ac20d2c19903490e0e1bd8382834f06640d341a38332068a061c18f018502fe0c780be8bcf1b842f340ff831a03fa07dc18d01f503e60c680f881fb063407e46b38dba1aca35bc6dd0d6d1abe36e86ae8d6b1b7435a478b8f661e2a3afc7b30ebd1f1640087f08f4b20043e2476590021d92002c7a500091e5e3d287968e831e943a047398f4a1ce238ac7a50e291d563fa87548e7f1fd439f47378fea1cda38dc7f50e351c4e3fa87128f9720ac3e547e7908e1f9a3efc8470fbd1f0642387c08fdb21843f647c790c21f1a3f5c86d0fd51fde40e88328ea720743a94735903a1cd238cc83b0e311f6642988128e23214c38847d7909e20c23dbc84f1021155640685548a67200c29947b18ffa14ca3d7c7fb0a651eb63fc85328f4f1fdc29943598f5e0d6237fc7ad06b1001637f8004883f0df420f442386fa108a0bcc18902f103060c780c08f4306748414277833a09da0e2c19b0389070e0cd81c2870b0dec1c2417b831205ea3bec6e3134d1dd60cb89dc8e97065c4b64729831e1d2a392c6e113a51c360cc910e8de70b3c88446f180262b42376c2cf21b903460cb80d08197065c06540c9832e0322067c197019d03360cb80cc82bb064c0ae415b8326056a0b0c19302c106160c88184830306440c045eb8dd217aa082c1950209041e0ca81068ce71b9c33946d78dc61b5a338c6e70ce119be373866e8cdb1b9c336417f832205fa0c1c19103051b5637186d48da71b8c36946d18dc61b42367c6e30d9d1b0e37286c28d070c6c874465586b214cc87987b08b531e9c1ac438d86b21ecc3d84115803e0e7a044c19b214900e62aa90531031)))) (q (q (q (ReplayFast.packedGroup 6 0x2fac36a4ae18ad2111a4a3c21904362b844a34bf38ad62bfa5f8c263013e03325f7c19b033a3f525f6c22f04352fae1a3833d04392dbe19f8b6e97d30d1c5c94be7867a1b4a5f2c3c707960e6c1cf8b918a262e425efc22f0ace171a5eecb8317b708bc10c4bcf95c209324a3c013045a18a44a38bcf03792f66186829697a3001c5dbc21b043206e40de8bb7061a2f425e7c30d179d2f5e179814297ab0bcc3534bd3843608645e8c339179f098414b4bbf89fa058a5dbc1bd059e06e2100c011040206e24a3c22d002618a416781bc9177002c55c843b092a11fa0e6c19d03363f545c1822b17962efc5c18bcb179e07340e3822b178e251c5c1822b1792004c1ef8367033a086c18882eb06262edc59d8bd111760f8c7fb48bb833a39dc7278d5f1c5e39cc1d1814911752f4670283e31b712ede20a85c0839b07345db4bcf84562ee40db4b3b80422cea5e6cb35078d105620a85ea979300440f78bc89797159c5c14bc983720c540dd4bc783e215bc0dc8bc5800e07625e1c021073d251e5c1819d033608ac2b38bc1061a0c4c0db85c70b820f34187894703e23f525e0c22b04352efe0de8bb9861a086a5dbc22b04312ed61b881ef1767155c0ec49a38022268a4a3cb4515fe10444a34b938a421b5a5c6c0210aea0e7c5c68b92975700640fb81d2962b15d458a4ba981ee00ba5d3c56f15392e8e2678ab8861f0874187821884d7090413582189743148436a4b9d85d604f45cdc31b04352e5e51084ff02812e4e5c983ca972b1b1c3174b9380420f1c59d8b91892e266a5c7c5f1057d2e362898b8b8a360f2a510c2f30d4a086c0a0831d14412e261668b1d0ce618d415f4b8784662e16176821a826708d44ed8079062204cc8814b83833a06647da4b7f8aea00845bf4b8184320cdc1648b7696ff075c164821d066e2de65bc821c96f70cec0c24b7984322dde133830f052d2dce0f8856f0b491ce639c87da96e3074c5b7c33704392dae113821896af06740cd81930322065c66f8b570de22da461f8c1b16d602cc6318b65803a2d925b5c19d0336337c5ab8b69183632140cb819510e603dc64d4b69832e065400c801103de010a5b3c19703222d9612380a696c3117c84e4abb83c2070c55d877296bb007c1f780a896b306440ca905520a20e140e280eb01da26ca5abc19d0332332a4ecc197032206544ec8973010e26f25a6c5c10b860c645a5c4fb0d852d1620582650bd52cee2ba839a9673155c2e38b358b822cce20885ea9663147c0bf4b2f81e60e143a087bc965b1254594c51b06f12c8e19d851902720602590c0d1163f098c10c4b1b859a0ad433986350c7a436a58cc63f05692c4e24c86708f670b5c3d94b09a1d6088a583c51d068619243694595894e041a2c8c5950b212c162b181b69603133c1e44ae184320ce410d484589de13d421d471f8e3e1cec04a884501e500c60188ae0897b00c425e499b8062266a3d5c0310f551fd601890fe8aa300c43fa43798062154214bc03106f10a5614b836505292bfe2f5826515fb08a410c41c18952070257dc2dd0439263e14e898e900f201c5534a31822628c257cc04f20d12bbe1ef842e935f27dc07389ae94b727ac07489aa94b328e45498111173d134e06984d3027d27964f28a5b0232296256fc2f304352a360ee85889493066c56f4a4783ca070a500c00f2221278614e9048931f1b643c890512151201e5d88111148d1536029854c90031c7c04947d9a1de1eba01cc03900811f5601081d88f7742343b4d07f20911d8611b82188ebb066c85890a88e9f1b1c3ea470980320032374c0530e9d1b9e26883c88dcb2a0c53880eb13711b8e33c8a8c8d3f00841ce4629845a004c0dc4543803200440f7804886e300441b8453b8bee1572245c1e303850dc60f781b886c70a1c0d342ad966209da148c1e3034a08ee86381c28217084c351403585e6276a019c01b0e1500c601a8761052234741be80311a5a16ac0858cd103321ba4372880f0ee200cc2ac823a806700c469685ab19a20a4468e837d055a0d8c11b80330dce1b8c1b886c71a52193422c848b19f50dc60cc837d0e7a205c2aa8be3006617841ef839f08b20dae52483ca8657196c3144291806234b42d5810b19a206641568363046e00cc37386e30eba34a436382910a86157c690865b12e21cf440b8837008221143144291821633440cc85fb0dd21b94371837106d615642e0829119f6087c1408917065500c6018853b223e347229dc10b19a2066437286e306fa4234402907f211214ec2ac86a305ba1e8467d453b8216334437486e50477170410f8a0119f500c60858cd103320ab41b185fb00661ba4371837106d6154c018853b047612a41e184cf052233ec1cf8d1d050211642118b4b15fa2d322a6c167012915261f78b2486eb087c0d2436386ea0d8c00f80210499150e019855c8a770ab437486e50dc617142df82130ab21a8a11dc2ad0dd21b9437186a10476156485342ad86ea0dc41b583630ec2439415688071a4a0dd4316854d006a0ab4019855d043216ec1e383ef019a0f24254821f043a0b742af87610a92150c29d8d21161a310c34f801b0ed206943b590510fb220dc37d870919ca0e7458a845905360264694875d1a3a19dc67d47698066077483b8b2319c91c2601986e70dc60e841c385890c9a) (ReplayFast.packedGroup 6 0x16e11b80408003016c00089d9032e06445b2405b8002073c1e18197032601dc0038b67161a000467c854f0a7a073c1f980530786064c0cb8077001e004c004800700f2087c0c8805b042604f465d405b8aea0dbc1b98b1503ae07741088afb05360dbc1b086d90f1e422415787050cfd00066888ce3039e0f0c49f837306c209345ff836f032e06440c98195000212a402d837306c209341b78197032601dc009800f040e333c03f8197161a08f460e81e1131101fe0c88b0d047a01fc60e81e11499016e10e82dd186e19dc6198c5505560a748568a5b00b6015c4cb4677809e08f484b829d1871073e33b8197032202a400e80ad046e30bc0c981cf0de2305410f8c1e839f28d461f854b17fe106433b8c230a7a065c0c880a908f20dcc61781cf06de0074107854f077e303456c873b1832267c64b4ad9982e323c4cfc3a308be267a39dc677185e073c0cb8191015200746118a35187e152c5ff84190a7a11e41b9836f041e002c00380ad046e153c1df819306c2000c25484d5027a1b5415582dd04261cec32886730bda195c2ab81b915b232cc60785ab14652b6622f8c47133e0e8c60d4a358cee308c688499f832e064c0ca899f13ae28d456c805717e130fe0e78d1e96eb413c36c8973846e2bea33bcb2513b1073e33b8b2517fe065c0c884a912e62ffc20c854b0a7a0dbc0cb819106c22dd40278c4b187e11ec1578c3908c20a840e7474f8b561d3a5bacbff1866318c63b84190a9614f41b7819703260d8423d8c55055e11841508b7492e72d946118c2f015a08dc39dcc4318020d841b782b30832152c29e84770e76108c3e9905520a225cc6798c4b195e2a548274973832e06541c18c45182600a40158972988b065c5258c3d18322a54014899898870d841b782b30832152c29e8477032e064c6228d351942339c23082a316e91cee20c854b0a7a11dc39d8d351942339c23087018e02070a39dc36106de0acc0cb8c0108461f4c82a873b20a2070c61e8c9718322a541c18999004e03c2600c45d08be32ba33bc7050ad619dc86d467f9a4619fc667467789522ffc2a2853d083217cc26b8b250cee308c4eccc41009e2c3233bc4190a9614f40c886770c2e30dc600847913b2013c6398c5508be2a544158c50952b065c0c88193032a310a4eccc011866312461c804f0832152c29e81970322065422f847913b2314c4c180e701062a52629c82b18693006622804f18d519de0cb8191032619dc6228ce719fa013c63580ad015208dc005813d19420b7488946778832152c29e81970322064c0ca8c01187a337c0278c5f0152002c09e8479192e0b7422f8c430ced30062f98559180230dc629804f189230e46278c3498a731cc62a8c51189f117c14e882a988f117c14e8676986f30fc0278c62980310642a5853d06de065c0c8819306c2065461780ad01521b5411b8007001604f423c82ab042630043288c3708be108c3e99051209e310e4d78057130530de1b485450d86000c65985ab0b8216640dc8c0f14652ffe5ff8c411a3201442688cba985f065c0c890c8985717d486d4c27984e082400883b70089309e2a581970a9e06541db804a981b014461e8c45188e152c1b781910326153c1b98c0d041e0efc0f283a3140e043c5294c23832e06445ae4b759332015c50e41cf839e2dd260fcc1d199e2aec6714c15832e06440c9807500f2001c1e180a89823204c13b4c0f982607846494c0185ba065c0c98237042601d46004c078bea1572600cc39187a444c61f4b0d8a9614f42a7854516192ffe0cb854507ba04ca5fec1910326134409f4a9b8ade2a6a37cc6f90db12fc60cb819503ba00940258c0c957f06440ca8a5301ce27124cac197032a2afc4e7802513292fbe1ee85c50d320f225eec01903ee012c16581d897a310345f8410183ee04040254bcb859e0b1c0ec4bc58766006c1cd49839306039c4b94481858a124c07e9163018111f6240853708f91ebe1ff84e10f5d2ed616482610392083a32ec2c50cb92ece2928184970712bc21049a3893a12541ce493f87de0f1a20ac41515a617aa442c265168a105459d487b8ae6437a439c4990cd918a622f841e8a87105c06744ff89fe440a168c1d9067e0b1c01841b5970606d45f6426b8032004413582d105962ecc0dd426b80861d2c2a141d587820e720e6c3490a4a060a0dacbef17062d5c5ee8241048a091c10981b5052e073418681c90ace06da0dacbef170607b40da81d504d603220eac01913460b1c5da41b597062fbc0da81ed03aa0064008804283ab2e0c5f781ed03aa09ae2b3862883ab2e0c0ea8b5704d616862b38bd084d72e0c5f781b503da06745e581b7058e0b4c14581d90aea15cc1dd85a11b3a38241358e768b4306742d08d97033a09ac43945a1833a354c7028e0d0b42382a0dac1ed05a20b2c0da81b7000e2eca439ce731cf639e42d0c3a30cb624fa135c0b310e62214015887a83ab2fbc5c18b570ac607c42b7826b0b422f141158bd90432089c0ea4bd98482084c5ec422b843608741158227048a0a5a135cb8317de2d5c135822f17b12f162b781f10ac60b4c1668bc503750756115856f03e2158c1098ad103aa001c19b81bb058e0a5a5ecc1f10ac6086410d8bc7160a09141638bd8928f08b44a34bdb968a2f6a5fcc5f30c012fde2b1884297eb)) (q (ReplayFast.packedGroup 6 0x14ac24987a914361bf463d835882570da42a285fb06062ec43618197133a055c57a805d04ae06544ea854b0a9e202c5cc812b0a5a13948b28ba50046009456683c1089a17dc2c8412b832e26740ca89d502ae2bd44058b9900ba095c2fd814b03222a14644854b030e1ea409587590dfa00941108acd01f61ecc0b48a1b0dbe0d62181c303143617f45d285fb0857152c2a28456860717ec0cb899d02ae2bd412b860b175a1b740a5819513aa32242a5836f030e19cc63d87f90b2e2b345cc82c118da0d620abc5fb032e26742a5836f06d2055c403830304b209745668bad0ff2286c2ff913716850c0e0ab880709d6065c4ce860b175a16d45cf83ff00be0c0c0cb899d02ae201c3058bad0b6a2e7c02f819513aa0dbc1b4875b0856322c5a1460b89d61b740a58197133a06544ea8191150a32242a5836f030e064c5528405143619cc63d85790e4a20b441787c30e5e0e3464c82b9159a215c3d9863b1732025c24885110f61055e0a58197133a06544ea85b30b7a2eb45cf805f09d2182c3ad81570dda035c5a146ed86de0da4645460b832e267420283038f960f420a5cc8903222a140878197133a06544ea835106a60c1c0a7830302960c2c57a8b43176216cc5d687dd004a182c56685fb0dd91f760cb899d080a06544ea854b01864594397848d092620b45d28a1b0bce15e460b460b95ea2d0c0cb899d032a27544998b5706de0dcc0118025004e2b345cc9069035a1dbc10881a30b22182c66a441d8d6e0ffc20e40b584ba101405a47c78326065c4be8a2b1912095c12e8a0d0b662682304c195032626c4304860b147a286406d8c848e9b16c454546af87fe017c3d687c707a102de0c8819319122934358844502262d0404b85050db6065c4c084df135a17ec0c3860d0c1e2a04533848d01b20af405b444599121ac44d68a4d0bf6065c0c88187032625ec4f68b410a0e025c36d86af0c1a183c5148a1509b2123415e80db016f3234257844518fe1f843ee8c350e9a1eb405b80fe8d5f06440c989ed066a141c0cb897b135a152c1b7819514622a2c26e86af10ba219443587c30d9a187c33885790e4a28b42cc8597185a2812358ca4d0bf632242a5836f032e06440c981950232047c4ba89a91682025c3438505065227d44ff82ff0d622174432886b0f861b3430f86710af21c944fd85990b2e30b44f149f5832206540c989a90c1a183c4fa89e91487036c64649a18322064c521811115451b4e0c88193191214f41b086d3012e152c1b786710fb2065c0ca85990b2e012c64e8baf004a00ac4d04c9d8322064c504811114ad30c65b18c309933009416080c3029e0e32618c54b06de19c40cb899d032a27542cc8597159a30b60258025175f30c43638c2c96c7153c1b986630bd52d0629e83610da618dc15f4a1b9912286c5d74807991206440c9880694e30ca436644518a960dbc1b4854501b2035c14984511681291684c87330dd5286e0c881931489215e644819103262d8c5388113143516de2db8856992b15cc2ae4b938d4e1a942f98b92992308dc0564c8b845e0a62644c1910326050465d4c818bea11cc21e4a638926298a63fc3dd079131f629e83610da92aa636a86e38dc61a0433d8aa88dc71b8c5424c6b832606440ca89a9090e124c4fb863913f91ca63a6873118d505c60b8840504ba19541ac814d02a21cbc8aa872902ce03ea0b8c25d02e12a9612e8493058a0c2c63e817182e205bc0b583590e5e45545524c7d861613ac202825d09260b1432a853302da05a4398872902921cb263dc191150a064c19a832d012e18ec5b14c6da2aa1cbc2488c6c98f3152c0c882c1057a295c53686110f6531be2a5836f032221c443486cd0c3e19bc2fd860d18dd18e629e83610c721b5a63bc19103260c8c1948a7718eb18ec04b46b38322064c088863b012e065c4c2840505fa152c0c3885f056a26fc55386a50bf6353435988670d961ffa31dc53d06c218ec36b4c738a7a0d84638c6d718d21b52637c6b3154d31b6013840318d703fc0a480c298d317cc3534c65832e06444c0825d150d318e0c881931512044c5174a318322064c51849ad8322064c0ca89ad022626e2552c729029203ea522ca4502222a924dfc11109d62a9a3ecc191032606544df81111361197e36f82c509261f6432f476581ce0ae43b2817a98c306440c986870cf6201a545c191032619e4518ca311515317e2fb84cf07962e4c3544c5d88ba2aaa62cc00b099e2c0421a84f518af268c1bc4c5588da194a629c347049a15cc36b4c5189e6440a625c8471f8931261be8da2988b0df481141d597fe0752621c51308f130fe3a88124986f091c0eb4c3389e6058260fc51f030101ce0398bbe982f0b4c308867284d309a40684c1580a60012607c19b000930361f483ca97ff0e74204839e97e30c5414742bf8bda0afa596c5f30d512c361e4840707952b661ea86e6949b17bc35c86a6946b102c2f549d98be218024cfc0e5023209da4cbc5250da514e61248243052d04be004812f00f5140e29b85390a05262613f87a383521df61de82768e770b7410d467f843a1aa412486d68cef101c2fb88450bee2ae4596843a839f003c83141798bde1ae435386a3068e1df209ec37d217101fe19382e90f4605e203bc2dd055900060e7800107be2ffc2548b61193d) (ReplayFast.packedGroup 6 0x16a411c886b21de0c0c19280970d26314c2c8860104210c960c9837306c21b343118a1f039209320b5c19300f206444fc8c891456046c4638b5702d5055e0c98079145632240c889f90236231c5ab815702d719d463e80970d0a41aa0abc19300f228ac644819113f2046c0ca89b1032e25f44638b5702ae008c0128a0920d21dbc0b582fb05f228340d28a190de606b43bf8c5a82d706540c98079136205340cb897d02ae00945048027146e0af450d82c50dbe28ac644819113f22d5c08d88c720d2008c193854b06de061c2a78373047243bc181816b0d2616441df820f042215d4300416b832601e4515819113f20c9c0ca89b119120dbc0c38361012e2cb4288876502d50c0e0ca819300f226c45048a37057a286c1628493102a06444638c8916ae0da42a286c30bf631f4330809705cb2cfc2c342bd832a064c03c89b10a961ecc526860f0c1a28645218a3c82af0534095819300f228ac0c889f9064e065c4be854b06de061c060872f02ae0af450d866f02a2217c5268a1918160be41ac42bd8326065c03c897d025606444fc819513620dbc1b0848101ce05ae1578a1e82af064c0cb807912fa04ac060872710d61cbc515819113f20c9c0ca89b11912187c0ab8a1b0902039c074816b143e28fc3668649012d055e0a6819300f228ac0c889f9064e061c0a882bd06b20bec17c8a0d143216e40a5863102ad0af60c98079145632240c886e10db6302c4d080970d2616b40abc6370ab905460ca819300f226c415c82bd143e286431d814a829b02fc63986a51a5502fe33a853d06c206440c98c89100e01e405f8a2a8257064c03c8a2b032227e419381951362065c4be8c89030e0dcc298852d07fe10141fc8a59134228ec2da85b1100e283c09586b510d20e3416082c51412286c2cc8a348257322429e819103260d8433a80bf8cf602ee36a809680f332245ab8197032204ac3ec8111130a238c0a68079017e0d34172832518ee286c2498151100e26fc3fd886310ca21a4110870702ae03fc39480fd02920fe402680ba82af322409581110322065c4c287d9029a01e405f834d05ca05444df88070ff6219c6368a9110ca1f0c1928a61064629dc011802514ae2ed42bc859b0e4a26820a8cc8902561f64088814d00f202fc0c881930652025c1928a61064629dc0cb898505fa05444d0815713ca16e429e836102e31b5436b864721bd055e202805d04461e24875872f104a030c2f38023004a15e45da8a5682a314f42a7837306c216b42f586d510861b5a03cc197032232240958111130a064c37086dd13422a9c2d885b3152601e402f8c02829b065c0c88c89025604444c2853d03260d8412b825d13ca26842d98c71032e0644644812b0222261412e89a10326095c4f285b51526017c2d988070d4a1b8c4ed8c4c817f0644644812b02220bf43ec818703260da42a280bf0a5214ac243848d092612445508a9f14362a4431c8c79012e0e34637867518c2183436140bf8322322409581110fb2064c05f82b9058a0af453b8a1b14da18ec04b814b100e26fc3528c610ff6219c42e886b029a142c550863f0da61acc4d0414d832e0644644812b022226140c387ff080a1b344d0861f0da5052e2a583690a8a217c3078b2d0d8502fe0cb8191191204ac088898505fa1f642a581870326153c37f90f906b21f2c8aa8c6d1522052c05f81510caa26fc274814d14b203fc2d8802313420f042bc80b482a3322409581110322054454841558b3617aa0a8c52700fa0644644812b0222065c4c2853d0326153c1b083e5152e0fcc1c383891542142c04b86d50dae17cc35385b71526017c1e840bf830e04ac17e90f902960e3443486ff0e0e065c0c88c890222261429e819306c2054405f852700ba017c4f28a590b7a201c35a86751551052e0cb8191191204ac088898505fa064c1ff840514b226842da89e500ba2c22095cc89032e06440c381930a9e0dcc0ca8a8513aa26740a5812b02aa055c50d86df092614bc5268c7d012e0cd40b883031759054637f86550e0e054405f452f832a27540ab8a1b09261b7c0aa814b032e26740c88a851912061c0c983690a8a14bc5d68aa504ba10140b88bb1066a05b40b48331065a1b0c04b84811616215c3498023004a009c5668b990b222ed2297c191150a322429e81930a9e0dcc1b0852f066a025c2f586d50dae182e2b585ff8be6436a297c19513aa055c50d849302aa04ac0a58197133a061c2a7837306070c0c226c5790bd50d5e27586b686071b7c40186611762212c2d9838d04ae2bd20abc1550256052c0cb899d032a2754644854b06de061c63d8157181219cc2bc80b5175a1fe42cb8acd009600946144157991231ec0aa812b0296065c4ce819513aa064454281870326293463e80970db6055c5d6825d02e20e34295848d10d22e9435b860d1761055e0c881931912293463e8c31012d0556095814b032e26740ca89d503222a14644818703260d5c15c82c5057a215c50d8b430c76025c28881570c1e18444038ba509d6123406c86b702aa219c02e805f0ffe2bd452c84050b6a2eb20abc19513aa0b1450d82b910ae152c58d412b832a27542a585fb02560ae416288571636286a095c3690bf606544ea836f0256035c1498b428257065c4ce815715ea095c0a5819513aa32240c3812b0a5e))) (q (q (ReplayFast.packedGroup 6 0x65c4c080b700f2322429e836102a20ffc2028a7d150e1b5c36a85b118d105464d68191032e26040128259032627b426f82c509261b7c29e818706d215141b0872910d220bc29984ad0ff628c4361869301fe2a1c05f90db0ad61b5a07fc57d0e49030e0c88197130232240c9854f06e6030c632825713ca16d453e83ff02aa03fc2f540c380f206440c989ed09be065c4c080b7191226b416284930dbe061c06180970a0a052c53d812b02a205541ff840507f229f45438a7f0b6a16c45a289e51462297418386b506662bb20aacc8900f206440c9809702a214144f684df016e26b424986df0a9614f41b7818706d215141b081950ffe219c3fd8a310d862cb435485f708a21cb4157847b0dc905461b485450cea1b0c545412b8322065c4c081870af2166c095414b804e100c07cc7290a65030e03c8191032627b426f8197130202dc64489ad058a124c36f8187018603e42bc80ff0257172c54340ff8a7a0d842c686d70bfe1b5207cc191032627b40cb89810a9e0dcc07c85eb150d03e629e836f030e0dcc1b084050a661ca436b86d5004617cc10782110ae61802061c19100f214f41b0850115061b5c36a86410c8a0c0c35340bf8a9e0dcc2f540b780f232242a5836f032e06440c38193032a02fc08984df023226044dc8a89018602dc3d986730ff229ec2bc80f9150e319424886e10e4a20b463687ff0572141463a8856816f030c03c8c89017e044c0c881191512153c1b980b718ca16642f540b78bf602fc64480790232044c0c88a89016e28c418584df0d6e21943e1885d10d6064c5268c7d012e2a2c28280c3032e26042a5836f01fe0d34366861f0ce215e42cc80f90bce2a1a07fc5fb017e322403c81190226064454480b714620c2c26f86b710d2219c0c98a4d18fa025c36d80c3030e0e3407f832f10ad03fe0c881951372065c4c0854b06de31b453d859d0ce218f45c440c380f2322405f81130322046454481951372065c4c084df0326294401280c30bf6293463e80b7012e28c4545830b0d6e218c11087fd1502184453380d71919030e6448079017e04640ca8191022626e40cb8981004a0964544854b06de064c33786730ad603e407f80c300ba017c4f28a7d0b7a436c51886310c6a18cc2f986e30dca32ca07fc191032e26041b7854b0ce603e42bc81951372009412c872b0e5e1f0441685e7150e165c0958a7a81f310142018a870b2e29ea05fc0791912152c1b781970326052c2228673017e03fc4d6897b01f205442028403145a165c5124151832e064c4bd8a05004a09640a880c081f3065c0c9897b140a009412c82c1032227b41b7854b0ce615e40c3836902ce05b40aa8a2d0dc21c9405a882d105e45543c180f903d6067c1428299142905560cb81950b2e012c6094151832e064c4bd8a05004a09641b7854b0ce615e4395872f0f8220b42f38a2d0b2e2894095c491075503fe1b7854b00f2111433985790256187c64481970322064c1b48195023e25d44d4815113c60b0412c802502aa27ec2cb804b13de30a4248840302ae1e040f581e9033e05ac060872b044203fc143829913d105ae0df819103260dcc1b0807d047a09344f341578326065c0c88975080606544d484910a7a153c39787a501820ea403e837f07c60fcc4f94155832206540c98c8900f2047c4d4819712ea009412c82c1116604845ab81870dc210143928823105a20bc435872f0f06030c0f590bb20e21cd438c815518d6025c3438a7082ab455416087ff01fe136c26c90990342019a05fcc8900f2052c1b7854b088a19cc2bc80bf0f66055c0cb8193135a25ec51681551449055e1b7854b00f2111433985791912065c0c88193032a047c4ba89a913f627bc0aac4050e4a1244013882d0f4a0eaa0a8c079191206440c985050a02025c31c89f6829706440c98c63023e27f2095c0790a960dbc222866e817f01e42a5836f032602fc51784450ff102fe03c8c890a960dbc0c88193023e27f435887f880f332242a5836f032e064c03c8a2b12fa04ac12c825d1412268405f8a1b0ff216645b18670817f01e40958c89032628ac0cb897d04ba26840a58259141209445098355032227e40ca89b106c2124c05f80fd01ce1fc450f40bf80f204ac3e388070326065c4be8257141a3224515825d134216d451c84e706a61d1441380bf0d6905360b3816f229e03f20a5c193032e25f412c8a09032a26c42a78373004e055451b412b8322064c03c89f9032a26c40cb897d145632241b7836906e605340ab807d02ce021450983d102a20d4417d82df05f2283450c814b1436124c09580fd004600940138a09146e06b410882990c121642095c19300f205340ab807d032227e40cb897d010a284c1e88a2b02a20be450c814b1436322417d8a0d0b66268404b816b02de04ac19387430e9221ac3e183250bce15f464e41518322064c6448079029a055c03e89f9032e25f40428a1307a2025c36d816b02de059c5158327032a26c42a5836f030e0af41128a1b02a216a411c886b04421b3407e861f091a19bc3068a3c844b124c162822487a314f41b9836118a61b54181c5b707910af60b5819300f206444fc819712fa055c0428a13191205bc03e814d1456046c19381951362231c5ab853d06de061c1b98023004a009c5048a3720d20af450d86df058a) (ReplayFast.packedGroup 6 0x26a424980b5069602ec04b832313d6030c060878b069e065c4ba853d06c202fc4f8806113ca16e40b8406180c2088a061c1910326137426d89ff13e214f41b086d50dae191c2db40b58322064c64480bb012e02dc03c80b90232065408f89a9058a124c0cb89750dbe152c29e81870a9e0d8406180f913ca0bec06084dd09b627fc4f885b113f602d42bc857b13de1b5436b85b70ae20eda060c8690322061c0c985330d6a03044ff40f98326065c0c88975030e03e429983ff080a27c42da89fa81f306440c980fc818702dc6448079017204640c881950326047c4d482c5032e25d436f818701f2279406180fd89ba136c4ff85bd13e1030e6448193032201e405c811f030e02dc36f8119032e25d40ca89a9058a03e44f280bb012e124c29e836f06e60d8406189ff01821ec43e185b30b7227ec12e85cb01fe19542bc89e305f21b5436b89e90d2606b42ae8573041103e617d82570719030e05b8c8900f202e408c8191032a064c08f89a9058a124c0cb89750dbe061c17f86b5071a219c12e82570ffe27ec4f283ff0b6a27c205dc0b7191201e405c8119032206540c9811f13520b14249819712ea1b7c0c386870a0a0ca405d89ff09ba0bfc35a886710d21ffc1c683ff080a095c4f889fb0b6a279205dc0b9065201e42828687016e322408c8191032a064c08f89a9058a065c4ba86df0a96061c2a780bb09b627c42d885bd13f6279412e82fb016a0e342bc857b10e227bc36685cf0c420edc4f9838713ed02ee64480790172046408f80c10652141434380b7032206540c989a90926048436f8187017627bc3d3886b0fd61b3430f862113ee030c20c84b0818706440c988b316ae152c29e8477070e27cc2ea906a8183064c0cb819112ea0ffc20289f10b6227ea05dc0b9065201e42828687016e322408c8191032a064c08f89a90926065c4ba86df06de061c1b084030f4e21ac366861f0c460abc4f540b9816e1b7c03c8c89032e06440c38193135a124c16280bb0bf6293405c811309be260463e80970a0a030401384030296030c3ff835304ae219c35b89e50b6628c2060c0790322064c64480bb149a02e40898c7d012e14140cb898109be02dc4d684930dbe061c3578079191202e40898191032602ec5268c7d012e141426f85fb016e26b416284930dbe153c1b98a7d0182030c2d88a31089a200a061c191032e26040c38a8718ca101407c40c1832229ec0cb898109261b7c2a5854f00460094528812b078102e605d8a4d191201e405c84ab1a5502e603c8c890322064c4f68b57032e25ec4d680c1023a22e48348027004a02ec5268c7d012e0cd428385fb016e0b1424986df030e02e4061884910961ffc1c683ff080a289c51685b50b62283a061c815058a124c5ab82e50cc102e60c9819712f6322403c89ad0182009c5128025140a06444f680bb149a31f404b83350a0e02dc24986df030e097412b8251017228b45058a110f4e1ffc2cd85b30f36219c51882c301f903060c88193191202ec5268c7d012e01e44f68507032e25ec2fd80b7135a0b1424986df030e03040618a2d02a20d4c12b8a0b0b6a16cc513841d146105460c98187135a065c4bd819113da141c0618a2d066a05541ff81510e9a289a061c25d080a0552060c193191201e426e84db1462289c05fc5bd043502ee05b8c8900f226b416284930dbe065c0c381930186141c089897b017628b412e84050182282c05f815509ba136c51885bd144d02fe0c980791912030c08980c11416065c4bd80bb145a101428380b7135a124c36f8187017e28c42de8a2709b605363d887cb079d02fe03c8c890186044c0c989ad032e25ec0128a050046030450580bb145a101412e8507016e0b1424986df06de061c1b984dd0b9614cc05f8579071a084418281ad1429030664480790182030c089819309b210ac51440c1832e064c03c8c890186044c4bd80bb145a101412e88b90a0e047405b89ad058a124c36f8b57030e055c2e587a70a661ffc50285790f361cc405f83590602030407e8a110b9a41aa060c14d018103f60c980791912044c45c811d016e26b41628b5706de0dcc011820f176a41a40df88570f2a039c13b82a4817f02dc6448079135a124c0cb81930186044c4bd80bb145a101436f8507030e14cc39885cb0af20b140ab8a0504ba05b4198832d0182284442b8023176902ee0c980791912030c0898507016e26b424986df0a7a06440c3836102d603f450280bf0f621ffc3e5886703d2282c0d08a270b6205a405d8a3083d305ac0c9836f06d216cc51882c3226e28520d0c197032625ec03083d282d305ac0c985b50b62283c35a8a30817f01e464480c30226064c07e8a05032e25ec2018a250b3602fa07ecc8900f2044c0b58197032625ec28380b7135a0b1424986df0a7a06440c3836102ae0ffc51385b1146203f405dc6750cf202ea07ec1130326065c4bd8187135a141c0b5815707fe289c2d88a310b6a283c012825902a21ad40b48863044203f20b5c19309ba136c51885b1144d055e012825902ab05342998731018105460cb819312f6061c29683ff144e16d42d88a0f14620e3443486b4818702dc6448079135a0b142a581970322064c2a2898113da030c528802502a205541ff840514fa2a1c2da89e5060e01743ab8457150105460c880c314a2)) (q (ReplayFast.packedGroup 6 0x7042af9022864b013c74083250dfe3f7a3d7c1c10f53159481247a59bbe034c70347a3a0d21c9a308c5651e8d0706308841903823cd231ece710dfe3f52308c4190382184431dc5671f69184620c81c10dc61dbc2b2845f06fe002c004819f1ffa0a5476e834b0c7a11041b182870c762d3c6cb81dd01ea184424b80488f3701440cc828714891e2e399878e8f130a0c0a48a1682b7056c1888b9a8e970114024826d018119f6021874b009107062b381c0888b3dbc37f8e50838319f422281c11e3e1e0e3718781853a1da63bd879516e907062228f1f088a070402787659f521bfc72e467d888a01ec6f746778ace19da314c27f1b9913ae22086288383067422f81c0888b111408680d4888b15942af876504fe06741bd842b0dda111441a880f0e6e1b8c3b48f8d0882181c210841f01ca19f4275815508b621743f584b68ed315647a384410c0e1084355867d09522f547a547659d42067403d845f0dc607043988dcd1e06013c37b8e370dfe3b5a3b0c34d212a0a123add09520911d667ef8757853a3d0a3a6c1290eaa1e523a4c79504ed1d1626783ca8e87118c1508b2e8e730f2c11b83df00990d561aa805302ce0f7c8388b5b07961d4410f84a904360b7409444ff96561cb203dc07b01a613fa097c46301e501ee2af83dd164a31fc11a89db0c5a04bc28a8b4500f62fbc26b42ff85fe203a27fc0090abe0f74592823513b618b45a284fe8e630a0439345b7850216da397c4d507950d5602983548e5b09fc0d3432583c63bac7a1827f064a0a12395cb2b034d0d565ad835500991ca6029906a8e4f1dbc3ca87a28e4b0a742d6c27f0b591c66224843489e71a9c329903480f700241ed83c909e601ea383c76b0eda414483f848b12e609da37fc00b0d3d190e1bd86428dfb15942af902a8def078c3b7877b0de706941aa848a8ac3347c2b08d228ddb1e543b789888dcb0a6c597428583c60a12371c45f21962f8c1b586368da73bbc2b08eec8d6f0dec60a4285853a07120e0c37b16be070414246b5854e076a359c0f501620112358c7bd0fb60e1a357c3e3085d1a7e5b38557048e071c0c38b810efd1a763b887970f451a5e0eb81db05920842349cfb903ca3e9a342c247043119de2af8fc288571dc42154661823603ca32fc2a1228d0c1610d830503b1197684682e5100919262ca821a826f002c1e181370151191e3cb885a87a708341e946418ee20d8a31ec0f70c77110414386290e72038a083c107008518e61d181e7175118de22f8384822f045c072463581520d140c0463388be0e0a083c103020e12940234631892a113a308c47918862e2a307c29721fa152c23c460d88b2052a16fc2df06f20fa41e3460987da0b7a300c193032e01d22f3c43b087a173624a845683eb07d414b45cb862a2ee22dbc29d0b5b412440c8791043e414456182188b4342ac20f459b8f7a0e0a2ccc337052d0b7e1eb82de8b2f0cdc2cb45878ab2155c2c3459786722c522cac311220516363b882371076069a2a2c6990a8913fe2e2807b062613fa2c3c469134610e22a2c3130d8514ce1e58b0d165114c629a853708ad14be2a0854708ad14b600c81d88a572cf453280e9139114a628c817e8a4f006450045018a0229ac07389cc8a0f0b2c083450181da03ac4da44dd939603a45344105820a272a26dc345030912b613180ce88ef11dc71b827f1cf112ae23483af023112460d3848d8ed21db2243c3470da91206140844c88ef0a041438e2e88ab214c30344538ede11463ca844d834e07745759048888b1f443ed908908571e5c4c4441d8332203c3b881e114be0d5451943f98a420fca1f2c13307910f4e3b781a687a30f745928c7f0a2a0fcc2a0840d02650eae27684f507910ea615181c515ba02621c3c38506d70f7c1b5435983c2297c0e18355843e1d821a9c4cf160219dc1e5435189da0de21a7c01b07660e721a6c28113c10d2e22a853f08a50cce17986a8865308dc3164325a18e069a191c29d16e90c1616e829b20950c0e105880e85ff430c3da82fb92e6413a172d08920fe1e8a16fc3db06f10b5617384af05590b0e5c883ca8583133c63f42bd831a298a15cc18d0ec90a960ce87ba851b0df44b64285833a1bda135c199210d095e00f88ba84a30cfc0c24239831a197a112c19d182908860f7826a831f063c3d7420d833241a20bbc32d02ed082e1bd8c0e83d709145b841e984d22c820d6cb7f162906861208b6a80ab0dec02a4187803a30da0b8c20d06da082a0b6c22f0b4105ae249865c82d3158c5e341578ac62dca0aac4eb0ff5025e19e809682a30d0460f4073863601ca0a5c575178504ae2b68bc482430d244cb411d86922eca08cc5750d3d03fe25187b281fb126458c40f985b21652061c04505aa041a060c40d019902fe2ba855c817715a414681b68173110409e40b786261a5c36140b586da0d9c14740978d3a01e628b86d480c314f40c8819306c2322405d809718e206440c98c890176025c03c80b9023e046405a80610a0227dc05b8c7d0d2615742dc821a816f14f41b086450dad02d633a8c7c80c306440c98c890176025c05b8079017204640ca811f1352124c0cb89750dbe14f40c38361016a0d2c19189eb018601844ff86b510ce1ffc1fc89f317261b52030c0b70dbe322403c80b90232047c0c881950326) (q (ReplayFast.packedGroup 6 0x2042424c56713f520662b888488c1315b440c434f8ada0d3a023c00f018a005c02343e587ba0f9216fc2df099a1822536c3af133529ae16e8165028929a6254814485bf182426182de9243071c0c3877f0d6a0cdc4904697806e1a5a1c7c5ef071d299e2b882be92fb1ae4350419d833a25f2530c56522011ad62b9801d048e2d9c35a8a608c03078c59b43b38ae21572009c0130c01092e1d985a483eb15bc0c3801d16ce092c0fc81f48d3f007434f466188be067414e86b10e821e5c00286610db10b462b182d094cb157c2b7812b069e0ecc0fd851b0b4a126423d49cd833a2732531c56f03f614b2522c01d0ade29124b1c19d12c529860c3824704962de23a6c167053a1d3208ac3ef022920ee00f883a94bb1ae42e34a598d722ce252bc22f0d7217024f5c5ef13d52606844829b13020692522cb67048e1dfc0c3821905e207e45bb476588ba1a6e14f87650d610dc634d855c83df2f245b481ef06e2089c522428d836a0a322aac1b50aa91ffe0cd87fe94a31754317424b8552092c0ed40ef831206340774a4d964a37b2522c1eb052d1d3e22e874e943328644ed8c7f09e202da50cc23514310b462b782d08d1f41fc1ca868f04ed26060ee81d28d1f26043474a438bda325251ec33705e928ee2d58fea947316ac7ed433386661d8a51bc77b0df528d635c85be8de7414484486f294631b1c3454a2f84660bac10d40cf84da033a516c51d0d9d28ae2f68663104928a610c82431671289e14f85ac90a7214c10d4a258c8e1a4250fc3130b8127ae35c89ea943710fc84c4a1987ba171a50bc23513b631fc1ee86990b8d285611b879285f70bec847415f8ee2057a1a4c3490dad05e60bc821c93d7186c30a83ab13d5284e11a83dd0b8521562d58854942322142e04a0f96a217245aa48298542118441449c98b5627224d0c6b913422932506c6b90c35282e14f90a89413416c854471f82ce1c7a502c0f701e1041601180f7020928060b381288df3067437c49ff8b5637a24fec571001627e41cd839f07960f1c23a899a904b15c4412465d833a16ac32e49e3833a278a4fdc009045e2eda4fcc3e907da0de44fbc3d909860f224fac5ab1db527ce14182d493e31aac2e049ef8b563ab24f6c57121bd27ae24f844e93d3430c3b886f28dab147436a4985854226124f3c2f309aa2e5c5c949e5853a0a847f7448d891a1cb24f1c9cb101d278678080d31d7d275677f80d31d790dd610d81e306e9057e0af81a480b70f7c02d49cd895e0b9c42ec05302ce217485d49cb8f2e1dc4005844c905b20b432649c9a11a192c5ca45a188c2168457241bb96d206ea17fc19b05fd26fe331864c9373433c04949b5852e14e4177821483772f2459381ef06e207640dd825f067e2f2c14b42d195a207c40dd82d1037126c65e58030904b194c3268825073d26b635389a18d42251e19e86d68c03251c1168600933b0a7c3b4472983361ca24cbc3ab0869261678b829d1ee92606355827b0c3525f614e906c92f711cc06a486985063f320ccc19903c621a24bac347174125b60ee821f0609258e14e8962909718b442589da8df30a7437c493385060a92463c0f701c522ee1bc84bd089610d2438c1e70e5921ae1478bf117711f862e58bcb051d1d7e3af87e090d3416c37d48678016155c1cf8bff0ab20fb462c474d8e9a1b62061c0c3008d219626a83c88de7078c379433397d2135419940398b5600e2431c557001620ea42fc11d028121763a9812890af0f7c04a48538432212e16e8bba901b1184150880d013118261e586090791212623683b107390b0e61182c290770fbc6118be4905f0a74854482d8ca620961a18ba090470a845ca4819875e11b41ce42c3927e0fbc59d82c30295202e2208420900f0cec0c048039dc2034c75847ff853a41a43b447fd9e46034c78547fb85e208723fcc1671cb91fc60698f428f971f2c3d84731833a1cc23eec5651fc51f6684a86d88f8f3b4c0698eae8d3b0a0434e47bb821a438a388c52921ae0474354411f81e6047c36c463981a63b2211cc23901c518ce74c80d31d4911161bd905d0c650c9631c81e70e221dac39641c195de41f203dc4450382034c192807b0f4601443d9c5671bdd1e8e2b38f60888b159c22283251f691d96861879716e911162b384448e7315947e244458e7207040da837b20d21e54069832500f615946f78f611e3e3f140a48445050627843b24739864a3b12393c28304ed18d631a80aa888b059c85d87850ea60b74092821d09521ce20e0c567038104be0b3812e838307041928fc086ab014c6f2432586aa3cd419280d3088a0d5478887271d410c960e083251ff11c9e028863d84fe06641bd87a2888b01ec6eb83558f8e1eec069837b088a1c9c3d981991ef23b74028828720d20d5437b863c8f8f11143e1c5651ff91eee0e084451ff11ece2af8ffa8e4f111403d8e028b6f148c0c04445864a034c2db872703320dec2224731a0d21cc2393c5b7064a034c0cc837b0dfe0144834872704fe159477746ff8aca3e322dbc5b706f601ec19280d3033237846e3827f06aa36ec37f8dfb050b0a140f187af8ee6422439645b7864a034c0cc837b0f5e1bf4222c73120d2014402785b708891ebe03d855f1c250c963d787b30f760a040cc81c106f61c9c19290688f77070403d8e108f67) (ReplayFast.packedGroup 6 0x30bc1ef836906e6065430782b90ab615ac17c8011051e0acc67142f9832e0654022859100850ae617c80d505710be617984d500c10ae60cb819116ca338c103802514460da454e836f05260dcc1b0860f032e06445b282ab002e029c11b8c2f07be06542af884305670acc5478500856732844bc89ab1579081e2b685ff040d095e1408490840f15b42a58025069e14f4036847a804b308c012407fa0a21cf202ecac30ded009e14e8852804b106c0cb819116ca0dbc0c9836906e60d84688807f004a325c12b820f15e20e8c0f2898b140e009c64986f1045e30e402e8aac804f106c688837306c20dbc1b4802504ae2bc41d1819700fe06445b2820f192e07944c5854f0bd62b6c12e8195138a294c602807d0dee432c1558383085e0efc28685d3057208ec1808290804b0094688841b032e06445b2836f06e60acc1dc8ce317ee081c66781e1032e06445b28ce306de0da41b9836105f21e44269860f1a32117c01344d38ad60e8c29d8bf70ac233e41a68cce87732c4c15942f9832e06448288b5903860f7c6484027832e06544c68027138d0ace03f8d110836065c0c88b6506de0d8412b82b3055626ea159c07f0a9614f41b7819103260d8422c847909a60aac1b78373041e065c0c983bf157e2b4437882b3053a079468142b3996e30f4028859a84af182c012407f8a96153c1dc4025883634440cb819116ca152c29e847f04ae1dec3ca883f12fe009458c8cdf054233ca012c97f0cea065c0c88b6506de0d84159807d0326009416e821d046e413c66f8cf308c618bc8248a75143a1b2c17c811100fd00961b783610566009436c8d08804b065c0ca846315ca26644e88cdf004a07124bfc19703222d946578c9712fe413c11b821d158a326a4bfc19703222d944bc4257832e06445b2841b2196095c4bf838507060f7c054800b12f20dec1b781970322064c1b98195130626bc0138029137a271c1038ac30de2000402b810f165a30ea4bfc97908c62c2c6794979995e325c14f8c9a84af432c0cb819116ca0dbc1b082b304ae065c0ca899913a2009c1c14257a196065c0c88b6506de0d84159837b0a7a064c4d584d312fe25e421783df01522ca412b49ab98022c6c652497f991e118c660497986f606440c9819512f226ac4db810f158525e61bd81970322064c0138ac312f2043c4bf441b8836133c609819703222d9460c8c1b053a106c03082dd0db21e4482a90511596308400f8bbb014d2b2e0cb8191209e08dc05380ad00160f7c5658ab88837304c0cb819116ca3064612841b00c20b7460d829d0db21e5c6118c2108be1ac220dc4a9184a065c0c88b651832304c6118c2108360b746238c1a8837304c6118c2108be065c0c88b65183212a410e82370836304c14e8c1a9687087c57a4b41a1120d8a59fc05115852cf638786ea8d5f1adc3de86ae965f0dec59781c295a32cf45688cec967b07840f28cd2965f2b0c3bd499586fa2652539d0550e79265653984228ea32df43a88aec877f152c1b7854f06e60efc107899492bf2b0c4af4af98a96065c2a7819515f20ee2246c27f09192cb60c88193027d166e1bd859a96570f8c5694b2980022b0a593c09321a2070a590cafb04ed29de5618a76951f321c13f8cce94e700143ed4977816605244bb49d795861e524e7c5752201166e002859a937706440ca8a73139e26ec07689d694e72a3c5b680e914e52a3e07580e7151d2c6e22f84631a792c4e5898d1096330a741518d089627347c1d18c1c96170a746844af9808607ec1db41b5836a2be2111c1b504450e060da8380939306d44e44303836a0c0a584c1b518292bd60da8b5a8c8706d432146b7836a1ada222c1b5088929c60da8a70817306d405c4aef836a41aa09ec1b5027900e60da803884eb06d413a46ef836a1bba375c1b50dd52bb60da907095d706d485d480f836a203a570c1b5211920160da8804901306d4404473d836a1cf2002c1b5000901360da804c95a706d45af4785836a1e1242ec1b510b92b460f381e5198d01960da8064959b00540064a09836a2822561c1b520d12aa625482dd00c12a9e36385da954b1ccc4634aa38ce22c4c24f84389543076413081da8fdb126c25084388f5b09b406842058ac6081227bc49509ee0de218cc3190d8512de3d687ed096d2a7e29181848f0f159c0dc4215819a1dd413182148b330aac35a82ae83fb089c0fe81b8837715d40dd4317899e1aa2184c31702c50956163859884470df4834415588820d8c386909901ca181c12a830904461e1c0aa49f3888227ca548c0410d8e2a42295c56d0ab91406280852a8477078411d81a69403014c5004a9784822bf2549cc5707e52a061d58a8095231a441ca881a95173f7c7f184411d9d2a2626b84ef078d16de05385b7015516a617c85a8950f00740e942178636085a2d4c2bb0b512a162f8843a8cdb128c3364a838ab60f2421d843d09ea2a0624a853287030e8c1c04a7f89da1254289837894fb2c3488683ca94f70b1c1668614875b0eb4569859e941312bc42e419b8336013c5044a778ef642a241ed0cf10790cce199872e93d715c457049e78aca27aa45dc9e70e5d0cb62fb88ba85730cb415c41ef803207ba433c867174529c61bd906884af17dc12b4a198ab228620ddc019037527ee3f88f1084430db411048118336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294e09f8b7b0285288e10d821905de0bac5114a3f89aa2f5a51ecfcb050240e2503c55909a2281c21e4a23848209a250ec6050fae201211fc23f0879281e2ac84d10b9210ea4fec4cf087527e602a84630f72192c411454384c6150a366c50b0d99275e1868a3c93a3151c24c811907e51b4611e86c711fa24a41a386d0934b0bd419c82189307260c4d28e9c8f1709fc1418f6681bf0a0c13b878b01bd271e14f84fe938b0c4c13449bd85ae09a24ddc2f104d10d5e1858356896b063c3e084b4936f13d4207829685b3129c16c866e8d9b189c36649b3936626dc4e380ed138526de07380e9158126ce52a89b301d6293a4dac5f508e210f24d8c30d067209a24d7c72f09aa0bcc5c947ad881a1eb232fc65f15c926ae2518409052d26961508ed893373cf479282811ead1a4e34981e103ce3f624cccec103ca3b2a4cac1e31ad926367fd83a31fed262e0f18d9c93070a7414f8eaa92ff128c1ce497985063b124bacc4b1f8121b61438dc490cf3aec13f8f809093212413f82872029212678182811dc520f677382811e0d1f4e19f80308a07145428147ab8aea052c5ff8515052d1e36525816721a50efe0a483be8ebb01ec2ae459d8b561d7201dc5710296046401081db0faa003401d878d03aa167417c89750ca11e3629b84a305f2121c32847178f221f4c43642738a7a00320fbc29f04e507ce0f981f704d11bc63658d8b1b1e0a0c6b546cb8d96367c1438d6e8d970a0413f8d76800300044d844f7800213da2e4c0011501161e0008a7c8a670004299458580022a0a12ac00104a9160e0008a928ac3000453642df80020b7a168c00105a1154600089f88a9700044fe453d8002212229cc0011369134e0008b8c865b000419644bd8002219a1a9c00106a508ae000822a82db00040b64479800214e21d9c00117210de60008bd886e700045e9436980022f920d6c001035900c6000803086c3000425e43518002266a195c0010f550c06000910c856700042a8429780020de2134c001052d08fe0008557073e14545ff84390b0e0d420cbc575107e205432d81970b9216142c181dd07421f5408c829b040b116404c41978cb600842ba883f102a0cac315845905360e743ea83a115190656000801f073229fc1e5419380d609a2066c0cd0eea2c7a0c8cac30f2a2b92091c9af143902a62fb843480eb29cc31b40678bea0eca030c4730295010e07b8aeb0e6a037a014c0110409009605b85c0800300940148cbb060234640c88193000212a409f8cf90016018464f854b0a7a065c0218c41009e319c61180a716ca344423c821319c6117c54a8852808700a465d819103260004254813f19f2002403082dd032e01d4378821f199e2a3c608402986e601441ee8c40804b327c0c881930d963104012837d0ac23464611830118ce32ec0b38042804b0004254806105ba327c5618795004a159c6438cf915ca09dc37c8d270506338c5218d22804b2b0c3ca80010952018416e897f19f1000641e80011a3200946888c9f060232ec6118c6702ce06440c9802900871e344594029860232ec611897918cd00960008d1906f600a40008d1906020da41b0821b05ba0bd401282b280530dcc1808cbb00a20dec3758717079a087c3c680668003048c1b9883d193e10641be854b0a7a065c0c8819509a6308c688847908be010c60e823f079602a40568001003a08dc00286ef19c61ef48288b2f0706413c0148982847f327c22f819703260f0c4ca8a3f00ae2692021cc9f107a308c688845f0a7a10642a58479032e065400b804500860e8457c81dd132a338c54a823e89a7319c41e804f193e0df400287db132a1084230845f1a4e3444643857108820afc691412386e6327c0c88193000e0024091813f00020f0c4ca845908c2117c6938d110ae20e7a091c83d06fa32ec02884d30246319a269cc9f1846134a4bfca8f04ed20f662086cb87ba0dce64f837310ca32ec41e8c6707922c041e384a91a320f7c1be86ca92f3014c091483d86e6327c61183c707922c0468883df09522d8468c412382461e360a48c868247327c575875302451e1e22f8ad28d9721744b9804c8247059c0918aa9077d183e2b28a5c8b37059c46d88b300be21e22c8c55f0b4915861bd8d108a9f059c20dc6c711d50efe0b38c3f15d90ee62b982be86e733e464f83bf07920f1c26884a900020f7c68c837d0836319c1b98237047a338c1dc84d39a22117c4ca43b9843a0b7458a829b13ae1b621b9cc9f19f20f2425483c707be0efc2688d1908360dcc1b083b919c6093414e878d04390ee61e383bf07921344254800107be346420d8c6706fa0ee4269819703261bc45b48c41183a20f457643b9878e0efc64f8cf91a560f2426884a9077215d42d582a11a4e0afc68c8d230172321a269cd1906fa33e4547895e8773327c68c83df0771106e64f8c2307710efe64f819703220da41b082f500c212a41e3821d07be08dc67c8cbb1a560b9c3748c6716ca444c67143b996c234421b7c237165d0c060698bfc85f317cc32942b98ada436a159ccbb18ce217464f4207845e1e1a012cc23032e064401280170a9e0dcc1038b650a960dbc0ca8c26840f081c1598cf8840f009400b82070a9614f42fb806d05f215ac004847f17450ace1b7819703222d941b082ab004a005c10380a7046e) (ReplayFast.packedGroup 6 0x141a071c63b019e0a1c3988e711e6a01ec7fb800b00121f443ed87332112001407188c706c6013c07a8d9703ba380c02483b105bd25ee03d839b1fed1cc603d88631fed16ee3c68ffe8b430f7c1cd434180f63fda07fc29511a60d040be40cf9dba00d607f8ecf019e3bc403d8ee9006a168477540ff81fe3acc0698ea11dd60a741be885305fe16ac2dd88651de503fe005807b1dd2155c0678ef1021a25ec1cf8035132e3baa01ac0cf1de2157c01a40cf9dba033c767829f10a6087c32e86010ace3b12067cedd0c3e15640678eb301a63a8477582a106fa11844e483331de5033e750810d00f63ba41618e31035a08dc1228edd0c3e155c00582a10e3e03543c88ae505ba0b9c62f8ef2806b01ec7748557001600d41ce846d0a9625ea01ac557057e3bbc2b38ec508320df418b807b1dd215645548ecf035a248412080d51c6228bc1548a5d01fe1cc482680cf009e121c01a8dc695533bbc3b08ea095030a745404a8f809e2bd232ec55f062d0cf65758735118d0c5e32e833d05ba087403d901b0ab23114069839b1ff63e2c4cb8be905ce0c5c817465d867a0b7410d807b203615642ab865d1d063fec5548f8b1e8a3bb456d8a8f0ede1db4561907f009e4124709829b05420e6c1f683b305be40b45fa846d0cad2a3e10f81a91f8608b4709804f12be258c5478fe095532aa42b38fc295530cf416e821b1dda19747fd8adb1d06014c5a14a8f843e0a6c1388a5d03ba06c40d18fc28cbb01ec431901a867b01ec80d8f451ff63bb456d833d1fc20a74825879120a220bc58c433d867a408c7a2807b2036155c49081ad1d0608dc554902d0b43265c030433d9dda01ec80d88631d060e6c1ef8f450ab2155c3dd8f8b0b423fec8168adb04ee1e44828882f1fc219740d683b3067a2a3a58cc8631d052b6e141827f205615a47e14aa980f6406c2ab800b0b423e2c7fd8ae505421c7c3c845a181a63bb47fd90230b42110437e465d80f6406c0d688631d060e6c1ef8fc30ab2265c7a28c4515b63e2c1d98eed1ff640bc13f865c867b08dc12082131552297451182d706792b6e622823700992aa615382a914460bb47c5902f095e1ba2547c21b045606c41538a5c8767219426a82f315be1aa4039885e8737155c005839b0aae002c1cf83cb07660f1a539c3cb0c2e2c8c3bf4a0983ca1bea4dbc9a50435198e25d829680f3198c4db8653068601e24c2c281130913b630a861b093e2c720c5c18b09ca1e9a19ac4ed13460cd23eac1f10fa926160f381a692fb26144be4a0786f629ca3c6c0530f19274625189d093fb0b1c554419587de06524e6c37d141119861bd8660937f0df44e647ab8b5628c219ac0210f5505ee19a817a936f17b44df49a18bee27f20ddc01103751b3619786cc83fb00440fe48198bea2a3a327c0d3140d151624e89b68a4b13c42a243498a4a0d2228ec01b10310c0e1bd8302882f17bc4d040cf8ca61474327403f882e00fc06749d3910a2c7a139c16d04e51c561d181e50e2a274a540c2a11fc9296e7bf829d1ee51e661318bce82f714440bd44b5891212d2249c46d052d0b1676e84411ff103ee24980fa82d721a480387991f6d03ee16280fb02d521b66ed829d1c1918a65aa862910da37b24ccc7e708cd26567a9829f1e7125f6786829f1e2d251e56d8e9e90d321a413f82811ded21a64348ec68ecf146419d81390305162e28e89468603101c54083010da90c5626583ca831b063428480e90ecd0b4e4ca8b19133100c64be858b0bde159435c861305a60c54114826905e21a8c10e8347006126a62778513052d048e0918a5b01da03ac4d4460f9e221d446eb458b8aca17bc2ae860f0bde159435c86130b82162c5afc41115fd290627284e314812d6e5698da503c6364a260c51509820fa414b40fba2ae03ea539c3e30b5629cc1c24b598ae211cc1cb481390261e82558cab10b2d0aa615482a704d11e3611e878c944b28945724b57899e0f1222ac28108aa1e82548c5ab15212d5631482830502370a38fc0530e3d265e2b885f508e6157425e882d16a212ec4cb4b5188e60fb41f48571052e26ac24f839d001629f25a7c5f508792cb62b3801296530d941188a22963f00842ba81d687030dec1c040bd8d7202f258dc37b15dd2c660f081e71da92be67518af91d552c4e7a38b0b96163d0a424c1e710912c2e2208ea095cf13845734af988ba3a92578c11905612b9e1fd83ce95b709fc1438f3a95a736347e181e51f512b461bd8fbe932b35d44ca8d6a95972b9c0db46299bea18a47054a0d89c21f2a320c2871326078c320883492fb17bc2b28a0c8dab17bc4be407586fa01d22cbc37b0aa908fe2ac823e867b194c327833d0da90c3618680210aea165c5508aca8ea301443a84acb979609a205ac0b504a9267e13f899e958b0fac1e34ac18a46029426d4abf89a210da55ec4f5052d027e206809e955b15cc5fc4aa9855e0d6c14943bf809e0efa54ac51916212a4e028837b0ea12a3e00480070ae211cc546c43d08720e7c5ff851509da268c14b4a838b56155212ac30d04a92a0628a8407052d26fe2b589be94ff18b45098b4516491e7602a879d15c929f62fa843b087212ec235829694eb148c3904a6d828a04fc1888bbe813f027c25647d3858e08743e9821a94bb15d43ea47158e2a00ba52ac29f0e55)) (q (ReplayFast.packedGroup 6 0xbee14f82fa860b3f0c2b58fc71f6a05f4427856f0ad60c147d58ec71e420a7c2ad83330ed23f4439f882301e220dc38b43058ade3ea40be884f0d35046e23182a100161e043ff90cb0e7e015407983df02ca046c50a80ae85ab11242358434851b29cc3bf83df03470b743ce417d82fa3f0c2b680351f82002c2ae843308620f2c58683c9073a0fb41d7819987b20a5a0bec17d1f863d8478f8fb51d8a15b400581991f8e18242a5419988c20a844158fc5153a3f24411883f106e1cfc38b80f082fb05f47e28fc30ada2a747e484af03320f7c1f78e5d0e0a3f1c7da82e7152208dc11e81ad1f5106662b6800b06d105f60be89791f6905f60be856d1f8505f642380351f6a0b547e490df1f8e20a478f411d853a0a847d8402f967a00ba07fc053041903e61b188331555038e598817f0a460e7a067c7e308c901ee0f180f880bb118415080f2806b017401a80e301fe01ec27980ce80f703fc146803501c601ec02987a901a61bfa03dc0cf033209fc08e80cf04fe067c03d80ff051a00d4071855700161ea406986ff0c22059c0d6824502fa1f84469419981fe168208ec55700162b0c57a876f0f2a087c39681dd060901ee07f807b062d03fe01a80e300f603fc08e83411fba033c7a08283105e0a743ad411d81fe066414685671f823ea478f80d30c76017207fc05d033217ec01a80e300f6155c0d180cf0506159c24687a31e3e0a540b380ff0239068e0cc828d01a6164a0ccc28d006a01ec2ac85570016066406987f1019e017480c82870cba141c7ef89cb10820e6c1f6855113a2068c3c790890e5a26140ee8da303b214741d8829b204e081408c41a390c22a6414d8c55204d066632e805d034617ec0cf803501c606643b082811ede0a540b3828d1fbe01ec7ee803507360fb41d9899702fe3f9c5fa8fe50d8e29ba0d1c0cf00ba0a1c2fd8579033200d403d85590aae272c06a882103463e1c329839b07da0f7c1d98f910b5601042f08f8f0d8a11cc326865713a22e220d1c19f052a00d407185570016014c0b380ff0dd62b0c844845081ff002c46980ff02fa0d140ed41998332197479a8ea1050e00d407183f91e5208f40f1848b20a2068a1fcc57900f63d041cd83df051a3d0c2fd8ea1033e3cd414a82870aae272c41081ad132e08dc7a480410cb63d2c48a8873097906661468f351d420a1c01a80e313f6014c03d85571e823d0c32e81991e52272c40785ab1e960ece25e8b01099e11a4149c3d90a650a3614987bb0cba0fe420c80350ab2002c1468f351e2219f40678b0b0bf60a0c1a5839b07da15442b389d1052a2d4c32d8f4908da0ecc412428d8cba00d42ac855700ba19dc067867d0882203420f879710c20a342d583b309b9107e2ab8559019e19f41fc844105060e6c1be80350fb620d4407841f0c0a16ac22c8659076620b481a467d819e0a4c1be85570b4209fc4e5880f0b56159401a8559076640ca33bc7bb0dfe1eec149865d06fa00d407183f90f4615e414081ad110a19dc2d58f910cfa0b741098bef0f42378483f804f15d519f601a80e30436276c10f8a8f1bc119de140855713c503e607c872c8ce71e4482441a38f221dac13b83bd0345194e11b81ac8527017414980ce8c7700d4071823d0cba20bc3b0877b0f460ddc1cd805302ce215a149c03501c60a4c279c6fd0b421f7411e81e30f5e122a149c37d006a038c2ac8283052621843c887950f1e414439b90890fae42a415285ab1fce159c1d98fa902aa3dba149c5590aae0a3414d844105060fe42ac8557001616ac14987db106a202c20f86070c0a12a422c86ab0cb218941cf8653206a0fb44d64293883217ec1a5844105060fe401a87710f2e09dc16e839b07d2262410e821b0cee097c2bc85eb049a0d6c1ae83470526283a26ec7970ee226242b38fc8851b0a6c220828306fa02e44078ae1051a12a43cb87f708b209dc303860505ba1aac34086590c4a13ca1fcc07b0aca407402e80cf0506155c00584dd1fba0fe43b8879710c209dc4c4829b05ba3efc0ec81b104350fe603d8559019e01742b2901d08820a0c1be80350fb620d4407880b0c0e16ac25486ab20420f2c58683f90d411376067805d09ba01ec32e8285091916862b387388b27159c7e04507850a033a26ec07b1e8100d6431807b006a12362b38fbe806b017403d80351e821974142869f1fb90c5e2b2901c81c701ec73f80e30ace3972071c86301c63a0402e8e450cba033c1428e690af209fc005839b07be0fa42ab8009035a2bfc4cb8237048a090474382a1091a272c41881dd03ce208410f81d91ac2010410d82af05963a245f7867c81c70174071841906fa218c01a805d0ab2155c13f80d51396203c2d583b31d11038e4318e690abe0c5c43185651d0a01743b08e4480bb01ec2ab800b1fee1cc4738863b033e038c76e8f351ff2034c7bc816700ba0e6c1f6899707be05fc7ff878d1faa1f8446982870f85017607187311ce218ec7fc80d31ef2014c26e8fd500ba197226ec0e31e6a1cc47388ff901a63de403d8ff7023b06b411b85a10099038e3e180e321c503e6106876e81c725ec2fd841906fa18ec0cf873100f63fdc2ab800b1e6a033c1a582c5052a0a1c071841f08b211841ce8fff023a128c07c85930ce613741ae8a9e823b11642ac85570c9a194c08e84dd094a) (ReplayFast.packedGroup 6 0xfd456c83d51f0e2b1473f83c707922c04204840b081a109481081331c1e12440a8815321ae055c4448879111a221c43b84e902de12243e58ae682af0dec68980b302ae22fc46188b3117a05bc25a415786f603ca0a9c92d1106017c45c415186f604b61738ff681cf0264302829301cd03ce0a48ee881cf026430283c881b7255c06d80d9122e0c2446640b18d8e0524466409989361254241837d013211a4236902701ce02c4079810d09aa40a451686c712ae23ac4588b23025a24dc46682fd09ca0364221875f02a503ce05880e706fa0264234846d204e125424c85370a7e135c0798181100e0d1410e40f386fa00c481288df11ce196c2fe902311d2157c34a852a8163039c1be809908d23d0c23690270936126424b85370a8e116463f83cb049e0f7c1c98e8102a2239c0588f890f1a3f7c32983df0a9a23443918be90d1223ac31180f282a3136c5bd821c81630df41e48e810162033443c40e786fa02642348f430936125c2a3816502a231fc1e5824f07263a040b38f89079202c407380cd110d039e2a3809908d20df40a88c7f1e86093c74081671f12125c24d81650a6e14fc1e58393079202c4131817507be345c68d846d204e125424c848306f611640738675082e40940ab84b904ae1fbc4aa87c10cb60e92131c24f019a224212bc4d9096d02c61be8e11016202cc6248045001229b20abc4010806055c3628a2082af0df41278e810006154c2ed881f10360ddc32580930c5e08f432982a11fa9039e1be8d171a36409c24d84950906154c22c9029145a1b1c4ab89691162136407384b3172a1fac41c87a7156a10042ed415186fa02642348f431a2e346c2369027092a125c241815107de0f0c740816702ea3e2426a9029145a1b1c4a68957128a0fec5068ae682a312a41be809908d23d0c68b8d1b08da409c24d84950932125c24185370a7e116459d8fdf02a21cbc8148a2d0d8e25444ab8945116216e41fb823d07cd05461be8b3b1fbe05947c484d702ce00c47409025003e2d7449f80af1592098c8118b330cb60ea44b5857f128102661be837b203202640ab83cb0952133c12b807d06f640841be901908d6407c7a08d131a1e126c24a84970906116451686c712a2255c4a288b107ee0f9c475815112520a847fb43e786f6143c07383e7172a1f3c41c87a7177a138c3d5425786f60df480c81570796133c81080991f0e11ac80f8f410a5239fc0b38a2d0835055e04c85370cee0dec1be9019092a2c04810846b203e3d0424d8497090628b4363894d12ae251445883fb15ce13843e487c10fbe0e9c07b844281330dec1be901908d6407c7a084950932125c22c8b030c9e1b9c06984d120422a142c28ff7203a0a8433e82b1160e055c80d865b013225c44b388410d0e1e5c572415786f616940ab81dd04ae3efa33ec37b124a247c32d85fd2036249c2d8859e8cef0dec1be90191e8211ac80f83c31fee0a841ee8495093219dc33e901d0d023f741588925123e17f442985bd124d1a061bd837d203211ac80f8495093214fc340855b12411a061bd8f8706fa4064707843b006a15740ae8ee90ade052480d865b119119f61bd8f8706fa40647a0846b203e0a8424a84990aca105c2f89021145a186417386c71252275c49b46778a8e0fca102c5750872081421e452d8ada2ffc296839c8cc715cc6408473040a10e232ec4d10b09152e5ad8ad30a96079c7f0464d9bf635540f28e128c833ca46be81e51e8918ee3c586928c230f2c302c4c50cc517561ec83d5052d16e61518a4b15ba18ba2d0c04f00a637022c9c8490d95152e0f08ad28a5b0ebc14b45078dc21b7436f8bfa89e7099c4de44dd9faa291c6cb449182c20c7c11985c4891b3d147a38f491d42190478f44318756127414b40c784d211e400b80c70b6d0cd60298b1a840b008419a41559c06157c70980350f6610c4140848d13be207424887910f2a1e5c10f81e703c620dc6aa8dfb00321374707815506fa38441b1823f040a385a0aac4310f660a0424689df0f2a207410f878f0fae422439b907f006a2b842d58e1906a62b7c6e38e1102aa378226ec37b101e1a7c6dd86430b56378456f8e18891b1ecc21882810abe384c2468dfb03c6069c3b5876d20a241fc3d089730385123614d84310f66157c709848d1c1e13cc26e869f1b7513ce1408557130a069c6aa81dd0a5913761bd876f0eda4224321907f100a37843d082dd043608742dc824509e5123614d87b308620a040108b1514ba12340ee81a70eda422483f87a105ba13746dd850706fa38441b18e170542375a283cac300a63784122821b0b722014279c9af0b56386226ec557107512362ab845288a300d4008870886c700d41b144318aca385220fc0d306a50fe622e86b0876708f441790d10a990e6e22f80f286c711cc11f4341806a00ca0e5c1cb072e007c2b6801b0512083a18bc33913890b2e0358ace82130b2c084409180fa04340298091219e2bb443c8b1110fd0c1620980ca83330f8c02a40e1961a06641e440638016002438d873700c61acc070411b82363ed20bec3f1052d046e08d8fc30ade3ea208dc17d1f7e0c5c1a0837b060a3c7c505811b1cb90c5e18b83419f8e15ac7e143179e3e1de414f864b0ef6432c861837b08c6015431785d5101d0c161828fc101a63d82182c3051ec1))) (q (q (ReplayFast.packedGroup 6 0x15c42fa882c85fb19d436782b101223f946d48ef11ffe0a7417e40918d8e02444b286251251055e29f8675086e10d400580d30ab617d40bf839d0d9e12940ab431f8a7e19d41f783ed0aea04640108583094a10dc21a80d30bea05fc3678157860e31fc0ab430b8cb625c20abc0cb01b6055c3638e16860f3acc2a78ef082af036c3638da90166055a06dc0db1161098e29f83c303060264022867507de0fb42038e451ce20f746dd82631cd215d401089d10b0610dc21a80d30bea05747188e510d9e3a1c0a482b684c70a74429821f045e180472e425b830602640eac01b07de0fb41e183dd0baa0ec41ce855b0b0a10d400484a10e95060e1f68099030604640ea83b10ba907561f680990306046412d8c4506fa0fbc7408653074200842ba840707be000c0ea8c4913a20f7470880cb016621fc0498895168a1c74449870f0afa00b212dc37d07da02640c183ef1d02194c01080450cea0f0c203834f0a5a31241ed84fb04b638420c1c3ed0306175212dc0cb0166098c43f8897090e19e444c4183808a19d41f783ed06fa0f7c04c853f1d023f7c11e83dd1c22060c62281cd1b460ec428e90270d8e096c367890c84b71b1c6228675090e2d1423a894511f215fc4b741cd800602cc0f28b2683070df47088e811fbe08f4001834f0a5a312400380b3164e07740f082071f81060606787be812325c44ae8627124901161f783ed0786101c1ef8099092a02440c180451d1240047a581cd1fce15d401084ab13a2268c8178437086a034c2fa85f11f2205fc0c041cd80060ecc14e8f910e8e425c0698a6a808b02a424e849f094212f429d85710bee02fc158852b07da0fbc574817f1572002c0048aff039a2fa414486a10d520b0418b80cd0a7a0984022854b084a26cc7a241cd91fe241448588fd121215ec312902c83070fbc1f683c3046e044c2fb84bd0a7615c40bbc21d04320bc436b85bd0d41044e7448237047a06b47f34091892a0fbc1be90291d020244089823d0749044e29f81130d061922089c3df00060fbc1be8e810aa6044c36285e1103e0ddc04a816510421e5c86183c305e6051401a87f11ff23bac4178fdf139e21ec81289a7204d044e1e1811305e61a9418f83dd02c505461be80210eb1044e1e185950d4a0c7c63f81608123044c04c83c3092a14fc0bb837d20520fbc0488a3f006a0dc442f409186fa0fbc7408f89039a02440b38f4281230f0c04888e2822702641e184950a7e05dc1f7837d1d020fb412d81130946129c1ce800b00363d0c5298c491dd605447c4411384b602641e184950a7e05dc1be902921ea060c813809102260ada048c0911165096e04c83c3092a14fc0bb837d20520fbc1f6816504b626ac87a8183204e024415bc8c5119a1884464425b873a002c529817e830725a44ac837d12ce43d4310902681230fbc1be8e811a36345c24a848307da101c1ef80990006154c26f81831fbe046432983af076202546228c4906ee207c2f085df07ba14142f28e11019612dc05980908307137c1be8d1b1a2e000c2a9823d0e8e025486783770eee207c0e185e10bbe0adc282832f04b612c43f987c5071a21bc183830b0d9a23ec2de896082ef0fbc1be8e8120520fb41ef855b0aea15c47ef9027047a0d0c3548177097212d42598333030512ce11e8003096623ac47086270e8d12d616e837d1d023f7c11e88c5096a233225cc2dd06fa3a047ef823d12b225a425ac627212e3fe2259c37d2052044e0898a211f1105de1be833906760cdc0bb434386fa0d2436b8be9068605de4688907116e24140bb88fc892b0fb42ea4493806a1572248c23d0f250ede20783b6891310942d3901a88f71b1c32f44758d8e0df47ef81dd1d0208f437d890d0eee09841268ab506b60d741a2804106e623ac1ef8087078e0b2c44c4271926e24a4138891683630dec1be901903ba3fdc14e8853038a087c3bc8b3720fe3efc36c81b105ce15747c3844381a61972204c40911bd0fd60b383f4885b20fc39f8a04884b10944b589410afe23da212c42511da15ec47a44258b0215f449e441b8d4e162c350440991ce17f4474440388ea124a200c23d1fbd0fd60a488b287cf0fcc5ab42fd81ee228a0a8c0f702ce2272073c63501a22bdc1af8ae28133026417e81510132039c1d4c3c709820f220a8c09901ce0ea40a84181a06a40cc7a58e890cb6059c4734151830215e4073809906fa0bf40a883c7079215441f487f509ae24fc7c48aff09e23a042df85c5046a1dd47a18b310b36055217ec3d907aa26a4299418181ce0df40c083e714ce0bf481343e781ce02641d4c46f0527175412bc3c707920fa4302418184ae039c04c837d0526175449f818108e640a47a18e811ff2038425483c707be15447c482e70dd20ecc1d2c6531fbd06060738099052617541be9027205a060415c429381ce0df423a846f204d095e073837d0c3e095c811855f0bf214aa12bc29301ce3d1412b82b8860b1b1c800429385260bf6073861f145a02641be9029204611ec363856d07da147c0a888eb10762c940958951060a3a0404388988527039c30f8a2d013211bc2ea893f0dce2cc412b82b9205e3a0c2a78f8a84af0264073846f0baa060621683c882df15b4036415781ee21d2073c37d06f6039c80c41518a26146c1e240e786f6343c68980e70a82) (ReplayFast.packedGroup 6 0x2c02058c017079102b600b83c6810f0a7c368404586c202a201ec37b0911005e0588045013200f43a28721002e037c10e830f04320bd41658337015a240c48288d111fa21fc07680871c8902b604c80450162005c06f803d0e421d1410e830f05ea0cdc10c82cb015a253c44588dd123a02140768e44815b011401e87450e4202c410e830f05ea2fac10c85b50bb2174c4b740178162011400b80cb0159005e0588045007a1d14390837b0826037c0578007003e005c00e8f87204236847fb8f4103263f74173829d0db21e4482881c5098e07740f0901b1f7e158c0dc40df81620114065c0df043902c605880cb008a00f43a2872106f640847c38ff705ce03ac1238fdd053a3d02075c23706f6425c1238fdc81bf2c8c1e540b1808a00f41bd80cb0e423e1c0588e7f01be0f2c54a80eb10f2059c7a040eb808a02c4065837b1cfe36840598b251c1d037e20984ac819702c40228099007a1d141e584c5090e032c2a3840f0822104c1eb839707322d642b6801f02ae0a2433884251b4a3a0c70980b301d5032e01e80450796131405887210196007c07380451649032e01e8099008a0f2c3028745098a121c05887211622032c1cb839916b2156c2b682890016055c57f87ed154610947c58da5205e3a0c7a2902d039a059c36389c08197011404c814b007a0f2c2628721162218142418745090e02c411b85450ac2128c252854315fe037c06582dd043608bc12f85bd0d06152c0b8824d0a0e21f447a88b511e223cc47788cf113e0c8420284e5010e063206fce711b2e03ac0598b251c05032e07580cb212e39a46c980b3164a37ea065c29b0ca22a047a480911e9502c60118045013202c406d83d50195036e00d83988197011404c803d0e8a0dec81087211f0e344c687823707ba0f6406585370906121c06d83cb1fee12a417380df152224bc80f833905ea17d453e85cb062600d429e89110c3621a206fc109125624e449d833905ea037c18885cb06261f9445e890f1286209c301835682130dec1fb83a70f7e18743f180df12ca254c49886c906720bd43d883110626290206fc37d06f6154c284846708ca1b1c51240db89060dec7078f8706fa127c774815d0292230446288bd056e14241fb8181074d032e0228611007902c611b8045007a103c05883dd07b20f2c0228099007a1d141bd90210e423e1c20784c50c0a15142518ff705ce032c01a84330aba037c7a0857322263f72065c37b1fee29f406f40b18762184201ec045164a051c207810906fa0dec80c80450132052c7ef80b11d02045412785570ab615c42b684ef204e311406581e9008a0df404c837b2032052c7ef8109028e103c0588e81049e04542ab855b09de15c4813856d188a032c1d8803d0baa145c265902901b63baa065c4a906f60df480c801f0742154c5ae80ab0a3208dc14b83b1094631240f28a470ee61ddc3db8bbd0b12196c81280310c2640a43558a3081630df4022809906f64064708814707b2032c6d1801b07620e7c2ea8571204e0f2c28b84cb099a40a47c48eeb02ba02c2065c37d008a02641bd901902963f7c03e8e11028e103c1d080230166032c1e581cb2046158428c84cd1e8621e40b38f88839728240f29118828f0df41bd9019008a02640a58fdf072e0e642b6801b003e31146248e8103ca08f41ea83dd1c22032c059887f02ae21f2084c14707aa04220a3c37b06fa40640228099003e04541cc81470ada320a084c045164a04220abc2610395051e27a837b06fa40640228099028d04261be84f506f6406402280990212051e00d8399093a113a084c37d1c22011404c837b2032052c7ef8e81047a312406580b3111e21fc1e5837d1e86042443c851909b5042607480ed10ea2204250810881d7222c44985cf1131018e3f38464808b018c1f88523008a0f0c04c837b1cfe31fc1bd837d203214d40758121887a10dc2f8853081d70dec7748e0f06fa40640698f4102ae3e1a031c04507860f7c04c837d06f6154c80c8ff707ba0f642ea806317462d3c2c2843d086e408480f85590be210fc2a2849f203a3ba414180df14da0484075814702860b7413b87910f1e205c3eb89932036167c2f18aa681d70a0c07282b70e6e0c243ca89151226189443040df86f63ba480f90211c1e3e1c0ae814905ce0adc5f388b880c70dec707837d20323fdc0698ee902ba3d047c38149118a018c0548435204217c4173901d1172037c40380e91165018e1bd837d20323ba40698f8702923d041e68003087e151425084491136407407b80eb10c236840318794830722b445885d11141055e0ae83f481b71b1c06d40458786060c04c80450cea0fb40ab84950a7e098c367825b1e8a3cd47a483af09561b1c5788f29053e24a2131c5710bea2d44416425b84b614fc131852d0956002c21b849f09420bf2131c6750d9e096c6d28ffb205a1b1c15089290562046425288b101ee3bb212dc675069e0ec428e8ffb1e8a40b408c86cf0d8e0a841588928839b03dc183415783060fb41e18407013215e412d8157052e0f0427a8437086a002c2ad839c82af096c1e18183008a0fb420383df0132098c0ab8d7d0616127408c8f29047a073463f8dd6861715e433a8437086a002c2ad85f50be20e743678f490cda3d1c363830a82af19d41f783ed063e055c24f84a105fa)) (q (ReplayFast.packedGroup 6 0x409c15482a704a23d0c17b85cb000600f416e867b04360c7418d82311296232c0668e1100be225a01ec37d1d0200f400b86e91f12288c1758b29063603340a98e10800712a41be80631a36345c01e80170006154c4a685e111f223ac48b881f1036059c0b9817505760ddc1ca8f8901261a2c261825907fe139c14b84830ca9025601e801700061b1c0208a91129a23e440f882110360b8c17083770f2e192c1ca8093012a4124317862b0f5609641ff82bb0a1a121427386548003018c1be8ff900c60df40438fdf0aea3a040589029002e0f1c1f68bf5018202641ce81ad079212a41ef803d1e86000454886e9204e3e2432884c31355000604c8245002e0f241e3806306fa0b74173821b1f120004261827113561b1c3289026810f018c1be803d1ff2021c16e8757212d021e031837d1ff206fc0588e81043a086c12f824d16de02b41be9029010e409a056c37d043a06fc10d825f049a2dbc0318e810162005c1e383ed17ea03041f483df079215c405684c3052e100c4bf865081830df40318ff900c60df40108fdf003631247a18017078e0f7c01e800302a220bc3b488530ee60ddc10f90890126297c0598fc1045a3842058c017078e018c1be801710ca3e2474083ed07d20f7c01e8003079212a40bf8f430dd2059c2a682dd11b61c8c4ed82150ea6384443c805f024902b61be8e811fbe3e247a183b31ff102462e381130b89018e00b80c1127e2c0400b83c9015a02c403180c1002e13141e3825701221124292821a8163018c00b80c10792095c10e84490a4902b600b80c10dce00f405880ad07da2bec1e48bf5132e06b425480df121902c600b83c701820fb403180170792024421485c505722d12048c01701821b9c588848704be0fa41ef806304ae04244cb82130862127c2508119049a2dbc058809111ae032c09440b19fce3a248008f9107663d2a048c0b101223e3a058c2e71faa39c42dd8f3480c7005c1e38017016212ec06086e7098a24fc580837d06f60fa4302848308d2098c36780eb05ba2bec58b80cf07620ebc4d584a50a862bfc06c88db11d6238446f88e710f21b6c285806281b3005c0c4832701da1b6c288811101d225244a9895b12ba22ac44784e107fa097407982bd01b20bdc62888c481d3144436d801706fa0dec07488a7115222bc43a80638c42018c0c741119e961b1c7a440ed802e0df41bd896512ae25344b888b11132143436f80e91332063a067c0171602030437380b107d218142348afb05ba086c12f84c5162e12ec13186cf127e0464126835b16de033c4b288eb125203b47a58f351c8a3d240438f28819f11a408c8483002e31440678111028e04b448d8131117d051e48f81311185044649188c5022225f47bc412d8a220624628812d123222f4098c62702223e3a096c4e10db60fec0a640cf8db6005c1be837b11b6238446c88df11aa22cc28583fb0c4e033c0c540f386fa138487340eb802e2c0405884c5018212ec1f4860508d2098c36786e7127e12a4075811901e604a601e8937121a0ce417a811586ce0932079c4690232037e07983050d8e3f9c7448f9101be3d2a079cfff1d0e3e3c7a480df1fc903ae367846907120e2c1d789ab094a03ac57f855d0be205fc07988eb11c2235c47380b70c42102481840f3802e04540798936822b005c06580f3816e16fa065c931126a229431080e91e91030608a8017079212ec37383c7007a0dec065852517be2b4407985c50b7e087c1198229046a084c2af8e0f02c2240445b901b00be0a4443f8fdd0d3e0302079c017079204540658525078e03cc2e382190227157c5a240f3802e032c373837b1f0e0f2425d803d046608d41098e0f02c203cc45b40cb802e1b9c1bd8f87019640841e484bb078e087410d89db17a208cc70781610225045604c80170792131425483c707be032c01e837b0be215942ae8bf5204204542058bf30c0a2bfc80f84490cd22a44048861905ba1f4a08ac37b002e0f1c77486e71f0e032c8108565007a284c2e18e0f02b6052445b821317a2044e0968152812f0b9c13b408587d605f201ec237002e000c1be837b0aa60f1c1e4821d043212a416e8097010a187c0898d0f1a26406406586e70bea40847c38115158a1814241846b025204c401e8965129a1a44475896f10b214341fe875508ca049c3f184e90f4d04c62d78bf30ab900f6089837b06fa406406590210d92174400b83c7079208dc10e80850dce04540948ac50c0a11ac24186b51fba01f42fa861f012e256c47284650fd204c40bd81b101d2060c25284a7007904a628a8806822b044c1bd801706fa40643738f87079208dc10e8097078e14543b38e7f07e6102c7a0816711d617444724113810a005c1e3823706fa06b449f8997028d021611b801706fa04540d6893f0252021436381131602051e2008e80810b005c49f808482533a1c11e8fe4810b08dc57e8017078e18b4060821d07921d9c04b830f06fa25344758899010a3a046dd86e700be30cc4664115846e086410f80170792087404b82dd09520f1c1ef800306fa0dec2a98d0f1a26406480f80cb0dce40847c386c7129a1a444288859109a205c3aa90890bb604a4093825307fa0cc4274822f0c5a0f3c5688e0f0f9a06940d4814f05760e32084c46904ad03ae01a823e81bf000c3a640cb802e) (q (ReplayFast.packedGroup 6 0x3cd20cacee10652279c018827b143502ae01b805104461e543b7832f015606544c48ffa832b02ac028832f1dd902ae0ca805104461e543b7898900a200141fc80aa832b014400283f90abe210c778410b8d6e0fe2063c1530f2a0a0418e87a08157182c7ff4045899e17cc1bf875d16022c341e582d505c20fca01bc3bd047601140df8037018e20ec00f893f07de093c2b684a90a96042c2078413073202ac11b84590e01042e41d856d0ae2156c12783ef127e007c0f48b5d01560d240ca810b145106562de8699043503e618a838c818f00dc0638dbb1ce239140288258818f014c1b88d7d04b2365a01bc23b062a011420c81bf021a03e449f85d5107615c41f7801b062a151c1d8819507322e1c018849b093218d415880c701aa0a5483a803705b503e611d8315071a011411d8547019a03e41b08dbb06ee3a0a1b0c05306863fec12c8f4481f30ec42b68a9d069e116424d804b03ba0d8471880f91d090d860298360871b17541d4423b87660ef411d815500a20e5211dc3bd04760144707423b808a0e3486f823a877b31fc1ee8b2513b618b411a869901210ece1c683b3153a286486d43b3871a17fc0228e0f00a208ea1d3c29d04a10e361c68e0f00a20e542b58ff706f6407a1cac32f203508ee1118ff7133a407a03dc05306f5011611d804500f615b42b8838d072a0e9c0f19027138e3baa063c0c708f21fea18ac3ed06290e9e7109041074b01441bd4395a01a0ddc703407b808a01ec801438b80a6036203dc04504760e5470d8051071640dc03d8ef4872b08ec1c6c557142d0e2e028856b20760dee0a9899c808b08ec022837b16010e265d1846f08d217521bdc55b0ae20cb426781bf0562093c2b6810d07960e441f6843502fe10fc1d58457094207540b8848d0a9626ca196c55b099e0c041e58b0d07220fb4196430188d21c62022c045099e06fc58083cb161a0cac2bb82d58ab60b5418085350d760cb432286a086570f2c2b58016808b011480d8ff7203a1d847a042e188e205ae2988434808b0b042b584cf0ab606fc1bd83c905620a541e58b0d02d60fc4022853f071210d4195849905c201446ec8e1d1b92381415185ac85c315ac2ad841b0b620b842d3438987960fc4086843f0b92128433f82dd05e2201c36b85010d423cdc7a686ab08a90116058847f00890dee26783cb161a0fcc29b85310a3601121abc84507cd0aee15d81c4847708ec19e835706f640621bec29f03350dee41d90df153a285c1948e8100a6054c3bd8a0b204d0d5e2af823a81ff03fc0f08a368653381c80782c503963b8211dc33d06ae40dc0f1823b0aba437c2f7903b200628f452a423b867a0d5c81b803520060d0c74583771c36073c6d683290476298451e435790760d5c86f837b1d1e3a4473a81e3138e38d21bdd0df0aba17bc11e837b09161dec029815286f74104806903f053e282c84a89de86af20ec1ab8e8f1cea0ddc6de83411ac60ca411d827f1c690dde028832e86af014c11e835706820ddc24581b10ef50dde0298daf06e307841b0c2bb0df50d5e11e805306ae122c3bd81b51c0e01ec6e54357847a014c806819d1e9d0d0e029832e867b14ec01a8352866f3d8c2ba8f5c86630b740dc432f82a61bda18fc9891d7105ee0c5831f02f50c9e759828513f50b960c4827f05ca062a18fd07f0ef90c761de81cc863709140f94311854205ca185c46304610c261258fa0860f0a0417fc1b108a50bf60a9879485ef09fc136c18b031a41fc3b8844c830f2d94123818704da1a5c006424b831a1dc40c5907f090107ee0fd824a85c70a84131407988e617d403c800b14550b860ee82b6857b054c3a442bb82a61dea03cc47300f23202017c17d0de60622000c001005d03fe00080fe80f7000403d42b780020f4a153c00113b901fe000807e854b000419e429180021d42144c0010c1d010e000804284eb0004541419180020642138c0010b3909ae00083be84c700044af425d80022cfa0dac0010369096e000885c84b300043ff419d80020672129c00112c5094600082fe847f00045a4419b8002066a118c001139108a600086f8844b00043944215800224ca106c001161107360008af4839700043cd41c98002089201cc001007106e600082748363000410641af80021bba0c9c0010dd5063e0008aea831b0004407418b80022b820c4c0011009060e0008808830300042aa417d80021cf2002c001000901960008064809b0004026417b800206ba0bac0010f0905ce00087b482c300048514157800210720a9c00115850546000826a829f078c07b414d83c203da0a3c43f006104c6010800c825b11840924129954a1f42092c42d1729044e0008b1f14ba08dc14d803913920f7c30641118e0e1cb2074c45f01d1042611d876d046e41fc59040f780022922079c5f50ac61c0a076c5f1153503ae00082a481d303dc38a40df8002287206cc00114ed033e00085ab0072163440740cb8ad2004a060c5f50cc502c62038abc815b268421b84d1134902661d18e0e812b1f640e2409383c23602043c0011465018e29086ce80bf09fc74e403d8bea10ec2e48b4e802f1b54290841680072bbc000c37d06f6018c80c8017127e02c41be8063002e345c68d8e8120520f1c1e483df07d20fb42548bf5010e3f7c0d6824100020a6c0e48ff9012a) (ReplayFast.packedGroup 6 0x3fc1ac82531ac904c62d58e4101fe07ec73641119cde003400d8e491ace0a740f084ff1c75024e2d5823d04e2021c14f809281ff15c423985f51902265c21c84c5078e0e5c587835080e704442d580bf001a006c0398f29041a35f2039c0ff001a134464080bf0562193c22186e707961574586839307da17c41e1843714a6128414a807304322b04280828104fe3bba07fc111017e003400d81311e523c4407f8d7c826316ac0988f6f02ae3612098c05305ce08a40c8825b033a3f92088c0bf01623f9c7a5882f0ef241fc1a690330be204447c880cf8886193c2ae40bf816205bc7da80210aea04c401a82f71cfa134c05f83df0bea17c473d8477019d0bde01a80210aea400417b84d3017e0f7c2fa85f11e7a251c06742f781a600842ba81ad06d2265c11b83df009a00e47c1419382ba3de20b7c19305ee38fc17b8193004215d40588e2702de392217bc2f703263c7a17bc193004215d40588131067e16ac20c82f70c660b9c01a82f702a2123c754433f81a600d401085751e32014c05f85f107a5064e0c98e5d0aea04c401a8c070162064c0988e890b56034c0108575067e0f1617b8e38867f16ac15082f702e60b9c714417580a6059c173825b032205d42548ecd029231fc6fb432d8b560c42169c27f00a60b9c15e41938162064c2ba8131006a034c60380210aea06b41b4823707be013401c8f8e832704c406981931ed6134c160c1ad07be0cfa0c9c0350aea301c0698035004215d420c819313c23e9413f82e304da02fc219804f18fe27fa0c9c0210aea014c0c9818f211241fc2ae85f1079e1132153c2a304e1083611e82a683ab0a74138416f8b560bda0aec5ab024708340c640b18bee0b0401b84cf02de0e241a9803501a60f2c6068b010a7627b438883ed04760cb415880a9052a10fc1d580b102ba12840ea81231d3a374c78d8f0d03963cba091c1711366140409182d30de218a40a4863a8713133c2fb8021017e0d8c01a84bd134211bc20d84f707120fa41e243fd85063eba1fdcec105023b5a1f3c01104e5036606c8fba81130a8c118814d011211646af834f1ced0cfe11b804c858f14c405442af93b2068401085750ace08bc2ae84150b82170c27d80b717821b0a0ebc02107ce15b40f881d7067e0abc163822f160901e62b5807885c317d417043f78a6e27421fac5130a050fae2b28a5683df11440f743018be20c021f3c56f0fa90f6e0cf803687af0a84075827f1db50eb6347818e842b085476041418542050215ac0c71fc507ee15080eb04fe38b20acc56d03f5030606980c1095600842b685590be20ad41d681fb01a600340ac846f099204820acc29702b2005215ac66f056a07e452e43d3860e3d621e7c27f10790f0e14b80d3097e10dc27c8a528767054c13a415981a614d40ac84bf14a50ea60a986ec8213078413f81090e590e4614f886c86f715ac6154327818e369a18fc28110250bee0b28a6885ab07846ce4253a1861e5c17d419d895232020a0c27f04c5046e0b38742808b051c7424037808a0b0401b411180a6096201bc045006e0d4c0698f61008a133c08883cb06a600d429d83c9161a093c0df8037023615e42bb82d51bde3ed47e28f1f1d8a014414182528223067402280370222050406987fd1ebe37741df8e4a8477146c1c883f282830d4c022c03702223f0201bc2f3047601141a98141006e044418f83271f150c7e1a985f7099e093c1e583f107be00d40df884312fa19fc2d682dd1d6a3a643ce89d4847700dc0888f8882830bcc0a04045877a0bcc01b8e51006e04440a0823b1bc20c7c0278353008a0dec7c7431f822200dc0a0823b1bc217dc0278353006a0ecc1bd832f13da14ac7cf423b9bca394c02780c706f60cbc7cd8f9d0e0a3e620a0c0371ef1036614e80d882230ef4179823b1ec20bcc11d81411ef23acc7c5827f0221050611d81411ef21d941e14141828208ec18f814104760ea47c383951f16078c7bc89c71f1d0ea611d8eb2863f0ca47c3414185e608ec6f082f30752050411d831f009e394218fc76502a60cbc3b78795063e0f0e3058f8e87530ea4179c4d510ca0bcc3b18adf0b7a26bc1a386a487670dec063832f1f2e3e543828f9282830ecc1e1872f10ca13541e783ed05e61d8c56f84db04662efc0a043cf9c1e39fc1df8f4087870ecc11d8e511bc23c441dfc29d03350ece1d484d50e5e3fdc1f683b3006a3cd44f68e711c063ffc151819a87670bcc3b184db02890ea67bc823b877a08ea1d2c29f04a10d865c3826908f22bf211dc3610476198401b8f1e86c30d8411d80371f7e0e5401b8fc7006e0e946f743958ae220ea1c3c3b106a10dde2f9857109250d861de819d847600dc1b080371cba08f40ce8f1e86c301440298db68693165c195cbe3219611741c343298ada20ea18ec43f006225d2105c20b07f108ee01b8fb4832b40943829026822f3d443828f52806f0ef401b40ab822e202a01bc0370156371c3928dd68223078c08840ab9c0600de01b805101560dfc0df832f032a3fec0639023099e17dc1a98b0107962c343ae857705aa40aa0cac03700a202ac0ca837b00a2031c0c787350abe210c11d84cf00da0cac818423ba0863bfc018827f14350656028819506a608ec01a88431ffd0656028818f0e6a065211dc0050f7a133c1e583df00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18402d8089000e01e47c78f491fca3ffc327829d0026066c70b407980f2018403f8f2902463cd203fc07900c2016c00382a71ede01ee22180d30e422b644fb816d045e154451783ed0b06086c23480ac80f3018402d808900e6001c7c88fe7206a3d2c32782a30026066c70c405b8112016a031c21904360ce408a89a480b70184158807300f2018c7ff8f3500b63f52031c2e700c63f944c78f4880c70b9c2d586c700c61244794406385ce04340b38a81144a12a41e583ed00c605fc53c40799fce40d402d8f4a80e7001c037c53d06a501860038575071201840eb82ae80c320642fa84730ae2001c01082d100c204641b1882517fe06ec1fb83c0807f0b9c01f4067809e0eca02dc2a3071500fe17e908e800f019c0038009103200fc02d8e5b1c860d4c73e8e7b00fe0444733405b80b600fc79a405b80ce002401f881900b601bc1538ffe80df0d4c800405b8012001c0378fd50886016a037c00906a6206403780730aea001c046805f1f0501be7ed8f8500bf15d400382c106d1016e26886e709a62c341f680e2807f019c01f805b1c7e00241a98e6502de39642ba88191cc600241a98e650b56001c18882dd05ce392c0d6836909a22b040a2405b807e391401f8067103200241a9805b053a09442d58e97144e38ea02dc03f00ce2064004835300b639b474b85ab0aea206400383c480b70a8402d85ab046203ac0b9845905020b9c02f85750886393202fc009000e0e741cf8a8d17fe0fb42f88431157e395202dc00906a6001c7378575035a0da41f483ed026215642f88e95103a087c149821b0a7e12ac05b8a10807f019c02f803f00b62064792800906a60a7c1388f2680b7016c40c8f2480b701bc2d5817d102e3c6c0038575035a016c1b4406f80120d4c793403f80120d4c01f829d03360a740ea884b1bf100fe0048819000e0d4c03d803f1f6215d40d68369046e2b041ef83e907da0134098806f1ed100fe2d582a100f208c4188800308b20b74027803f1eba37ac10d82790dcd00fe36383530aea044c08c814b17fe00fc1ef83ed00c600e4218808b010210dc4c384d10a5101ee1a98fb30aea06b41b4823715820f7c1f483ed009a04c47b5806f8ab217c406084d10dce2e74442817480bf019c02f803700de206403d8271053e16ac0c08009000e024c38581b51bb501ee40c8f5b0012001c03d8f1909a2110c39080bf0aa101be02f8067006e20bc3bc907f069a0a743bd873f01de192c11e819b071620640ea806f1f4a389482384d102bd01be0df87932092214c16e827d043e087459b825f03be093419082e90f3e16a436d86df0c55017e033806f01fe206479881930b560624844805f046e00e41ef872107963c3425482e70371017e10c821f00be06a20c9c00906a63cca07fc067001201bc40c80070aea03fc2d5811106d20fa41f681310be2266c2ba800704d904462ba808d835a02341b440ff80ce15d4004835300de001c0d6836915820fa41f681310ab217c40c9800906a6001c2ba836907d20fb409885f11e32014c1e9408d846e0f7c01c406f80ce2064004800700de0ac41a9808d1fea16ac001804f00a637fc7ba82df09a2110c05fc469134610da046c2a1017e1b1c2d5817300060b7410d821d046e097c01c824d011a0d141a38a78817f00241a980bf0886044205fc00906a62064003836907be0fa41f68063017e3ddc26886e701c7294c27e8583052e11a421b40bf8542001c0868167009a038c1eb85d714f101be0338009000e15d4058806f0b5602fc0d6836915820fa41f681310ab217c407f819389a21b9c5ce80c1028a2d2c57f90a681ff0024003857506d20fa41f681310be206b411b83df009a2064184406f8aea2064004800701fe06b41b4823707be0fa41f6804d02623e942f884d10dce411c52980c700de013c712415f86020b7a07fc5750012001c07f81ad06d2090456083e907da04c42ac85f102be030426886e7173a10540bac1451696429a0afcfa3018e013c50c8de8826308142348257108a0a5a07fc2a10aea001c02981af0ca61c7a05fc5ab0622044c0c682dd03ba057a058c00906a5019e03380bf016204c473e8e5b1cce390c03fc07f1cf602262b885f5092603fa03fc5ab00fe0222098c067017e02c40988fbd1f4e3c7411e817501a63b0c7af804d07be29341e584a904d505d607f82a71f7504c603380bf016240047ea8f35054e3ffc09880d3032504c60988c8109a23de2098c05306e2365c00d800c80e705747b64067817e02c403980671cb239940b78e3e80cf3f2403381d51e3d048e14f827080cf048c01a80d31eba3c6c033817482473c6c2d580ff1f620a8403c8f5d0886193c2ae85f1042a3eba03cc05305ce0642039c0bf016201cc01a80d300f2048c2d58131031a1e5c0b78e271c7a067613f809682df16ac1d341318b56390472682e70622019c73641239cde38ec72482851d260dec5138e9680f301cc06980bf016201e42d58123047a07541388087044a25f40f1837b1e29048e2d5841902460b943e3407981a6044403c8ead1e32289c1a18f5b06f63d5203cc0d3006a1064417829d0ef20e2c0cd907f13c237a41a68a2714fe3e8c03c8fa482233ddc7998edb00a609fc17180c71fea299c7f94073817e02c403981110b56003400d8131031205f40c6908920a2) (ReplayFast.packedGroup 6 0x91c10e821900d21ad418781df05de087c00a826917560a6c4189003202640441858f3880e31ad4038811d0b56454c123821d00d20c3c0ef82dd05de00541348bab053605cc0718ee4823b3be47738ead08be04740a58b611e1212a40ea8186823b0f7c539407181fa01c48a982470432087c187877f0b56006c17781df04d2091c034801517560a6c418900080e301c407ec247003a454c10e8921061e15bc17a835d06be07ac19d86f480e301c400d824722a6087403486b5061e077c177801504d22eac14d82e51ffe038e118845d08c23cda038c6b5003601c4172901680e3006c123821d14e60b741ef807120421e74800407185ca3cfa034c24704320874034807116ca04e41e440dd87462ac2068c42116c22c4a053c01d014e1eb40688ab3150d007e167821105660a6413780bc8037006c00382048037007c06e8205006e3ea426983df035a08dc00d85750fc200dc07180fd1cb60bcc7af804d1e3903f676283bd063a0e3c0808def02b60d2c7e287891ec1016e02d834f174e03f453140e385863ea206ec0e3040a007c08e80dc82430bcc7ae403b88da0ddc154803a823b06b4269823707be0ef40b74111804215d44e9826f0829038e102801f0586037601b8fa8814b029453640978886248200fc11b003e001c7db8fd1012e3eac06e8f6305ce16ac11f8f2081bb046c2d58007007a0e947e740978236007c0038fd1012e397c06c815d1ec503660038120812f046c00f8247037e001c7db821d0c5a248435a82dd1be2110c19b8fcf00a20644790401f9f6a081400f80d901ba3f242d580e30222025c73041119d8a39744f982e71f523f1411e8115212e37bc14f83411f8e15c422340e381b23f2406e8205003e006c2ba81ad06d208dc1ef80e31cc2013479140e385ce12bc72e86e91e3d037606c820507de0f2c1ca82c309523f247d48fc705ce423c3238854803f3ed400f8fc0812f08947d6401f803e3f2406c82e71cba273474d805305ce12bc0e48223031e1f6c3ca8753012e2e0a06cc0d91ec1007e10280d9003e0fbc12783f51511036e5be90d510a9025e09380dd012d036606c82051f92036c2d580e313ee075c0c08def036a3972071c1f502020d0453f40db87de24fc161824f072a12a4266838701b63ed422c81fb0846038c7d64101945e06b42698a97048a2f442a882690762040206cc2051f6a06ec09b80d905be14fc0eb40d9837604dc08e80d91cc237cc7d683bf1e4503660dd813701b20f7c0c985ab02223c7c7d483bf1bdd03660dd8137079612a47e485ab01b2299c4ba813c826f0fbc592824f127e005483a8137082607a20ddc2c3035a134c11b809f07be05bc0cdc2df0a7e0f920b7ce5d0376363208ecd891aba354402782591af5044672c83a71c7d03660888fb11cc63c940b780d88223082c1068111023a3b040cd8dc2841b3c6c1be8dd0841738ac0888e3e840b046c7df41fb97c609d20fac12b00b60fdc2a841e586fe04820b3c37f07a104fe517872109a21b9c56c8bbf027e29d41f9415988c6208a08dc05d02b23ed420f8f61099e0d4c01b83cb006a3c7c7d483df02ce3f1c146811b1cb9077e3bf82ef048e08641b682670b322a1a0acc05d02b200f40ef8fc91cba3d842d5833483bf01740ac803d0d6a3ed47e48fa91ec216ac173823f1e3d00f606984d10079056602e8fb51f923f1c0ac8f1f07be057c39082e71ec1048606984d10e422c341f9851b0241052e0d1814a83af31fc11a83dd0c5a1e6409941c7800a0fe2097c04f0415017602e8fb48103118c040411f854204ba02ec05d1e3e071c7e08e5d07c6117c1c287bd218620bc7d485730f7241fc344909d09520dfc1e58b0d07e6146c2908a071f9217cc17986571ec20a6c08f41c79e3e01747e0845f0d621ad4861879706463ea20c3c573003a061c0e381650dc9075612381f505d6085c0a141bb828a37ba0cac35b06ce093418741939b2239946fc8fb3047a0516027814482ff2fd4328414b96c20bec3a1405d9e3e052c01b82f302fe117c35887411f8e3ea47b0805d051a1fe20bfcfd31f5a3d941468e6107c6046a0a5cf1f1f82052c7e38fc910460cac41f4175895e0b9c3a7416f809e37da0b3c03710f63ea20afc46308f5056678f8fb51f9227e47e3406d8ade01b20a6c5c90879052e7e0845d1f8d02262318088828b02cc40081ae822b0b9c08a413187c6013c3c3412d87c62bca091c12313b50496028818e81232c9431683dd046a0242091cb2507ba18b463f8235023314940484115895e0a4203ac18117c6117c1b58074822702142ea83c682230a84096410d800e065207fc0210aea03be13f82fe81cf06c43ca877d0399038e7e9829f046103061258e84817f0d3c531863f00b502de52c9100815b27944ca8f2c81270b94767408b855207cc52e40438292010a044c2a302490206151823080f70794043406181ee05344c5400f8e16003c06280d300f6041a003c061000d01fe2d58fe680c30fbc390806080f70d742db407987f609fc1fe4073a0a2291a030c007003e0fbc12783c7098a18d4209860508d20e641d88b2501cd016e2af8158800f022403c805b000e393c71e80611c9a01cc0b78e5680f3016c738805b00c201e417385ab00f6391c0b08e4080f70b9c196816f1cd901e602d80731d11001e03d800680b7)) (q (ReplayFast.packedGroup 6 0x1b401d803301663adc059837f04fe023402783d11bc902ce2fb875d06a5025e6c38f99064a3c4a046ca710f2a02ca036c03300a6063c344806d0ae615bc04b808d023e02fa053c1991d4901b606680330076190c3ca876f089a0a0406082dd043a086c120821f034a07740ec806d04660aa2036c76f00da17bc35c8ac680db3bf403680a68183190c3ca876f00a61b64060829b03b60764550824503ba069410f8b8504d20b5c17c84591655033613f80330c86114a060c6430f2a1dbc02986d90536076c0ec8aa1048a07740d2821f170a09a40fc808d032202fe753808b1ad102ce0e6896d056d025e32186ec811b3c146bc808b87c60e0201dc033083203541bf83d1159900e620c837f0d6e190c3ca827704fe00e457c86b08073014c22f8b2a8067006c01980391fed00ce0198039007638cc0338e8c80830a04020406b8be20534542403b80720f4401c803b1c1d019e13f80408077019c01d40418b5605ea01dc03900663be470f804f075100e601c8e710076010405f8039004215d40d68369046e0f7c04f819b009b3de40268f34808300ec05f80391b2e15d4010836907be06b411b81451c0500ee01d8039012e04440108575008206b41b4808d048a09041f483ed1ffe147404582970466175436085c4808300842ba8e031b2e013c0d68369016616ac11b83df1372060a01dc033200200e601980391d1215d401085ab011a3a1c15f803a807300cc03580bf0072001c05f80210aea40a40d683690ca6027c1ef80c11c22066c7c4805303920c1c41080410219030606080bf800e02fc532403980d600cc06080cd0aea00841b483df035a08dc01c857500420da40d6809f0fc203fc7508dc7137e066c75940ff8aea00841b481ad013e001c13f86ed01fe066c0d880531b0a3e3c3048705155e0d2c0828f1081ff00840038d551c2e18243828dd71c2a0d2c2208104819b15d4010836907be06b404f82371c32066c7c8804d1e9503062ba802106d20f7c0d68237009e05146d5808d1b521c14193406b806601ac01980cd01fe16ac04b80c1020205441738de081ff025c70c40cd8066013c07f80671de501ae03581ad046e15d4010836907be051404b80210aea386406085ab04950306010857502aa386470a8a43011a385a035c06b009e03042ba8021011a16ac12580971aae0afc6ac40c19ab6025e53f8565024501ae001805f8b5636aa02dc57314c100ee0108575018100ce0198ff7007600cc73881ad046e15d401a910100160da41ef83e9019a365c0a283bd1c0500ee0198ff7006639c4010800d05e600ec02d857500420da41ef81ad046e017c6c18145077a377a02fc05f1e6900ee00d838f0aea00841b483e905e600ec066806a807706b41208315170e00ec1c6406b9ff63de42ba802106d20f7c0d68237077a014c0358d97028a06c400181971c1901ae70581451b3d00ce00d8033012e39fc0938ba705e601aa093c03510f6002c54b8b8705e601ac2f781790d7202dc178821304d229ec0e982cf09e61852035d01d00d63e1a07ec04f00a6378a066c123019a049a04bc03510f606b412283150dae001c06a8185117500ce00d8097004215d41b481ad01fa00cc5e88127835a090412283150aea2e1c1348bdd07620e3208ec04f06a903f6010800d077a005205ac04f018d025e1798ee91cfe3e1c02983a880d7014c063406984fe0a9202ec6b5003b007c00e85f7099e2c041e583f1048e05da00ec01b003e001c00e805d01a601a4123821d043229cc187821f07be0bd40f581dd034a1dac3b890551ffe01ac038c5ab031901ae80580551e7d01a600f805d01a6006c00e8247043a086418782dd043e0bd40f581dd034a1db483f806900d609dc13f85ab1e1101a609a8ae504ee09fc756405d803e025c07e401f858601c402e8069003e3fe412386b50432087c3bf82dd063e410c81c828d1ea101c605a824700d2086410f877f05ba1ad400f807120123f3c18f903c80e3091c00f8219043e1dfc16e86b502363ffc18f9030803f01c400f40b580d2091c3b180d500d2047405a8ff7048e086410f877f05ba3efc18f901c816b049c12380690ec60352038c2471242156c3bf82f1061e1ad434f8a450d7202d200fc2470efe0bc41b080711242156c187869f148a1ae453d8615003e2a1a093c06908ba047409382470efe0bc41b080710d6a29147fd8ffd0cb60d2c162847d17c1049e034811d0efe091c08d8219043e0b7418f828d1e8d0476522869f0efe091c8a9862d1242156c178830f0d6a1ae400a80b5803a07cc0e980b509d9038e317883702f9029e0d28593035101a6161806880d7091c00e877f04320b740354069823a40a47fc806905ce16ac02e8247003a0864035c21f01c501a608e8ff92052406402e80691f1201ac053411d8586007400d8247043a086416e821f023a04e40938ff6827304d42d5813780ea3cd209ac2470432087c10e82dd003a049e2d580e2814f2a5c490855b048e086410f821d05ba0c3c35a8035026a04ec17780a7079209a418f85bd175629ec818815f1e8d01ae1238219043a04d409d8b6500d60f2208ed00120421ad481a828d1e95017602e8fca81c706244c08172814f091c30b8b65081a029a038c2d7059a2a1a034c2c301fa01c40348ef51dc23a9414686b51dfd01a603891530036) (ReplayFast.packedGroup 6 0x8bc13982190436004411b82dd01323fdc1418277203636840398790813308bc10d82dd043208dc1398011037e0264141802704ee1e448288641038502666cb8ffb00f703a479a40339c2a00f420c81bf088209cc1a580110776380c326803305062b5c0d98b46807b00f403d8099201e08bc0138f508133158c079822f0a7a086410d8353046e0ce402f82dd05ea172c0db81dd03861dec3bc907f013209747c0908f1f410266705908f1c4501ee01e81bf204a08bc10d82190a7a159c1a9805f00f626dc5ed8a1e80bf022406c403d807a08bc02f80991ff1017e11780290a7a03cc1a9805e8113134437380a50e41017e10d82dd043208dc02f8283004e07dc7a4405f9fee40047ff8d9701123cd201ec05f204608bc7098ffb0432086c141823705ba02540fb8051205a00f47c5405f80be3fe41178099804e3d0a03dc3cb0ace08bc10c821b00c614941218bcc80bf01ec141822f0a7a09cc10c821b06a6004411b82dd04ee1e4483f90510316291c02f407b845e14f4139821906a6004411b90011b2e16ac03d4097845e025413d81b703ba0dbc10c4095845e1cec15e408d9ae2369c6d08c5d1b51022e220812909d501c60388124806700cc6aa40439c1e3e1c7a08da100863ba2041c71b20c9001600287db05ce2e0c257843f075901c639a909880db0a7404a405b969a17ac599854106322f7a026c479009a086201cc05b007236ea034c22703fe2b2a033c11d0119017602883028097169416c804a809b087411382ef04d1011611080188083007c7d64001833e000201dc05d0031007600e8018803f007c00c403980a23942019c0991c250066019811b000300e4738800100720102000c03300e200cc00080391ce2006401c8e711c620bcc0338e8880333a0472880191d120b9c2d5817502a23a1c1dc8e8480333a041bf83d1170e2a5c6dd80191d0e38c413f86ed0e6e2f8c84c8c5d008900e6019800100d200e429380d306fe04fa01cc033009a01a4000837f07a200ec80085ab007101a6000804d00d200cc7fc837f07a228bc54b8e030032013c0e38ffe80d30134019800106fe0f440348f7d1bbe04c4787406980d22e1c02983b3200101a654b8069003315cc154801903b20c6c0ed404d80660dfc1e8804d01b201c402d806c80e30dfc2fb84cf01660f2c5868573002e0fcc11d816a80db039c13f83b31de50136019837f07a2013202dc053015501360268053009e37846e382f300ce3862026c0e7000a031c13f87bd1dde3bac096856514863bc201dc01906fe133c059835316020f2c586856f00120f7c1f98537076e030c1658219046e013201cc1810006190c01d4001800239c401c805b000200cc20f803d20023ffc50384631e69016e000803900b600cc09b8ff880b716ac17990008003016c000804180820b9471840418b563a22000c041000200e4016c5f1019d000602d804100660004001806d00e200b43829027205205f441b81591e8500b60c090cb0e2600b4811407180e21c140c082e506563bc2038c5fb03020b948658713065600b481686d3148501b61728d70800300cc0208001009e0dfc2d583d11c310006000870500da16ac814406d800a0fe42d590348003039c13f806d000a17ec1fc807100021bf452185ab208901c603885ab1b6501c61f185ab012d00b60f383a3005a020c2174001835e415453888150ede0002020c0390066079401c804105e63a1434e80711d11010602d808b0246010405a8e18811700cc09190251c2a04c47a3405b85e600e201dc04f1bbd00e601c8f79007600e4738403b806600e41bf803b011603b402d80391b2d022e0198039077201a67ff810b1ff1016e4c686ae807700cc01c8d971ffa0dfc14a8edd050e0f4454b8e0302b603244bb400190e20e8c0f38ad507461624000844501f500e601c803b1ca200cc1bf805b0116002c1a980030b5601a4073405b86fe016c045c05107a236ea02dc0030b56039c02d806984fe38ea01cc03307c600ec005837f0072022c1a983d1014e17c45c780690ae6013c6f38dcf13f237a2053c0a70157013c6f040a7818e3e32034cb2b08b210e47598d851e2210fc034408b86fe022c02783d11bc1022e1f18153017e3e2201cc3e30016014c0c780c70ea600e41a980a700d603b45c784a903a2087416e8a010115029e02980c71dde0b4c819408b9afa0e047a2403980a6063c39a86430f2a07243ed87bd07c603042b28a4301162e9c05582e705a600e40538ef0818340943c380d11626267c75440bf8f0e1bb474c405b800a031c742805b1d020fe474340aba06640a452183f92069025e1c08daa8117022c81683f92045022e1c0808b07f236a2045c3811b4500ee019837f011600ec04b8e2907a2168204bc37f00a6025a01dc3b30075022e033803b80763bcc01d803306fe022c0558e5700a20f446df40ab80a63e42045c63d006500ee01d808b1c61025e02883d11b69022e01d8033011602ac1bf83a9012e156c05f40ab84fe0bfc059809782ce023672980511b79022e01d8e51007600cc04585730dda0cac743408b81de023401d803301163a12046c27f08821bb439b8be30155022e5d38d611c8a0c94741406d9ae6022c77d403b807600cc036808d1d6615bc2ad837f012e02fe26783cb161a0fcc11d852101521a8435c8530811b))) (q (q (ReplayFast.packedGroup 6 0x1fa03bc0171fa901b60008017811600a41ed89ef002200a40f0801705ba01b403b40178052087410d8237043e005a045c027003601dc084801080ef0f6c03b4083802600ea03bc5ab2001005e55d80118022005c026c05b0075005e0338017009a01dc00885ab1b29005e1f38016809b0134008801f00b7068411785670432086c1bc8079062e07b40db828b00b501e62b3822f166a2f7a026c077009a004429e822f0ace086410d805f06720bd42e58313036e2f7c89583d515fe07c403f4077804e005a039c1190435012e0ee804a809b006c01d8011006228e200ec0310035005e00885ab200216ac00b801b003a16ac39280111e950076008804c802f00ec00880011f65004600b803b002e01c40f68207155a05b411785670162004410d81b700f60b7413d8bcb0aea007403982771b2d01ce3ca8be3011900766d88d9b1b5a00746bf4071834201c200bc033002e09cc0088d9280e308ac17689ba808b11440f78013008901be2b58c06803b0a8400e8672802f006c000c01700ae1ad400040579faa00c6018801714ce15c441d806700d20ad2018c071002e182c7ee801700e2019c03782f300ae067c03382f3170e0afc2b286b90062279c1d5844f04f60a3c2a3836d17e602dc2df821f079a06a43b78dfb1ede020c767406f85e602cc267855700de0b84070846b015210fc7f18dfb1ede072c767407180fe024a00ec46320aa20dc5288054802f067c00e8fd5002e067c00e809280d337ec0278e68802f067c00e8fd5033e007400b80678c5a02441ee8c7f164a13c409981d7018a027a00bc19f003a01a403b807300ce01c419e84cf0bee2c042bb82b107960f6400b83f102260a5403c867f05ba0bc413b86d706c21e3c350866b211216c40d381dd0b4e129416d407180ee067c00e8fde80cf022c03380b3099e0f2c586801707e608ec163406785e637f47698f7100ce09fc0638071028e3fb2045c2f31fd23b4473580fd02823caa039c5ab033e007403b806914763fd47f88073145e034c4fb84d10e42058c0a183df03463cca039c9f504fe01cc045805104c60a847994077833e007403b83bd00fd01de0cf801d083201fc1798b8700ae17bc01886b913ce10fc1d5844f04f60a3c29b835d082e1b5c25480770d4501a60cf801d1faa067c00e8069012b048c2a481d70d7a0242034c069012a0ccc003819f003a37ec7b78051057203e42a38aff00ae3b3c2b28a35017a1bb40a483cd043e2ada04ac19f003a01fa034c19f003a01a403f408b8b563dda039c5ab1c0101a60cf801d000e156c2ac910105e6015e0cf807915163b3c37687371bf642647b7404782fa03dc82a905103ba413c02382370742070201ec11309760382019c3db0053006c013c029019600a4117802700661c140df80571306214a013c02900661c142b4822f00d206fc02b8027007a06544298373053e06dc13d80951c8e013c1c8403d837e00a404b807b00661c1411780570432086c034802708f20bac429829f12fa02b41c881151eb500ce11780570066009c429829f1e9100ce01481bf012e01ec117821904360ce42b48033049a09840db827b00ae00a40df822f04360b7410c82370ad200f404a82770f2241440e1864d009e3a0c5238d6080af00a40df809700f601cc02b822f0432086c19c816d0ad215b4194806906d2018c0ca824d06e615442f483af0b45015e0df8029012e01ec03989eb045e086410d82dd046e15a401e8fff20020c147fd85ab00ae430c26e407380e63b7203dc22f043608641f589e704ca0a2c4d84073813206fc0148097045e08647fb807300f6022c1218069145e14e204cc0290e0a01ea019c7050bda025c2b4822f007a0864019824313ee28bc29c828b0cce18640db844f0c620b2429b817e80f706fc0148097045e15a401e8d971ff63fdc03d8ff8812f15a4117803d043614f42f88b8f06a6025c4d2836706ca172c35f80bb227a163c107406f80621ae4267806f0896161c36a409788862762039c0731c05022e7fc8e031ffe3de41fc8051102101ce7fc8fff025e39c2037c5ed0cca11243094033843226dc121803280d315a41458203036d015e410885b0bba1a342f189f080670d9410780ba805306fc0198b2d0ace00a4774805700d21e0c0148ea080d300a476e40578052015c0378eea80af00a47758029045e14f410c821b00be08dc4d285cb036e0774043804d8b563bca01ec1fd0022086410d8201136206f2014c123037e00a4019c567045e086410d8033048620ec12783290a4a2ce2019c21904360ce41268261159500a601e81bf0066158c034822f0432086c19c824d0052013480380271e990136117821b05ba086429e84411fee0a0c1568e0f095201c41e583c9014a3e1a014c03d00523ff43c18f46805308bc10c80330ac6086c16e803d08320d2c220807300520a0c04b8277055a1e542548737079603945e8805700b22642014c441045e08640df856300d2086c19c824d00522b7c1b08203036e09ec0388f78805308bc10c81bf0ac601a410d8339049a08dc01489a50b9606dc0ee8b2f00a23de2014c22f0052158c517804d040606dc13d8d9701163cd2039ce03189e375a019c03300e64074117821b0ace3ff404b80510132149418983c916962b7c7c64099845e08642b38bdf0b8209945994073807a) (ReplayFast.packedGroup 6 0x29c12784a900020e541948029010e1dc40188ffb007206e201ac025000206fc0338e71009e380a017c02f209d00c600080332001003603b9089004e06a438686f110ce003402e8e0a8023000405380108057000401980270236008c0538029011a404c0408f388053029c7ff4025814e008e76e800100863a8200fc07f0e1900160028088803b00140354019800a29b200bc0050b09003600281ce8013001421c4003800a0032000c00100060022009c0050be2112430c84990871001e00383c88017086c1ec8b5f0049001e1e380730431000e001800b000e01e2007c0050a7e179a005c005000608bc596821904360b7400580971fc6017c7ea8ecf1bf63dbc026872680170004004cfdf000700ec02d801705e6004a000c4190002007c00182f300b5000e20c801f0026005a000c0011fba01d47944001800a000c25483cb0792093c1ef83cd1cd200047d481ab1b26002410c8237028a02546fd4009843e08b40328dfa8007000c0008b2d1f51000e004883b000500260048dfb00163dbc0038fdf0ae23f94767809f1fc62fb416e80db00f63f9a005cfd500623ea45f685710ab60ccc7f383311fc9002602b801a800b0024139807d000a007400c400580520064002829d0016003c0548eec801f00a40138ec48017008c0058082800701a4001400b805e00a40058019000a3ba42b6882f107638c2005c019000a0a74017904f038a01c40ee8237000a003c22f8019053a002c00490cb0e7e0e0c31b839b01e20e841ef8165011e03d401580af00923582017d051011500a600c8005053a009c01f801a8047003c20c800b00120b4400f401980523ed40118fd500e200bc7fb801900da365c09583ef012a39c40da8e02805f01c400286e3001d006600c8ffa8053008c0138fd48047006400784190016002400f82d11ff50066014800f08320024139801f0121003e01781bf00ce00bc013801b0082003c0568dc4801f00bc013801b0082003c1978051015a200a007c037005e001c01a800f00de01040df80d30032001452d805d200900660178041006e00d40078027003601bc00c81e3015a3b8a00cc023006e034c00c815b005e009c01a800f008201bc01981bf0016002415d8053043e086403189b70492090c1b28209020e0aac04d8a03149e016408787a4804700dc0178027006a003c00d806f006601040df80d3008e014c10f802300c5014e0178027166e006a011c02f008200d401b800f00de009c00d8047037e05c4069801902b600cc10c89b7046e09241b2904f02060aac3bd815300461cac50189c300b2035c6e2404783c2262a011cb370c020b5200cc035006e003c0378041005e009c003801b01a602a40018061200a3dfc0238052801f00bc0198041000a009c01b80d3000e002c00d80191ef6402c8048275054e0a8c045806d04ba39cc01190511b3238140ee800f1495006601b802f008206fc06980191f0601740338e0c803300bc00282a308c601c400c80ab2196176402a4053808200bc0df805300a2019c6dc4041805e010c002400f846e003a01bc037016a02c429e8040806f00dc0598093000a0a7401f8eea816b035401b8ed3004e18e2049c0931dc102ce76980a71fad02c6013801b015b029c0498007033e001401a8ff700763f541ed900101023ffc037801180223fea04ccb4100ed024e0538ff8812300047d34083800214f47d4407d8a7a00ea01fc27f013100167508f35000a3ca401380a71e3d001600289fb083200de29e801e800b020c03e8f351e523d0401380371e960b9c002839501223d22002cf3501063ca401380371e960b9c78f807d1e82024c7a380071e8600d47228053007e00147a4407d80fa3ca4041c03500e209740418dd680fb06fc03e805d00ce375203ec7bb004e00dc043879700fa3c9c2158eac80fb009c08d82e7211e00d40ce87a11d560044753806f022d00e616e83748053004401440058bda001200bc22f0d0a005a009c567002601f401c8002805f000429e801a8023004401740478022011a002c011000902ae00880e2815300440a7406180220182053c01105c9029600880de813f004405c4099802203aa049c01102a10246008816080eb004403a408d80220d22043c0110319013e027800280f3000408d8faa808b00445584023802203da010c011010d00660088426802f008400b8018804300841bf80450033016c00c40219cfe00842ba80190ace0684117821b0432008c03c831703da2f2c0db408b802205f2022ce7f01163a0474380190ace008c008845d00323a0c06e80451ac1022e556801880ff422403bc011031101c6008818080db00440ab405d80220172026c05105f9010e00883a6804707c40d0822f043605a412a81b6802f001c73f8e450046005c00384cf0bee3a1c58683cb07be0fcc29086a905ba1e747384017803217dc2b989d90eba005a011c0331cd1005e2fb8007099e26845d189b50a5e0d5c2e640038006004603680110046005c026803b03422ab417983bd00e2159c29e822f03da0d4c10d82190d0a06dc03d82dd06f209ec4fe830d00f21a641e583df0072010c1c082bd1ff5005e03b808b002e01fc596801705e602340288dfa811b005c7b7408b802e019c2d58deb1f660144090407780ee005c7d4822f04363b3c16e82bd04f60a0c7f1809713ce)) (q (ReplayFast.packedGroup 3 0x169a001c001004600d40128011037e019c01380870ee2001c4fb864f0e421b9c2688443000a00640428219013a02844f4821f0006007c0d2801500624052003c0250002008c01a80290022021c3b8808b20a20d640df8067004e003410f82190436001c11b82dd005e0f641e58017010a028c5e8800f000615640058015004200c61da804a805f0004254802e801b007c0069006805f00bc14482a3203e385c5498f8e8023008c0188705002100c630f8025004600d401480110abe01bc2b580311ffa3fdc03b87d700e21cdc8658579050e0b1405280990c0e19640ee86ad0b220e84022842f1ff2116c1f082388053) (q (ReplayFast.packedGroup 1 0xc0158ff6800700040118035005200440198027037e000c2b28b8f0be200740168577098a00f433484490026184c00485cb10d60b3c24b89b70b66) (ReplayFast.packedGroup 0 0x4013801b004600d401480250022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32217 : (runProg 6 (evenMask 217) (s32217,get4 s32217 0) p32217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s32217 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R (R (R Z7696 u34 34) u89 89) u98 98),(R u1 Z13 1)⟩,⟨Z1029,Z5072,Z1029,Z1029⟩,⟨(R u48 Z2047 48),Z5872,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z6970,Z2962,Z2962⟩⟩,⟨⟨Z303,Z4003,Z303,Z303⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R Z2241 u75 75),(R Z6182 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3115,(R (R Z7130 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z611,Z4387,Z611,Z611⟩,⟨(R u32 Z1530 32),Z5525,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),(R Z6508 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R Z7277 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z773 u75 75),Z4773,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5689,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2648,(R Z6777 u75 75),Z2648,Z2648⟩,⟨Z3514,(R Z7441 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R (R Z7740 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z5134,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5994,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3005,Z7016,Z3005,Z3005⟩⟩,⟨⟨Z344,Z4067,Z344,Z344⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R u112 Z2281 112),(R Z6258 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3152 u117 117),(R (R (R (R Z7178 u34 34) u74 74) u75 75) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z638,Z4489,Z638,Z638⟩,⟨Z1572,Z5570,Z1572,Z1572⟩,⟨(R u112 Z2435 112),(R (R Z6548 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R Z7311 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z894,Z4863,Z894,Z894⟩,⟨Z1818,Z5726,Z1818,Z1818⟩,⟨Z2676,(R (R Z6839 u34 34) u98 98),Z2676,Z2676⟩,⟨Z3591,Z7486,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z187,Z3857,Z7821,Z187⟩,⟨(R u85 Z1175 85),Z5181,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2146,(R (R Z6062 u34 34) u98 98),Z2146,Z2146⟩,⟨Z3037,(R Z7055 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z378,Z4159,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5357,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2329 101),Z6342,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u118 Z3204 118),(R Z7202 u74 74),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z668 u69 69),Z4579,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5601,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),Z6652,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3430,(R (R (R Z7353 u34 34) u75 75) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z941,Z4936,Z941,Z941⟩,⟨(R Z1870 u98 98),Z5765,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6902 u74 74),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3654,(R (R Z7524 u34 34) u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5230,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,Z6120,Z2205,Z2205⟩,⟨Z3078,Z7088,Z3078,Z3078⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4231,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1473,Z5394,Z1473,Z1473⟩,⟨(R u48 Z2359 48),(R Z6408 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7241 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z721,Z4687,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5657,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2550 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R Z7401 u34 34) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z992,Z5055,Z992,Z992⟩,⟨(R u55 Z1983 55),Z5840,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z6936 u34 34) u98 98),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3715,(R (R Z7591 u34 34) u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R Z7703 u89 89),(R u65 Z21 65)⟩,⟨Z1037,Z5083,Z1037,Z1037⟩,⟨(R u112 Z2061 112),Z5943,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,(R Z6986 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z310,Z4015,Z310,Z310⟩,⟨Z1333,Z5265,Z1333,Z1333⟩,⟨(R u48 Z2253 48),(R Z6224 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3125,(R (R Z7136 u34 34) u98 98),Z3125,Z3125⟩⟩,⟨⟨(R Z616 u75 75),Z4407,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5530,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R Z6526 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7292 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4785,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z5700,Z1797,Z1797⟩,⟨(R (R Z2652 u50 50) u51 51),Z6793,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3533,(R (R Z7446 u34 34) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R (R Z7753 u34 34) u98 98),Z160⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5141,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2115,Z6018,Z2115,Z2115⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7038 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4095,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨Z2295,(R Z6270 u75 75),Z2295,Z2295⟩,⟨(R Z3157 u117 117),(R (R Z7185 u74 74) u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4511,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z5575,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),(R (R Z6564 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R (R (R Z7322 u34 34) u75 75) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4904,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1843,Z5741,Z1843,Z1843⟩,⟨Z2680,(R (R Z6846 u34 34) u98 98),Z2680,Z2680⟩,⟨Z3615,(R (R Z7491 u34 34) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z191,Z3863,Z191,Z191⟩,⟨(R u85 Z1188 85),Z5186,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2165,Z6090,Z2165,Z2165⟩,⟨Z3044,(R Z7067 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z400,Z4179,Z400,Z400⟩,⟨(R u96 Z1444 96),Z5363,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2334,Z6352,Z2334,Z2334⟩,⟨(R u55 Z3225 55),(R Z7208 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z676,Z4599,Z676,Z676⟩,⟨(R u96 Z1608 96),Z5615,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),Z6704,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3436,Z3436⟩⟩,⟨⟨Z967,Z4979,Z967,Z967⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5776,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2789 55),(R Z6908 u74 74),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3674,(R (R Z7530 u34 34) u98 98),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R u96 Z1241 96),Z5240,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2217,(R (R Z6132 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3092,(R (R Z7097 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z519,Z4247,Z519,Z519⟩,⟨(R Z1490 u21 21),Z5405,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2363 48),Z6416,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z736,Z4707,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5661,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R (R Z6748 u74 74) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z7409,Z3488,Z3488⟩⟩,⟨⟨Z1014,Z5060,Z1014,Z1014⟩,⟨(R u101 Z2004 101),Z5855,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u118 Z2879 118),Z6945,(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3724,Z7603,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3793,(R Z7716 u89 89),(R u65 Z64 65)⟩,⟨Z1041,Z5104,Z1041,Z1041⟩,⟨(R u112 Z2070 112),(R Z5964 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,(R (R Z6994 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z321 u3 3),Z4031,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1355 u89 89),Z5272,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),(R Z6236 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3131 u57 57),Z7156,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z621,Z4439,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5548,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R (R (R Z7297 u34 34) u75 75) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4806,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨Z2664,Z6805,Z2664,Z2664⟩,⟨Z3555,(R (R Z7452 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z173,Z3842,(R (R Z7766 u34 34) u98 98),Z173⟩,⟨(R u85 Z1129 85),Z5146,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2125,Z6026,Z2125,Z2125⟩,⟨Z3026,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3026,Z3026⟩⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,⟨(R (R Z1410 u75 75) u89 89),Z5332,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2316 u37 37),(R Z6288 u75 75),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3180 u54 54),(R (R Z7191 u74 74) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z651,Z4531,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5580,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),Z6580,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3399,(R Z7330 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z922,Z4916,Z922,Z922⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨(R u118 Z2774 118),Z6867,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3619,Z7499,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3867,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),Z5197,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),(R Z6102 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3048,(R (R Z7072 u34 34) u98 98),Z3048,Z3048⟩⟩,⟨⟨Z405,Z4199,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5370,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2339 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3259 u119 119),(R Z7218 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z680,Z4647,Z680,Z680⟩,⟨(R u32 Z1632 32),Z5634,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2487 112),Z6717,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3445,(R Z7380 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z981,Z4996,Z981,Z981⟩,⟨(R (R Z1948 u37 37) u54 54),Z5787,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u55 Z2796 55),(R Z6918 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3697,Z7538,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z1255,Z5247,Z1255,Z1255⟩,⟨Z2227,Z6148,Z2227,Z2227⟩,⟨Z3103,(R (R (R Z7118 u34 34) u89 89) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4287,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5414,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2377 112),Z6440,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z740,Z4727,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5669,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3496,Z7416,Z3496,Z3496⟩⟩,⟨⟨Z1019,Z5064,Z1019,Z1019⟩,⟨(R u101 Z2018 101),Z5860,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 Z2927 113),Z6950,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3739,Z7617,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3821,(R (R Z7734 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5122,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨Z2996,(R (R Z7000 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨Z333,Z4047,Z333,Z333⟩,⟨(R Z1359 u74 74),Z5288,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),(R Z6244 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R (R Z7173 u74 74) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z628,Z4475,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5563,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,(R Z7306 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4843,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u97 97),Z5712,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2672,(R Z6830 u89 89),Z2672,Z2672⟩,⟨Z3564,Z7468,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z181,Z3853,Z7779,Z181⟩,⟨(R u55 Z1155 55),Z5160,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2133 u97 97),(R Z6038 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3031,(R Z7051 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z372,Z4147,Z372,Z372⟩,⟨(R u32 Z1419 32),Z5338,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2321 u37 37),Z6300,(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨(R u118 Z3189 118),(R Z7196 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z660,Z4563,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5584,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z6600,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3420,(R (R Z7346 u75 75) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R Z932 u81 81),Z4926,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1866 u98 98),Z5749,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u118 Z2778 118),(R Z6890 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3647,(R Z7516 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z255,Z3871,Z255,Z255⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z3052,Z7082,Z3052,Z3052⟩⟩,⟨⟨Z472,Z4215,Z472,Z472⟩,⟨(R u96 Z1458 96),Z5376,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),Z6396,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z7225 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z706,Z4675,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5647,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),Z6729,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7396 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R Z986 u81 81),Z5030,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5827,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u55 Z2807 55),(R Z6923 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3704,(R Z7582 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3983,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5257,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2237 u75 75),Z6164,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3108,(R Z7125 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z586,Z4311,Z586,Z586⟩,⟨(R u32 Z1520 32),Z5518,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7264 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z748,Z4756,Z748,Z748⟩,⟨(R u96 Z1658 96),Z5684,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,(R Z6762 u74 74),Z2628,Z2628⟩,⟨Z3503,(R (R (R Z7434 u34 34) u89 89) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z1024,Z5068,Z1024,Z1024⟩,⟨(R u48 Z2039 48),Z5868,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),Z6958,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3759,(R (R (R Z7690 u34 34) u89 89) u98 98),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R Z7698 u89 89),(R u1 Z14 1)⟩,⟨Z1030,Z5076,Z1030,Z1030⟩,⟨(R u48 Z2048 48),Z5879,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R (R Z6982 u34 34) u89 89) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z304,Z4007,Z304,Z304⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨Z2242,(R Z6184 u74 74),Z2242,Z2242⟩,⟨Z3119,(R (R Z7131 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4391,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1531 32),Z5526,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),(R Z6510 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7280 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z774,Z4778,Z774,Z774⟩,⟨(R (R Z1789 u3 3) u51 51),Z5692,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6782 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3515,(R Z7442 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z7748 u34 34) u98 98),Z141⟩,⟨(R (R Z1119 u21 21) u54 54),Z5137,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5996,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3006,Z7034,Z3006,Z3006⟩⟩,⟨⟨Z345,Z4075,Z345,Z345⟩,⟨Z1380,Z5303,Z1380,Z1380⟩,⟨(R u112 Z2285 112),(R Z6260 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3153 u117 117),(R (R Z7179 u74 74) u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4491,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5571,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3386,(R Z7313 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R Z905 u50 50),Z4877,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1828,Z5729,Z1828,Z1828⟩,⟨Z2677,(R (R Z6841 u34 34) u98 98),Z2677,Z2677⟩,⟨Z3595,Z7487,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z188,Z3859,Z7830,Z188⟩,⟨(R u85 Z1177 85),Z5183,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2158 u34 34),(R (R Z6064 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3041,(R (R Z7057 u75 75) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z379,Z4163,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5359,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2330 101),Z6344,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3207,(R (R Z7204 u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z669 u69 69),Z4583,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z5603,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),Z6664,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3432,(R (R (R Z7355 u34 34) u75 75) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4940,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u101 Z1899 101),Z5766,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6903 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3656,(R (R Z7525 u34 34) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3876,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1235 96),Z5231,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,(R Z6126 u89 89),Z2209,Z2209⟩,⟨Z3080,Z7093,Z3080,Z3080⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4235,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1479,Z5395,Z1479,Z1479⟩,⟨(R u48 Z2360 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7242 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z4689,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),Z5658,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2552 113),Z6741,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,Z7402,Z3462,Z3462⟩⟩,⟨⟨Z993,Z5057,Z993,Z993⟩,⟨(R u55 Z1996 55),Z5848,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2840,Z6937,Z2840,Z2840⟩,⟨Z3716,(R (R Z7594 u34 34) u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R Z7704 u89 89),(R u65 Z25 65)⟩,⟨Z1038,Z5091,Z1038,Z1038⟩,⟨(R u112 Z2064 112),Z5951,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R Z6989 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z314,Z4019,Z314,Z314⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u48 Z2254 48),(R Z6228 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3126 u57 57),Z7138,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4411,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5537,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z6528 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7293 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4789,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,Z5701,Z1798,Z1798⟩,⟨Z2659,(R Z6795 u89 89),Z2659,Z2659⟩,⟨Z3534,(R (R Z7447 u34 34) u98 98),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z161,Z3830,(R (R Z7756 u34 34) u98 98),Z161⟩,⟨(R u85 Z1126 85),Z5143,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2116,Z6020,Z2116,Z2116⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7039 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z349 u69 69),Z4099,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5309,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2305,(R Z6272 u75 75),Z2305,Z2305⟩,⟨Z3158,(R (R Z7186 u74 74) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z645,Z4515,Z645,Z645⟩,⟨(R u32 Z1577 32),Z5576,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R Z6566 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R Z7323 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4909,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R Z1844 u34 34),Z5742,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6847 u34 34) u98 98),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3616,Z7492,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z192,Z3864,Z192,Z192⟩,⟨Z1191,Z5189,Z1191,Z1191⟩,⟨Z2168,Z6094,Z2168,Z2168⟩,⟨Z3045,Z7068,Z3045,Z3045⟩⟩,⟨⟨Z401,Z4183,Z401,Z401⟩,⟨(R u96 Z1445 96),Z5365,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2335 101),(R Z6358 u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u55 Z3228 55),(R Z7209 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z677,Z4615,Z677,Z677⟩,⟨(R u32 Z1627 32),Z5628,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z6708,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z968,Z4984,Z968,Z968⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5778,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2790 55),(R Z6910 u74 74),(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3675,Z7532,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5241,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2218,Z6134,Z2218,Z2218⟩,⟨Z3098,Z7098,Z3098,Z3098⟩⟩,⟨⟨Z522,Z4251,Z522,Z522⟩,⟨(R u85 Z1500 85),Z5407,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2364 48),Z6424,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z737,Z4711,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5662,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2603 113),(R Z6750 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,Z7410,Z3489,Z3489⟩⟩,⟨⟨Z1015,Z5061,Z1015,Z1015⟩,⟨(R u101 Z2007 101),Z5856,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2891 u119 119),Z6946,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3733,Z7604,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7717 u89 89),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5110,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2071 112),(R Z5966 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,(R (R Z6995 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R Z323 u3 3),Z4035,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5280,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6238 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3132,Z7162,Z3132,Z3132⟩⟩,⟨⟨Z622,Z4447,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5549,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),(R (R Z6535 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,(R Z7300 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4822,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1809,Z5705,Z1809,Z1809⟩,⟨Z2668,(R (R Z6808 u34 34) u98 98),Z2668,Z2668⟩,⟨Z3559,Z7455,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z174,Z3847,(R (R Z7767 u34 34) u98 98),Z174⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5147,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2128,Z6030,Z2128,Z2128⟩,⟨Z3028,(R Z7044 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z354,Z4123,Z354,Z354⟩,⟨(R Z1411 u75 75),Z5335,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2317 u37 37),(R Z6290 u75 75),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3181,(R (R (R Z7192 u34 34) u74 74) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z654,Z4535,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5581,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),Z6592,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3412,(R Z7331 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z923,Z4921,Z923,Z923⟩,⟨Z1854,Z5746,Z1854,Z1854⟩,⟨(R u118 Z2775 118),Z6873,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3620,Z7500,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3868,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z5198,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6104 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3049,Z7075,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z450 65),Z4203,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z5372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,Z6378,Z2340,Z2340⟩,⟨Z3260,(R Z7220 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z694,Z4651,Z694,Z694⟩,⟨(R u32 Z1633 32),Z5635,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2500 49),(R Z6720 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3446,(R Z7381 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R Z983 u81 81),Z5001,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5824,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u55 Z2797 55),(R Z6919 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3699,Z7550,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,⟨(R Z1275 u9 9),Z5248,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2229,Z6158,Z2229,Z2229⟩,⟨Z3104,(R Z7119 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4291,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z5416,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2378 112),Z6442,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z741,Z4745,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2616 113),(R Z6757 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩,⟨⟨Z1021,Z5065,Z1021,Z1021⟩,⟨(R Z2028 u119 119),Z5861,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2930 113),Z6952,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3741,Z7631,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3822,(R (R Z7735 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5127,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2084,(R Z5986 u89 89),Z2084,Z2084⟩,⟨Z2997,Z7002,Z2997,Z2997⟩⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,⟨Z1360,Z5291,Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z6250 u75 75) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3144,(R (R Z7174 u74 74) u75 75),Z3144,Z3144⟩⟩,⟨⟨Z632,Z4479,Z632,Z632⟩,⟨(R u96 Z1559 96),Z5564,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),(R (R Z6543 u34 34) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,(R Z7307 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4848,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u97 97),Z5713,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2673,(R Z6832 u89 89),Z2673,Z2673⟩,⟨Z3572,Z7471,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z183,Z3854,Z7780,Z183⟩,⟨(R u55 Z1166 55),Z5167,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2134 u97 97),Z6042,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3032,(R Z7052 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z374,Z4149,Z374,Z374⟩,⟨(R u32 Z1424 32),Z5339,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u101 Z2326 101),(R (R Z6310 u34 34) u98 98),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3190,(R Z7199 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z663,Z4567,Z663,Z663⟩,⟨(R u96 Z1601 96),Z5585,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z6632,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3424,(R (R Z7350 u75 75) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z933 u81 81),Z4927,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1867 u98 98),Z5751,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u118 Z2779 118),(R (R Z6891 u34 34) u98 98),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3649,(R Z7520 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z256,Z3872,Z256,Z256⟩,⟨(R u32 Z1219 32),Z5217,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2200,Z6114,Z2200,Z2200⟩,⟨Z3054,(R Z7084 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z475,Z4219,Z475,Z475⟩,⟨Z1463,Z5378,Z1463,Z1463⟩,⟨(R u48 Z2350 48),Z6398,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7226 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z718 u74 74),Z4679,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z5648,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),Z6730,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7397 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z988 u81 81),Z5036,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z1959 101),Z5832,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6930 u75 75),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3706,(R Z7587 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R Z2238 u75 75),Z6168,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3109,(R Z7126 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z588,Z4347,Z588,Z588⟩,⟨(R u32 Z1521 32),Z5520,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7272 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z749,Z4757,Z749,Z749⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5685,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6765 u75 75),Z2645,Z2645⟩,⟨Z3505,(R Z7435 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1025,Z5069,Z1025,Z1025⟩,⟨(R u48 Z2041 48),Z5869,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z6961 u34 34) u98 98),Z2946,Z2946⟩,⟨Z3760,(R (R (R Z7691 u34 34) u89 89) u98 98),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3765,(R Z7699 u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1031,Z5077,Z1031,Z1031⟩,⟨(R u48 Z2050 48),(R Z5891 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6983 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4009,Z308,Z308⟩,⟨Z1324,Z5263,Z1324,Z1324⟩,⟨(R u48 Z2248 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3120,(R (R Z7134 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4399,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1532 32),Z5528,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R Z6512 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7281 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z775 u75 75),Z4779,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5694,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6783 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3528,(R Z7443 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R (R Z7751 u34 34) u98 98),Z158⟩,⟨(R (R Z1120 u21 21) u54 54),Z5138,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z2110,Z6002,Z2110,Z2110⟩,⟨Z3009,Z7036,Z3009,Z3009⟩⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨(R u112 Z2286 112),(R Z6266 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3155 u117 117),(R (R Z7181 u74 74) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4503,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5573,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3388,(R Z7318 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4889,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1839 u34 34),Z5733,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2678,(R (R Z6842 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3613,Z7488,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3860,Z7842,Z189⟩,⟨(R u85 Z1185 85),Z5184,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨Z3042,(R (R (R Z7058 u34 34) u75 75) u98 98),Z3042,Z3042⟩⟩,⟨⟨Z380,Z4167,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5360,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2332 101),Z6348,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3211,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z670 u69 69),Z4587,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z5606,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),Z6668,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3433,(R (R (R Z7356 u34 34) u75 75) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4942,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5767,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6906 u74 74) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3658,(R (R Z7528 u34 34) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3877,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1236 96),Z5235,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2210,(R Z6128 u89 89),Z2210,Z2210⟩,⟨Z3081,Z7094,Z3081,Z3081⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4239,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1482,Z5396,Z1482,Z1482⟩,⟨(R u48 Z2361 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7246 u74 74) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z724,Z4691,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5659,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6746,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3465,Z7404,Z3465,Z3465⟩⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨(R u55 Z1997 55),Z5849,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2846 55),Z6939,(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3718,(R (R Z7595 u34 34) u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3773,(R Z7712 u89 89),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1039,Z5097,Z1039,Z1039⟩,⟨(R u112 Z2065 112),Z5954,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R Z6990 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z315,Z4023,Z315,Z315⟩,⟨Z1351,Z5267,Z1351,Z1351⟩,⟨(R u48 Z2255 48),(R Z6230 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3127 u57 57),Z7144,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z618,Z4419,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5543,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),(R Z6532 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R Z7294 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4793,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5702,Z1799,Z1799⟩,⟨Z2661,(R (R Z6796 u34 34) u98 98),Z2661,Z2661⟩,⟨Z3540,(R (R Z7450 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,(R (R Z7757 u34 34) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5144,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2121,Z6022,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7040 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4107,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1408 u89 89),Z5317,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2311,(R Z6284 u75 75),Z2311,Z2311⟩,⟨Z3164,(R (R Z7187 u74 74) u75 75),Z3164,Z3164⟩⟩,⟨⟨Z648,Z4519,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5578,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R (R Z6568 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R Z7325 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨Z1850,Z5743,Z1850,Z1850⟩,⟨(R u118 Z2771 118),Z6849,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3617,Z7494,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z193,Z3865,Z193,Z193⟩,⟨(R Z1199 u119 119),Z5194,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2183 u98 98),Z6098,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3046,Z7069,Z3046,Z3046⟩⟩,⟨⟨Z403,Z4187,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2336 101),(R Z6360 u89 89),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3234,(R Z7213 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z678,Z4619,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5631,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),Z6710,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R Z7367 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z969,Z4985,Z969,Z969⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R u55 Z2791 55),(R Z6914 u74 74),(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3679,Z7536,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨Z3099,Z7105,Z3099,Z3099⟩⟩,⟨⟨Z531,Z4275,Z531,Z531⟩,⟨(R u85 Z1501 85),Z5408,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2375 112),Z6426,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R (R (R Z7251 u34 34) u74 74) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z738,Z4717,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5666,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2604 113),(R Z6751 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,(R Z7412 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1017,Z5062,Z1017,Z1017⟩,⟨(R u101 Z2014 101),Z5857,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u113 Z2921 113),(R Z6948 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3735,Z7615,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3799,(R Z7720 u89 89),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5116,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2073 112),(R Z5968 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,(R (R Z6998 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R Z326 u3 3),Z4039,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5286,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6240 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,Z7171,Z3137,Z3137⟩⟩,⟨⟨Z626,Z4459,Z626,Z626⟩,⟨(R u96 Z1556 96),Z5560,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7301 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4839,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1810,Z5706,Z1810,Z1810⟩,⟨Z2670,Z6817,Z2670,Z2670⟩,⟨Z3560,Z7458,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z177,Z3849,(R (R Z7768 u34 34) u98 98),Z177⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5151,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z2130 u97 97),(R Z6034 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3029,(R Z7046 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z365,Z4127,Z365,Z365⟩,⟨(R (R Z1412 u75 75) u89 89),Z5336,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2318,(R Z6292 u75 75),Z2318,Z2318⟩,⟨(R Z3182 u54 54),(R Z7193 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z656,Z4543,Z656,Z656⟩,⟨(R u32 Z1582 32),Z5582,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),Z6594,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3417,(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z930 u81 81),Z4924,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1864,Z5747,Z1864,Z1864⟩,⟨(R u118 Z2776 118),(R Z6884 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3642,(R (R (R Z7512 u34 34) u89 89) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z247,Z3869,Z247,Z247⟩,⟨(R u32 Z1212 32),Z5202,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6106 u75 75),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3050,Z7079,Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4207,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1456 96),Z5374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2341 101),Z6390,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3261 u119 119),(R Z7221 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z695,Z4663,Z695,Z695⟩,⟨(R u32 Z1636 32),Z5637,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6721 u34 34) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3447,(R Z7387 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R Z984 u81 81),Z5007,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5825,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u55 Z2801 55),(R (R Z6921 u75 75) u89 89),(R u55 Z2801 55),(R u55 Z2801 55)⟩,⟨Z3701,(R (R (R Z7578 u34 34) u89 89) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3975,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5252,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2232,Z6160,Z2232,Z2232⟩,⟨Z3105,(R Z7121 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z565,Z4299,Z565,Z565⟩,⟨(R Z1515 u89 89),Z5459,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2385 112),Z6444,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,(R Z7258 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z742,Z4751,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5681,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2617 113),(R Z6758 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩,⟨⟨Z1022,Z5066,Z1022,Z1022⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6956,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7738 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5132,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2105 u9 9),(R (R Z5990 u34 34) u98 98),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2998,Z7007,Z2998,Z2998⟩⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,⟨Z1374,Z5292,Z1374,Z1374⟩,⟨(R u112 Z2279 112),(R (R Z6252 u75 75) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R Z7175 u74 74) u75 75),Z3147,Z3147⟩⟩,⟨⟨Z633,Z4483,Z633,Z633⟩,⟨(R u96 Z1560 96),Z5565,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,(R (R Z7309 u75 75) u89 89),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1815 u97 97),Z5714,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2674,(R Z6833 u89 89),Z2674,Z2674⟩,⟨Z3577,Z7472,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z185,Z3855,Z7794,Z185⟩,⟨(R u55 Z1167 55),Z5173,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2135 u97 97),Z6050,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3034,(R Z7053 u75 75),Z3034,Z3034⟩⟩,⟨⟨Z375,Z4151,Z375,Z375⟩,⟨(R u32 Z1425 32),Z5350,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2327,Z6316,Z2327,Z2327⟩,⟨(R u118 Z3201 118),(R Z7200 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z665 u69 69),Z4575,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1602 96),Z5592,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z6646,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3427,(R (R Z7351 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R Z934 u81 81),Z4931,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1868 u98 98),Z5752,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2780 118),Z6894,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3651,(R Z7521 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5224,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,Z6116,Z2203,Z2203⟩,⟨Z3075,(R (R Z7085 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z478,Z4223,Z478,Z478⟩,⟨Z1466,Z5381,Z1466,Z1466⟩,⟨(R u48 Z2351 48),Z6400,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z719 u74 74),Z4683,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1644 96),Z5649,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6734,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩,⟨⟨Z989,Z5046,Z989,Z989⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5834,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6932,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,⟨Z3708,(R (R Z7588 u34 34) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z300,Z3987,Z300,Z300⟩,⟨Z1312,Z5259,Z1312,Z1312⟩,⟨(R Z2239 u75 75),(R (R Z6172 u74 74) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3113,(R Z7127 u89 89),Z3113,Z3113⟩⟩,⟨⟨Z590,Z4375,Z590,Z590⟩,⟨(R u32 Z1522 32),Z5522,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),(R Z6498 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z7275 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z771 u75 75),Z4763,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5686,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2646,(R (R (R Z6769 u34 34) u75 75) u98 98),Z2646,Z2646⟩,⟨Z3506,(R Z7437 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1027,Z5070,Z1027,Z1027⟩,⟨(R u48 Z2044 48),Z5870,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z6964,Z2958,Z2958⟩,⟨Z3761,(R (R (R Z7694 u34 34) u89 89) u98 98),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7702 u89 89),(R u65 Z19 65)⟩,⟨Z1036,Z5078,Z1036,Z1036⟩,⟨(R u112 Z2058 112),Z5918,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6985 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4011,Z309,Z309⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨(R u48 Z2249 48),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R (R Z7135 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4403,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),Z5529,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),(R Z6524 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R Z7291 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z777,Z4783,Z777,Z777⟩,⟨Z1796,Z5696,Z1796,Z1796⟩,⟨(R (R Z2651 u50 50) u51 51),Z6786,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3531,(R (R Z7444 u34 34) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R (R Z7752 u34 34) u98 98),Z159⟩,⟨(R u85 Z1122 85),Z5139,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2113,Z6008,Z2113,Z2113⟩,⟨Z3018,(R (R Z7037 u74 74) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z347 u69 69),Z4087,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R u112 Z2287 112),(R Z6268 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u117 117),(R (R Z7182 u74 74) u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z643 u9 9),Z4507,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5574,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),(R (R Z6562 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R Z7319 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4900,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1840 u34 34),Z5738,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2679,(R (R Z6845 u34 34) u98 98),Z2679,Z2679⟩,⟨Z3614,(R Z7490 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z190,Z3861,Z7852,Z190⟩,⟨(R u85 Z1186 85),Z5185,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2162 u34 34),Z6078,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3043,(R Z7066 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z385,Z4171,Z385,Z385⟩,⟨(R u96 Z1440 96),Z5362,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2333,Z6350,Z2333,Z2333⟩,⟨(R u55 Z3222 55),(R Z7206 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z671,Z4589,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5610,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z6672,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,(R (R (R Z7359 u34 34) u75 75) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4946,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5775,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3672,(R (R Z7529 u34 34) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3878,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1238 96),Z5236,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,(R (R Z6130 u34 34) u98 98),Z2211,Z2211⟩,⟨Z3082,(R Z7096 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z518,Z4243,Z518,Z518⟩,⟨Z1485,Z5404,Z1485,Z1485⟩,⟨(R u48 Z2362 48),Z6414,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7247 u74 74) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z735,Z4699,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5660,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6747,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3467,Z7408,Z3467,Z3467⟩⟩,⟨⟨Z1005,Z5059,Z1005,Z1005⟩,⟨(R Z1999 u37 37),Z5852,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2866 u54 54),Z6944,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3719,(R (R Z7596 u34 34) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3774,(R Z7715 u89 89),(R u65 Z62 65)⟩,⟨Z1040,Z5100,Z1040,Z1040⟩,⟨(R u112 Z2067 112),Z5960,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R (R Z6992 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5271,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6234 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),Z7152,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z620,Z4431,Z620,Z620⟩,⟨(R u96 Z1547 96),Z5547,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R (R Z7296 u75 75) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4795,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z5703,Z1800,Z1800⟩,⟨Z2663,Z6803,Z2663,Z2663⟩,⟨Z3553,(R (R Z7451 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,(R (R Z7758 u34 34) u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5145,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2122,Z6024,Z2122,Z2122⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7042 u74 74) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4111,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5330,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2314,(R Z6286 u75 75),Z2314,Z2314⟩,⟨(R Z3179 u54 54),(R Z7189 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z650,Z4523,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5579,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),Z6576,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R Z7329 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z921,Z4915,Z921,Z921⟩,⟨Z1852,Z5744,Z1852,Z1852⟩,⟨(R u118 Z2773 118),Z6863,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3618,Z7498,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1203 32),Z5196,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6100,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3047,(R Z7071 u89 89),Z3047,Z3047⟩⟩,⟨⟨Z404,Z4191,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5369,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2338 101),(R (R Z6362 u34 34) u98 98),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3258 u119 119),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z679,Z4627,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5632,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),Z6712,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3443,(R Z7377 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z980,Z4992,Z980,Z980⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z5785,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u55 Z2795 55),(R Z6917 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3680,Z7537,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z291,Z3885,Z291,Z291⟩,⟨(R u96 Z1245 96),Z5246,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2226,Z6144,Z2226,Z2226⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4283,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z5413,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2376 112),Z6428,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z739,Z4719,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5668,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2605 113),(R (R Z6753 u74 74) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R (R Z7413 u34 34) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1018,Z5063,Z1018,Z1018⟩,⟨(R u101 Z2016 101),Z5859,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2924 113),(R (R Z6949 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3737,Z7616,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3820,(R Z7732 u89 89),(R u65 Z115 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5120,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2074 112),Z5970,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R (R Z6999 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,⟨(R (R Z1358 u74 74) u89 89),Z5287,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6242 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,Z7172,Z3138,Z3138⟩⟩,⟨⟨Z627,Z4467,Z627,Z627⟩,⟨(R u96 Z1557 96),Z5562,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R (R Z6541 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,(R Z7305 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4840,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u97 97),Z5707,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2671,(R (R (R Z6829 u34 34) u89 89) u98 98),Z2671,Z2671⟩,⟨Z3561,Z7459,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z179,Z3852,Z7776,Z179⟩,⟨Z1148,Z5152,Z1148,Z1148⟩,⟨(R Z2131 u97 97),(R Z6036 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3030,(R Z7050 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z366,Z4135,Z366,Z366⟩,⟨(R u32 Z1418 32),Z5337,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2319 u37 37),Z6298,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3184 u54 54),(R Z7195 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z657,Z4551,Z657,Z657⟩,⟨(R u96 Z1599 96),Z5583,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),Z6596,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3418,(R (R Z7344 u75 75) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R Z931 u81 81),Z4925,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1865 u98 98),Z5748,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u118 Z2777 118),Z6887,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3644,(R Z7513 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z249,Z3870,Z249,Z249⟩,⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6108 u75 75),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3051,Z7081,Z3051,Z3051⟩⟩,⟨⟨Z471,Z4211,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5375,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,⟨(R Z3262 u119 119),(R Z7224 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z697,Z4671,Z697,Z697⟩,⟨(R u32 Z1638 32),Z5642,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2506 113),Z6728,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7395 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R Z985 u81 81),Z5015,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1954 101),Z5826,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u55 Z2802 55),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3703,(R Z7581 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3979,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5253,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨Z3107,(R Z7122 u89 89),Z3107,Z3107⟩⟩,⟨⟨Z567,Z4303,Z567,Z567⟩,⟨Z1519,Z5505,Z1519,Z1519⟩,⟨(R u112 Z2386 112),Z6448,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R Z7262 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z747,Z4755,Z747,Z747⟩,⟨(R u96 Z1657 96),Z5683,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2626 u119 119),(R Z6761 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3501,Z7422,Z3501,Z3501⟩⟩,⟨⟨Z1023,Z5067,Z1023,Z1023⟩,⟨(R u48 Z2035 48),Z5865,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),Z6957,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3758,(R (R (R Z7688 u34 34) u89 89) u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3824,(R (R Z7739 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1095,Z5133,Z1095,Z1095⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z5992 u34 34) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2999,Z7008,Z2999,Z2999⟩⟩,⟨⟨Z336,Z4059,Z336,Z336⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨(R u112 Z2280 112),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3150,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3150,Z3150⟩⟩,⟨⟨Z634,Z4487,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5569,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),(R (R Z6546 u34 34) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R (R (R Z7310 u34 34) u75 75) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z883,Z4862,Z883,Z883⟩,⟨(R Z1817 u97 97),Z5720,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2675,(R Z6836 u89 89),Z2675,Z2675⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z186,Z3856,Z7820,Z186⟩,⟨(R Z1169 u21 21),Z5178,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2136,(R Z6058 u89 89),Z2136,Z2136⟩,⟨Z3035,(R Z7054 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z377,Z4155,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5353,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2328,Z6328,Z2328,Z2328⟩,⟨(R u118 Z3202 118),(R Z7201 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z666 u69 69),Z4577,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),Z5597,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),Z6648,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3428,(R (R Z7352 u75 75) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z936,Z4932,Z936,Z936⟩,⟨Z1869,Z5764,Z1869,Z1869⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6900,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3652,(R (R Z7522 u34 34) u98 98),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z262,Z3874,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5227,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨Z3077,Z7086,Z3077,Z3077⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4227,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1472,Z5393,Z1472,Z1472⟩,⟨(R u48 Z2352 48),(R Z6406 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7239 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z720 u74 74),Z4685,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),Z5652,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6737 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3458,(R Z7400 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z990,Z5053,Z990,Z990⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6935 u89 89),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3710,(R (R Z7590 u34 34) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z302,Z3995,Z302,Z302⟩,⟨Z1315,Z5260,Z1315,Z1315⟩,⟨(R Z2240 u75 75),(R Z6176 u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3114,(R (R Z7128 u34 34) u98 98),Z3114,Z3114⟩⟩,⟨⟨Z591,Z4383,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5524,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R Z6500 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7276 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R Z772 u75 75),Z4772,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨Z2647,(R Z6772 u75 75),Z2647,Z2647⟩,⟨Z3510,(R Z7438 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1028,Z5071,Z1028,Z1028⟩,⟨(R u48 Z2045 48),Z5871,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z6969,Z2959,Z2959⟩,⟨Z3762,(R (R (R Z7695 u34 34) u89 89) u98 98),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32217 ok32217)
