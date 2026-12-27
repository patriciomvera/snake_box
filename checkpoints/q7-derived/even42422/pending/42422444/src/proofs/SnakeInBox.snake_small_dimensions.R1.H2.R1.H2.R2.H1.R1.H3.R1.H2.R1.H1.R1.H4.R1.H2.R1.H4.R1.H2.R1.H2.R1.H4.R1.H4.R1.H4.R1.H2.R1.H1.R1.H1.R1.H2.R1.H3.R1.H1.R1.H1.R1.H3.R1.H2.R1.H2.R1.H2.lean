import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163272884259) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 7379535391378320605224) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639938) (lf 1157560355305472038) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204310323383) (lf 7748542328248197529636) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 936845490254913676) (lf 963865983540641827) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416622745) (lf 9150485880549023481910) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 1044912086343401484) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 7748542335944778924082) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122608365592731) (lf 1135039055815114787) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 8855419053356566134862) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 801730896981164054) (lf 1810649) (lf 1810649)) (lf 3227943)) (node (node (lf 15637749927) (lf 8855274910680699322396) (lf 15637749927) (lf 15637749927)) (node (lf 120410416455883) (lf 141303619682326) (lf 120410416455883) (lf 120410416455883)) (node (lf 201219084517422) (lf 7305658335394219212826) (lf 201219084517422) (lf 201219084517422)) (lf 3408225))) (node (node (node (lf 13490135175) (lf 1134990677302861848) (lf 13490135175) (lf 13490135175)) (node (lf 16443154611) (lf 9371909852132142661672) (lf 16443154611) (lf 16443154611)) (node (lf 65426781003847) (lf 909835987185123398) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 1107975676206350372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1252047979033067543) (lf 1116992771199516707) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845873339) (lf 9372062982216054931510) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956382669815962) (lf 7748371178268217606156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 8560199086184591867974) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 1515681) (lf 9372081014206750490710) (lf 1515681) (lf 1515681)) (node (lf 1990851) (lf 1107976775717404694) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 11068316686594672459788) (lf 7600842271570151194654) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960239378634) (lf 1157540563290570778) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846348531) (lf 8560181047596826542106) (lf 16846348531) (lf 16846348531)) (lf 3195245))) (node (node (node (lf 1155085) (lf 783713199668355102) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 9150404811357684154414) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101254) (lf 141300801044554) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702429936633724986) (lf 891803992932794406) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10404224882845128286218) (lf 1135019264605519907) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107765) (lf 9150566947541339553850) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 9002812825677532119052) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 8560235117180634153034) (lf 3244303) (lf 3244303))) (node (node (lf 125356406571173) (lf 6862891440528599253016) (lf 125356406571173) (lf 125356406571173)) (node (lf 178126521466884) (lf 725164211797442572) (lf 178126521466884) (lf 178126521466884)) (node (lf 62129453998121) (lf 1126008766681628694) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 3288719377) (lf 8043618172535514284062) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728646) (lf 801730904430362660) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104664576213) (lf 1044919783193903130) (lf 139104664576213) (lf 139104664576213)) (lf 3277173))) (node (node (node (lf 918828892453732493) (lf 918826688060915747) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974220161190) (lf 9371909855430677545006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 141303619682412) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 9003056034351061729318) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020239958028) (lf 1135023662652096547) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 8855419050058031251528) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 1044912086612508684) (lf 17114587351) (lf 17114587351)) (lf 3195163)) (node (node (lf 1035923583082487942) (lf 8855148809891132719132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 88521021014038) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 135247849947158) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293515)) (node (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1125990075454144548) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 9076545771971115532324) (lf 2023543) (lf 2023543)) (lf 3244411)))) (node (node (node (node (lf 1597575) (lf 774698303698001936) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337380) (lf 9150422822457658785832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385299) (lf 891810591411847218) (lf 5973385299) (lf 5973385299)) (node (lf 9372063017957968232630) (lf 9076707901557701165092) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14295670941) (lf 1135002771930857507) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 7896134305132256542774) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 1125976880844029964) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 9076707909254282559538) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609754) (lf 1144050653250650147) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499761) (lf 9150666037728258162766) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 1044925280483049494) (lf 1777873) (lf 1777873)) (lf 3375401)) (node (node (lf 128105521160357) (lf 9371864809538799108124) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593516738) (lf 738678859909857306) (lf 119860593516738) (lf 119860593516738)) (node (lf 7584194665) (lf 747682207786909722) (lf 7584194665) (lf 7584194665)) (lf 3514795))) (node (node (node (lf 13490266257) (lf 810733698323603484) (lf 13490266257) (lf 13490266257)) (node (lf 12685058213) (lf 9372062974519473537064) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 1157552660871446598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 9224480012531250675748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573028833030774806) (lf 927843783054671907) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12550824091) (lf 8043699252721969889338) (lf 12550824091) (lf 12550824091)) (node (lf 6241869853) (lf 7453232280287582666764) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 9224281872839343685702) (lf 3326211) (lf 3326211))) (node (node (lf 10773132750418941878306) (lf 7527109330774125920272) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 9372063002007264231514) (lf 2105505) (lf 2105505)) (node (lf 16443547813) (lf 945853783786012694) (lf 16443547813) (lf 16443547813)) (lf 3473719)) (node (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 120960038027404) (lf 141297579819034) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315699) (lf 9224263834251578359834) (lf 16846315699) (lf 16846315699)) (lf 3162479))) (node (node (node (lf 42334217805837) (lf 878304192522305566) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 9371783754641110941742) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1157562556744679498) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 7748542329347709157414) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120409073885339) (lf 963883583041880142) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 9372080998813587701818) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 8560181039900245147660) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 1044946171472969802) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 9371765728147973521432) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 179225630408775) (lf 801729253753634828) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621357445551554600) (lf 1098989367538040854) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293509)) (node (node (lf 7583703085) (lf 9371783745845017919518) (lf 7583703085) (lf 7583703085)) (node (lf 122059683872966) (lf 1157533966891794468) (lf 122059683872966) (lf 122059683872966)) (node (lf 136905641205941) (lf 1107970178648211482) (lf 136905641205941) (lf 136905641205941)) (lf 3228023))) (node (node (node (lf 3154370571) (lf 1116985074618007587) (lf 3154370571) (lf 3154370571)) (node (lf 3825655833) (lf 9298276001523035996206) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 141304022384748) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606779068) (lf 1107976775717978150) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186381) (lf 1080981565829988387) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341879) (lf 9298086866831360507980) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 738675003700232214) (lf 17114587295) (lf 17114587295)) (lf 3326235)) (node (node (lf 26940786663461) (lf 8043537106642709839900) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 141298250317846) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 1126035154961088534) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 11289668611578937106466) (lf 9298239963929923944478) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948553) (lf 891803996489564198) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 7748434241857140441124) (lf 69826975031351) (lf 69826975031351)) (lf 3391869)))) (node (node (node (node (lf 303109) (lf 927820693310300176) (lf 303109) (lf 303109)) (node (lf 101716973740197) (lf 9371864816135868874792) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368595) (lf 945853789087875122) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 9002956954059747770404) (lf 2039929) (lf 2039929))) (node (node (lf 14228553880) (lf 981883680853491747) (lf 14228553880) (lf 14228553880)) (node (lf 67623924949019) (lf 9371873831031705026614) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 9002956961756329164850) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 6862891436130552741904) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9372081009808703979598) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 1125990074983677974) (lf 1712289) (lf 1712289)) (lf 3506473)) (node (node (lf 12550791341) (lf 9371927859933582409756) (lf 12550791341) (lf 12550791341)) (node (lf 6241755211) (lf 1157516374034399258) (lf 6241755211) (lf 6241755211)) (node (lf 140753663492304) (lf 7305712378589747757082) (lf 140753663492304) (lf 140753663492304)) (lf 3228003))) (node (node (node (lf 109962438312070) (lf 954848888546943004) (lf 109962438312070) (lf 109962438312070)) (node (lf 1499191) (lf 7896134299634698403884) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1107994370789785670) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 8560090982201348735014) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1135009369000722467) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150512904345811009594) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 9002758782482003574796) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 1044943972449714246) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 7896134284241535614992) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1107983372787269654) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 846773498580074636) (lf 7527091324072197799966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1157560354500165658) (lf 5436465223) (lf 5436465223)) (node (lf 68727597867093) (lf 9002920919765170602010) (lf 68727597867093) (lf 68727597867093)) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 963857187447529502) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322675) (lf 7896134300734210031662) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 1157560358258262098) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 9076707902657212792870) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 981886983952629915) (lf 1080977173353726030) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058221) (lf 9150512912042392404040) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 9224263826554996965388) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 9224471026222716846154) (lf 3277079) (lf 3277079))) (node (node (lf 96218610196615) (lf 6346391615862070296604) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 1157540562351046668) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 115455969345558) (lf 136904835899561) (lf 136904835899561)) (lf 3227975)) (node (node (lf 11879702701) (lf 7896134291938117009438) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 90170758889508) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 9224480007033692536858) (lf 139104664330421) (lf 139104664330421)) (lf 3408249))) (node (node (node (lf 1216014782356914186) (lf 963864884028997667) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 1157562559697469558) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800671) (lf 9224480013630762303526) (lf 8523800671) (lf 8523800671))) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9372026965513663807564) (lf 12819325103) (lf 12819325103)) (node (lf 1056857) (lf 909811792090447894) (lf 1056857) (lf 1056857)) (lf 3359007)) (node (node (lf 10920940896786848227364) (lf 8043591149838238384156) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 50033081294923) (lf 141300800765974) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441600868396) (lf 7453223280784909303834) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3391829)) (node (node (lf 102816619602099) (lf 7600842277067709333544) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 909818392851595302) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 9224173767756588924964) (lf 140204444672243) (lf 140204444672243)) (lf 3539325)))) (node (node (node (node (lf 10268844167) (lf 1116971880478433296) (lf 10268844167) (lf 10268844167)) (node (lf 12685058227) (lf 9298086847040151207976) (lf 12685058227) (lf 12685058227)) (node (lf 1098999269854716114) (lf 141299190431794) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445145505848) (lf 9003056033251550101540) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447000599) (lf 963870381587218467) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107379) (lf 8855401025763917086774) (lf 12685107379) (lf 12685107379)) (node (lf 8191345281055680184474) (lf 9224065668171392303116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 9003056040948131495986) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 6862900443329807499280) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 9371927891819419615318) (lf 1548465) (lf 1548465)) (node (lf 1990885) (lf 945847186716147734) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 1523886) (lf 8043537107742221467678) (lf 1523886) (lf 1523886)) (node (lf 7315628109) (lf 1157533966220705818) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 801725403315453978) (lf 16577896691) (lf 16577896691)) (lf 3178857))) (node (node (node (lf 5033271307) (lf 1116978477548199964) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680279) (lf 9372080991117006307372) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571270) (lf 945866983227408458) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 9224173768856100552742) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673615371) (lf 927853678659469347) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124061) (lf 8043744288718243676218) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 7453286323483111211020) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1126008766681940038) (lf 3178765) (lf 3178765))) (node (node (lf 98967590600869) (lf 9371909838938003128336) (lf 98967590600869) (lf 98967590600869)) (node (lf 5704884229) (lf 17247862817) (lf 5704884229) (lf 5704884229)) (node (lf 1108013067185733798) (lf 1044943972181000214) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473729)) (node (node (lf 12819226791) (lf 7379535385880762466334) (lf 12819226791) (lf 12819226791)) (node (lf 647239) (lf 747687708901818404) (lf 647239) (lf 647239)) (node (lf 1675407239156768852) (lf 945840591391571994) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3441009))) (node (node (node (lf 112160656195725) (lf 1116979577059827742) (lf 112160656195725) (lf 112160656195725)) (node (lf 9076653869361651925158) (lf 9298086850338686091310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 1157559260223012968) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 9002956955159259398182) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 1144027563506122787) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 8855401035659521736776) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 9002920912068589207564) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 1108000964973789266) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 7379409283991684235292) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 141296640294924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 1099005860212703254) (lf 136904835670185) (lf 136904835670185)) (lf 3162443)) (node (node (lf 11879686313) (lf 7896161313535881281566) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 1107975679092113444) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618382004) (lf 7748380198661611896868) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3506553))) (node (node (node (lf 3288473613) (lf 1135001672419213347) (lf 3288473613) (lf 3288473613)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 801717702841516044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 891810590002561074) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 1135026961187029027) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 8855401038958056620110) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1098962979258581014) (lf 1827033) (lf 1827033)) (lf 3309861)) (node (node (lf 11879653543) (lf 9371765730346996776988) (lf 11879653543) (lf 11879653543)) (node (lf 12175256455500821782538) (lf 141302814277654) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523751471) (lf 9002749782979330211866) (lf 8523751471) (lf 8523751471)) (lf 3391835)) (node (node (lf 1089973376620331187) (lf 7379517376979811090472) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 1157552658723962918) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 891802893421166628) (lf 136905775308983) (lf 136905775308983)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 113262784528419) (lf 286725) (lf 286725)) (node (lf 33538661834789) (lf 7600896320263237877800) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970819895490) (lf 1125991177113255974) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204310192311) (lf 8560199067492894195748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147990681) (lf 981880382318559267) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 9371846809433940754486) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 76973061881868) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 8560199075189475590194) (lf 2105473) (lf 2105473))) (node (node (lf 104464343359642) (lf 1144046255204073507) (lf 104464343359642) (lf 104464343359642)) (node (lf 9371806279240076607646) (lf 9150566958536455831630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810641) (lf 891802890870751254) (lf 1810641) (lf 1810641)) (lf 3260711)) (node (node (lf 11879653541) (lf 9150422815860589019164) (lf 11879653541) (lf 11879653541)) (node (lf 981897982156300482) (lf 141303753916438) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 201218144714798) (lf 7453232287984164061210) (lf 201218144714798) (lf 201218144714798)) (lf 3440993))) (node (node (node (lf 13490266247) (lf 1143997876691820568) (lf 13490266247) (lf 13490266247)) (node (lf 12416622757) (lf 8855419032465845207080) (lf 12416622757) (lf 12416622757)) (node (lf 47834326425623) (lf 1157536168196784198) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 1125990074984267812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1252047979033116695) (lf 1135007169977434147) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325107) (lf 9372080996614564446262) (lf 12819325107) (lf 12819325107)) (node (lf 6241869909) (lf 738667311950757900) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 909835983628353606) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 2105529) (lf 9150666044325327929434) (lf 2105529) (lf 2105529)) (node (lf 133056343867586) (lf 1125991174495322134) (lf 133056343867586) (lf 133056343867586)) (lf 3424565)) (node (node (lf 11879686309) (lf 8043564129339985739806) (lf 11879686309) (lf 11879686309)) (node (lf 990906280989769868) (lf 1044923634571608090) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577880275) (lf 891797395863027738) (lf 16577880275) (lf 16577880275)) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 810734797835231262) (lf 24740957921293) (lf 24740957921293)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 1157559258209747018) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067032763) (lf 9002902911963730853926) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10404369013426501156891) (lf 1144026463994478627) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094009373) (lf 9298140900131284402234) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 9224173754562449391628) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 945866979670638666) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 738678858970333196) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 945866977925742614) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 7583703087) (lf 8855274911780210950174) (lf 7583703087) (lf 7583703087)) (node (lf 114363102478534) (lf 801730902282879012) (lf 114363102478534) (lf 114363102478534)) (node (lf 139104933028053) (lf 9003056027753991962650) (lf 139104933028053) (lf 139104933028053)) (lf 3309941))) (node (node (node (lf 3154370577) (lf 927833887449874467) (lf 3154370577) (lf 3154370577)) (node (lf 1515577) (lf 8855419035764380090414) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 135250735710316) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 9076843010646034153510) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361549) (lf 1144030862041055267) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 9298239987019668127816) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 9076842996352382992396) (lf 14967038111) (lf 14967038111)) (lf 3244315)) (node (node (lf 1035927981128999046) (lf 9150296715071022415900) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286983) (lf 141297579147286) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 137447141638166) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342667)) (node (node (lf 16174686353) (lf 9150566932148176764958) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1157562554194542628) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 9224119724561060380708) (lf 69827109511255) (lf 69827109511255)) (lf 3277179)))) (node (node (node (node (lf 1589382) (lf 783705503086960656) (lf 1589382) (lf 1589382)) (node (lf 11363716799950966136882) (lf 7600959370658021179432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820755) (lf 1157533967831318578) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 9224281854147646013476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12080873624) (lf 1144009971319816227) (lf 12080873624) (lf 12080873624)) (node (lf 1531963) (lf 8855364996966898057270) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 9224281861844227407922) (lf 1056881) (lf 1056881))) (node (node (lf 122058542678175) (lf 1144052852273938467) (lf 122058542678175) (lf 122058542678175)) (node (lf 96718788214909369626001440) (lf 9298239990318203011150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 90167201529878) (lf 2105561) (lf 2105561)) (lf 3408169)) (node (node (lf 15637749925) (lf 8855419025868775440412) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 738675009941438490) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 9002758790178584969242) (lf 7584194641) (lf 7584194641)) (lf 3539297))) (node (node (node (lf 13490266265) (lf 878304192388087836) (lf 13490266265) (lf 13490266265)) (node (lf 16443220149) (lf 9371765739143089799212) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 141300532609094) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 7305712385186817523750) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1261056277933719577) (lf 963872580610506787) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16845856947) (lf 9371864826031473524794) (lf 16845856947) (lf 16845856947)) (node (lf 8389369941) (lf 7748380185467472363532) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 945864780647383110) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 8043618164838932889616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9445588753034933305504) (lf 9372081016405773746266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 134155989721252) (lf 1044932977064558614) (lf 134155989721252) (lf 134155989721252)) (lf 3359035)) (node (node (lf 12684992653) (lf 7600869293167915466782) (lf 12684992653) (lf 12684992653)) (node (lf 120960239378572) (lf 1098966830100152346) (lf 120960239378572) (lf 120960239378572)) (node (lf 16309182643) (lf 7748542322750639390746) (lf 16309182643) (lf 16309182643)) (lf 3211631))) (node (node (node (lf 81000834017446539126980612) (lf 918821190502735902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 7600959373956556062766) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 1157552661676752978) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 8560199068592405823526) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 120409073901723) (lf 981897974504865827) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 9371864833728054919240) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 891789699281633292) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9076843030437243453514) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 8043618169236979400728) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179226167279687) (lf 891801246301208588) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835915945) (lf 1107996566926999574) (lf 136904835915945) (lf 136904835915945)) (lf 3342661)) (node (node (lf 3288670225) (lf 7600959365160463040542) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 909817295487451172) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 1125984577426128922) (lf 136905641074869) (lf 136905641074869)) (lf 3252619))) (node (node (node (lf 5301854219) (lf 810742494416699427) (lf 5301854219) (lf 5301854219)) (node (lf 3825639465) (lf 9372062977818008420398) (lf 3825639465) (lf 3825639465)) (node (lf 67626341195859) (lf 1157560360539963508) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609204125884) (lf 1125991174495895590) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12684861581) (lf 1117010363385823267) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 9371900864724097204300) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 747682203089190934) (lf 778329) (lf 778329)) (lf 3391773)) (node (node (lf 57727112241189) (lf 8043555121041219354652) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 141298384551958) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 6125057707475405668378) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)) (node (node (lf 1378131176279400482) (lf 9372026940224896368670) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027399313) (lf 1157533967026012198) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 8560090981101837107236) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3416479)))) (node (node (node (node (lf 1368199) (lf 963849490866135056) (lf 1368199) (lf 1368199)) (node (lf 12416622771) (lf 7896134297435675148328) (lf 12416622771) (lf 12416622771)) (node (lf 134705007206611) (lf 1157540564901183538) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 9076743930354720194596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14228553884) (lf 918834384642424867) (lf 14228553884) (lf 14228553884)) (node (lf 11584834534455804051482) (lf 7896161326730020814902) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138003407855771) (lf 7748326142271943819276) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 9076743938051301589042) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 7526974222785304559632) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 801731996492808214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375405)) (node (node (lf 12483674284) (lf 9372026939125384740892) (lf 12483674284) (lf 12483674284)) (node (lf 7315497035) (lf 801729254693158938) (lf 7315497035) (lf 7315497035)) (node (lf 140753663492272) (lf 7453286331179692605466) (lf 140753663492272) (lf 140753663492272)) (lf 3260771))) (node (node (node (lf 109962438312080) (lf 981870486713819164) (lf 109962438312080) (lf 109962438312080)) (node (lf 31339772796967) (lf 9371909854331165917228) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068499) (lf 1157560357452955718) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 801732000385220646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 1144016568389681187) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 9298086856935755857978) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 9076545758776975998988) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 8855364976076177129488) (lf 125905692598437) (lf 125905692598437)) (node (lf 5704884297) (lf 9372081032898448162936) (lf 5704884297) (lf 5704884297)) (node (lf 16577781959) (lf 1125997771565187094) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 1433647) (lf 7896026205547059920926) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1125988427864424474) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867061) (lf 9076707896060143026202) (lf 68727597867061) (lf 68727597867061)) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 981871586225446942) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968418983) (lf 8043708253324154880046) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 1126015366369067090) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9224281855247157641254) (lf 2072701) (lf 2072701))) (node (node (lf 119859250954395) (lf 1117005965339246627) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685058205) (lf 9298086864632337252424) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 7748542315054057996300) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 1044950569519480914) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 1157552656979132428) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 1108000964973576214) (lf 136905372803273) (lf 136905372803273)) (lf 3260743)) (node (node (lf 11879702697) (lf 8855364983772758523934) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 141298250907684) (lf 5436448785) (lf 5436448785)) (node (lf 134705544077493) (lf 6567788577942053109796) (lf 134705544077493) (lf 134705544077493)) (lf 3424633))) (node (node (node (lf 1216014783430656010) (lf 981879282806915107) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 8120639529) (lf 9371864822732938641460) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 693631310174011404) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 7453376416366379712562) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080595991) (lf 1080983764853276707) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 9372062994310682837068) (lf 12819325087) (lf 12819325087)) (node (lf 729121) (lf 945840589646282774) (lf 729121) (lf 729121)) (lf 3178789)) (node (node (lf 101716168335525) (lf 6863008536317934354460) (lf 101716168335525) (lf 101716168335525)) (node (lf 50032947060747) (lf 115454224113686) (lf 50032947060747) (lf 50032947060747)) (node (lf 1639371844329504812) (lf 7748371185964799000602) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424597)) (node (node (lf 133603213615283) (lf 8855220874082240544808) (lf 133603213615283) (lf 133603213615283)) (node (lf 185823237144659) (lf 1157536166049300518) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538391) (lf 7453376408669798318116) (lf 136905775538391) (lf 136905775538391)) (lf 3359103)))) (node (node (node (node (lf 11342585991) (lf 1134986279256350736) (lf 11342585991) (lf 11342585991)) (node (lf 134702859460787) (lf 9371873823335123632168) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 1157559256599134258) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 9076843009546522525732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447049751) (lf 963877534855512118) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 9371909859828724056118) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 6125057699778824273932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1098976173398786098) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 7379409277394614468624) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9150666042126304673878) (lf 1548449) (lf 1548449)) (node (lf 1876163) (lf 1044926379994693654) (lf 1876163) (lf 1876163)) (lf 3277107)) (node (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 909815645750247450) (lf 7315496973) (lf 7315496973)) (node (lf 16846332147) (lf 9076599809669085937690) (lf 16846332147) (lf 16846332147)) (lf 3211625))) (node (node (node (lf 221195) (lf 1134992876326117404) (lf 221195) (lf 221195)) (node (lf 30239992635415) (lf 7600869301964008489006) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176198) (lf 1157540566511796298) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936701104186) (lf 7453376409769309945894) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 50029859659787) (lf 963882476215304227) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107771) (lf 9298122885732774887482) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 7748434228663000907788) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 9076897071433748742214) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631073957) (lf 9372026932528314974224) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521466952) (lf 141303619682337) (lf 178126521466952) (lf 178126521466952)) (node (lf 1908841) (lf 108858899480598) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 104465417232550) (lf 7527109338470707314718) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858300615) (lf 747687706754334756) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768820) (lf 9002956948562189631514) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3457393))) (node (node (node (lf 112161729937549) (lf 1134993975837745182) (lf 112161729937549) (lf 112161729937549)) (node (lf 1107989974287311026) (lf 9371873826633658515502) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384921) (lf 1157560359734657128) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366077) (lf 9076743931454231822374) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478020867438799962124) (lf 1144027568137027662) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091037) (lf 9150548940839411433544) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 9076707888363561631756) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 1099005860212736104) (lf 3473689) (lf 3473689))) (node (node (lf 127005338427527) (lf 7822131141761518780444) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 1098966829160628236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1108013059601661974) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195211)) (node (node (lf 11879686289) (lf 8043735266125826129950) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 1157560355171254308) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 8560036937906308562980) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3539321))) (node (node (node (lf 10035389090458612408332) (lf 1144008871808172067) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 8043618185729653817398) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 891789696731103244) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619838) (lf 9002902918560800620594) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4228112407) (lf 1144034160575987747) (lf 4228112407) (lf 4228112407)) (node (lf 17114325175) (lf 9150548944137946316878) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 1107970178647539734) (lf 1827025) (lf 1827025)) (lf 3326245)) (node (node (lf 128104984289447) (lf 7822257242551085383708) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486230763086635018) (lf 10805411862) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7583948847) (lf 9076536759274302636058) (lf 7583948847) (lf 7583948847)) (lf 3490139)) (node (node (lf 133053122248883) (lf 8855256902879259574312) (lf 133053122248883) (lf 133053122248883)) (node (lf 133605361377491) (lf 141298385125414) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 9002902910864219226148) (lf 140204310421719) (lf 140204310421719)) (lf 107212047671312))))) (node (node (node (node (node (lf 286731) (lf 119859854393379) (lf 286731) (lf 286731)) (node (lf 64324987412517) (lf 8043618178033072422952) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 1157562554328760358) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9372063017957968363734) (lf 909817291930681380) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295474329) (lf 1080959575597105187) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 7896125297933001785398) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 1098955282677153804) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 909824988512075826) (lf 1056895) (lf 1056895))) (node (node (lf 122056529404058) (lf 1144046259834699888) (lf 122056529404058) (lf 122056529404058)) (node (lf 516153) (lf 9298140911126400680014) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 909817289648668694) (lf 2105565) (lf 2105565)) (lf 3309863)) (node (node (lf 128104984289445) (lf 9297996768450533867548) (lf 128104984289445) (lf 128104984289445)) (node (lf 113263389532354) (lf 137449758998550) (lf 113263389532354) (lf 113263389532354)) (node (lf 201219084238894) (lf 7748380193164053757978) (lf 201219084238894) (lf 201219084238894)) (lf 3473761))) (node (node (node (lf 11342651537) (lf 711654505380560924) (lf 11342651537) (lf 11342651537)) (node (lf 134702591025317) (lf 9298239969427482083368) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 945864784204152902) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238713) (lf 9076897052742051069988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 1144014369366392867) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 8043681238323460374586) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 6567788564747913576460) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 9002920943954426413126) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 7896026197850478526480) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 9298239996915272777818) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 891810587452260374) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 11879686285) (lf 8855220868584682405918) (lf 11879686285) (lf 11879686285)) (node (lf 114362968260748) (lf 1157552657918656538) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577880243) (lf 9002902905366661087258) (lf 16577880243) (lf 16577880243)) (lf 3309933))) (node (node (node (lf 42333143965709) (lf 819741997224189982) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 8043618181331607306286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1157560357721391178) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 9076689888258703278118) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10404369013426366930954) (lf 1144026468625399884) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107757) (lf 9371927876426256826426) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 7453376395475658784780) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 9076743951245441122378) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 6862900447727854010392) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1157515273583230988) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098120) (lf 1044946171204288534) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3227973)) (node (node (lf 3288703017) (lf 9150422816960100646942) (lf 3288703017) (lf 3288703017)) (node (lf 122059751022794) (lf 1157522971775352868) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104933028021) (lf 9076843004048964386842) (lf 139104933028021) (lf 139104933028021)) (lf 3342709))) (node (node (node (lf 5301854225) (lf 963862685005709347) (lf 5301854225) (lf 5301854225)) (node (lf 3825655861) (lf 9371927869829187059758) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 141303753916524) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 9224416963235979001894) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684861595) (lf 981902372551442467) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 9372026963314640552008) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 1098955282677858316) (lf 17114587343) (lf 17114587343)) (lf 3277083)) (node (node (lf 1035927981531652230) (lf 9297870667660967264284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028807) (lf 90170758299670) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 1108019656671526934) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162451)) (node (node (lf 1466419) (lf 9298140884738121613342) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 801732003941990438) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 7305712384087305895972) (lf 69827109511223) (lf 69827109511223)) (lf 3309947)))) (node (node (node (node (lf 2483134469) (lf 810727101253836816) (lf 2483134469) (lf 2483134469)) (node (lf 11363716797751741530148) (lf 7896107275837910876200) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7852433491) (lf 909824992068845618) (lf 7852433491) (lf 7852433491)) (node (lf 9372063017957162926262) (lf 8560235096289913225252) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14228357272) (lf 918833285130780707) (lf 14228357272) (lf 14228357272)) (node (lf 33539064487963) (lf 9150512902146787754038) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356763) (lf 6567734521552385032204) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 8560235103986494619698) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 1144052856904466556) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9372026966613175435342) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 1098968476816801814) (lf 1777825) (lf 1777825)) (lf 3424553)) (node (node (lf 15637815465) (lf 9150566931048665137180) (lf 15637815465) (lf 15637815465)) (node (lf 5436448843) (lf 1157515274522755098) (lf 5436448843) (lf 5436448843)) (node (lf 111225898279994892218925104) (lf 9076545766473557393434) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3162467))) (node (node (node (lf 92369178460294) (lf 918820090991108124) (lf 92369178460294) (lf 92369178460294)) (node (lf 16443154597) (lf 8043618180232095678508) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415315) (lf 1098987171535028294) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 7453286337776762372134) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1515673) (lf 981886979388424227) (lf 1515673) (lf 1515673)) (node (lf 138001260109979) (lf 7896134307331279798330) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 8560036924712169029644) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9076743949046417866822) (lf 3416479) (lf 3416479))) (node (node (lf 10773132748219717271556) (lf 7600959357463881646096) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 97863783038998) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 97318390243469) (lf 8043591150937750011934) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1157559254988521498) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 8560199061995336056858) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244399))) (node (node (node (lf 81000834017453136196747268) (lf 927828389891694622) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 141301337915474) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 909818391442309158) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102265185861787) (lf 981897981551394894) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107357) (lf 8043708267617806041160) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 9002902897670079692812) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 1098989367538319434) (lf 3211543) (lf 3211543))) (node (node (lf 1324087980348203042) (lf 9371864807339775852568) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167328839) (lf 909815644810723340) (lf 179226167328839) (lf 179226167328839)) (node (lf 128108608430249) (lf 1126010965704917014) (lf 128108608430249) (lf 128108608430249)) (lf 3162439)) (node (node (lf 7583703081) (lf 8043681222930297585694) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 1157536165915082788) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461525) (lf 9076897047244492931098) (lf 139104664461525) (lf 139104664461525)) (lf 3277175))) (node (node (node (lf 5301985291) (lf 918828887084204067) (lf 5301985291) (lf 5301985291)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 1157562559563251828) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 9076897053841562697766) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 1135024762163740707) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 9371909871923351961676) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 801725399422943254) (lf 761945) (lf 761945)) (lf 3440925)) (node (node (lf 10920724719606218145828) (lf 6862972507520915324956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1044953874766045382) (lf 141299189956630) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 68726792233005) (lf 6567779565245240213530) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)) (node (node (lf 1378133375302656034) (lf 9372080983420424912926) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948497) (lf 909818389160312865) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 801730900873592868) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3441021)))) (node (node (node (node (lf 1630343) (lf 981863889644052496) (lf 1630343) (lf 1630343)) (node (lf 134702591025331) (lf 8855364989270316662824) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832804051) (lf 1044932980890206258) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393817) (lf 9224317882944665042980) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 30238650343447) (lf 927841584031383587) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751533025091634) (lf 9371900852629469298742) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003407790235) (lf 693631315676971020) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 9224317890641246437426) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 8855419057754612645974) (lf 2105535) (lf 2105535)) (node (lf 2900002) (lf 891803990382395414) (lf 2900002) (lf 2900002)) (lf 3391789)) (node (node (lf 1425580) (lf 9372080982320913285148) (lf 1425580) (lf 1425580)) (node (lf 5167996941) (lf 1157522971104264218) (lf 5167996941) (lf 5167996941)) (node (lf 140753663295664) (lf 7748434236359582302234) (lf 140753663295664) (lf 140753663295664)) (lf 3309923))) (node (node (node (lf 106507) (lf 981891931620196380) (lf 106507) (lf 106507)) (node (lf 31339772796951) (lf 9372026947921477763116) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 1126008769299300422) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 9002812839971183280166) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 981894683016511560) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 9371873833230728282170) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 9224119711366920847372) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 1098987168515063878) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 9150512881256066826256) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167980549) (lf 88521021857818) (lf 5167980549) (lf 5167980549)) (node (lf 16577781927) (lf 909835981346619414) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 385063) (lf 8043600158137004769310) (lf 385063) (lf 385063)) (node (lf 5302214727) (lf 1157562553523453978) (lf 5302214727) (lf 5302214727)) (node (lf 66528305913909) (lf 9224281848650087874586) (lf 66528305913909) (lf 66528305913909)) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 981891931754414110) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 8855364992568851546158) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 1157562557281550418) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 8560235097389424853030) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119859250970779) (lf 1135020364117164067) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091061) (lf 9371873840927309676616) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 8560199054298754662412) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 9003056058540317540434) (lf 3326231) (lf 3326231))) (node (node (lf 127004935774343) (lf 6715326497336932417564) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023109831) (lf 76973061971980) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 1126015363751493654) (lf 136905372803241) (lf 136905372803241)) (lf 3293511)) (node (node (lf 11879702673) (lf 9150512888952648220702) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1098968479837356068) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513108) (lf 7305658340891777351716) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3449251))) (node (node (node (lf 1216014783430770698) (lf 1080958476085461027) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 8120639513) (lf 9298086853637220974644) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 738667307118805004) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889951) (lf 7748524321546269409330) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52228882915351) (lf 1080983770423492698) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 9372081008709192351820) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1044919782924828694) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195173)) (node (node (lf 11342766245) (lf 7896026204447548293148) (lf 11342766245) (lf 11342766245)) (node (lf 50033081278475) (lf 141301337702422) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441399271468) (lf 8560027925209495666714) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490135)) (node (node (lf 133603213631667) (lf 9150368779262130241576) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823505580115) (lf 1157540564095877158) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 7748524313849688014884) (lf 140204444672215) (lf 140204444672215)) (lf 3383707)))) (node (node (node (node (lf 13490069639) (lf 1143993478645309456) (lf 13490069639) (lf 13490069639)) (node (lf 12148170917) (lf 8855401018067335692328) (lf 12148170917) (lf 12148170917)) (node (lf 48934106587159) (lf 1157560356110778418) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 9224416962136467374116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252030385236410391) (lf 981884780365135907) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001394393267) (lf 9150666024534118629430) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 6567779557548658819084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 9224480020227832070194) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 7895918111459421437968) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9372026971011221946454) (lf 2105533) (lf 2105533)) (node (lf 1990887) (lf 91266713174038) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 59926672416781) (lf 8043555122140730982430) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 1157536165243994138) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 7453376403172240179226) (lf 16443662547) (lf 16443662547)) (lf 3228009))) (node (node (node (lf 614411) (lf 1144000075715076124) (lf 614411) (lf 614411)) (node (lf 65424633258023) (lf 7600878309163263246382) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101266) (lf 1157552661139882058) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445753914) (lf 7748524314949199642662) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 50031738740763) (lf 1080976068271767587) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 9371909862027747311674) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 8560090967907697573900) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 9224471024023693590598) (lf 3326221) (lf 3326221))) (node (node (lf 125355869667493) (lf 9372080975723843518480) (lf 125355869667493) (lf 125355869667493)) (node (lf 178125984563204) (lf 88520081457164) (lf 178125984563204) (lf 178125984563204)) (node (lf 66528037642313) (lf 1098987168514752534) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 1450033) (lf 7822257243650597011486) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1157516374705487908) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 9076743924857162055706) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3482023))) (node (node (node (lf 918828892453732493) (lf 1144001175226703902) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107986675685277862) (lf 8855401021365870575662) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564368585) (lf 1126027460996972648) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 9224317884044176670758) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020239958042) (lf 981901273039798307) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564735) (lf 9298122893429356281928) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 8560235083095773691916) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 1108013059601694824) (lf 3490073) (lf 3490073))) (node (node (lf 819750800968704134) (lf 7895918118056491204636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466157489704943750) (lf 1157559254048997388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 1126027458379579414) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244363)) (node (node (lf 16174686381) (lf 8043744273325080887326) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 1125990074983677985) (lf 14027448521) (lf 14027448521)) (node (lf 9298262528114529304756) (lf 747687705345048612) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3187075))) (node (node (node (lf 11879456909) (lf 918829986595848227) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 7896107283534492270646) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 909804095509020684) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 9076689894855773044786) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431767) (lf 1144034165206794330) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819226783) (lf 9298122896727891165262) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 1125984577425457174) (lf 2105567) (lf 2105567)) (lf 3162407)) (node (node (lf 12416524455) (lf 7896044218846057807900) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360156401674) (lf 17247862806) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8523472943) (lf 9224110711864247484442) (lf 8523472943) (lf 8523472943)) (lf 3318163)) (node (node (lf 133053390684339) (lf 9150404808059149271080) (lf 133053390684339) (lf 133053390684339)) (node (lf 8929206034056162730178) (lf 1157559255793827878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135805995245751) (lf 9076689887159191650340) (lf 135805995245751) (lf 135805995245751)) (lf 107212852977692))))) (node (node (node (node (node (lf 141839281766404) (lf 711647908310794256) (lf 141839281766404) (lf 141839281766404)) (node (lf 11363464596172608782372) (lf 8855274917277769089064) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1744981) (lf 891810587452260385) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 9002920925262728740900) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295670937) (lf 1080971124630487086) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 9371864823832450269238) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 1107962482066112524) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 9002920932959310135346) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609754) (lf 1135043453861691427) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499769) (lf 9371927887421373104206) (lf 499769) (lf 499769)) (node (lf 1810593) (lf 945846087204503574) (lf 1810593) (lf 1810593)) (lf 3326247)) (node (node (lf 12416524453) (lf 9371783744745506291740) (lf 12416524453) (lf 12416524453)) (node (lf 119860459299010) (lf 141304022384662) (lf 119860459299010) (lf 119860459299010)) (node (lf 1974385) (lf 8560036932408750424090) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 13490135185) (lf 878288799225069596) (lf 13490135185) (lf 13490135185)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 1157540566243360838) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 9224471005331995918372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573028833030774806) (lf 1144021519950659638) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845889723) (lf 8855337977568157040698) (lf 16845889723) (lf 16845889723)) (node (lf 8389369947) (lf 7305658327697637818380) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 9076707920249398837318) (lf 3318163) (lf 3318163))) (node (node (lf 29139809902597) (lf 9371765723749927010320) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105521) (lf 9372026973210245202010) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 909824986230177814) (lf 15638241445) (lf 15638241445)) (lf 3408183)) (node (node (lf 12684992677) (lf 9371729702649489375262) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989769868) (lf 88521021685786) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846315731) (lf 9076689881661633511450) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 42334217707533) (lf 837756396002107422) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 1126010968322555978) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 9224263840848648126502) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10404369013426501148682) (lf 963883575726948387) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107741) (lf 9150666026733141884986) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 7748524300655548481548) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 9224317903835385970762) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012546469922) (lf 8043492068447412797464) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468220762757857351) (lf 747686058225090572) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 111057922768918) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260741)) (node (node (lf 3288702993) (lf 9297996769550045495326) (lf 3288702993) (lf 3288702993)) (node (lf 122059751022790) (lf 891802896977936420) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905641205973) (lf 1098962979259252762) (lf 136905641205973) (lf 136905641205973)) (lf 3211639))) (node (node (node (lf 5301985297) (lf 981877083783626787) (lf 5301985297) (lf 5301985297)) (node (lf 3825655849) (lf 9150666020136072118318) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 137449758998636) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1098969576329019430) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345243) (lf 981902379597906006) (lf 14832345243) (lf 14832345243)) (node (lf 4228309023) (lf 9372062992111659581512) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 1107962482066817036) (lf 14966972575) (lf 14966972575)) (lf 3293467)) (node (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 90168610816022) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 1126034055449444374) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 32439284441139) (lf 9371927861033094037534) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 1157522971909570598) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 7453286336677250744356) (lf 66528440148023) (lf 66528440148023)) (lf 3342715)))) (node (node (node (node (lf 106501) (lf 918813493921341456) (lf 106501) (lf 106501)) (node (lf 11363716799950966136868) (lf 9371846801737359360040) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230546) (lf 1157536166854606898) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372058511608756486326) (lf 945846088949710884) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 116560313417880) (lf 963869282075574307) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624059232307) (lf 9298086854736732602422) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407855819) (lf 7305604284502109274124) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 945853785531105330) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 5829873768000938803216) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9372062995410194464846) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 1107975676205760534) (lf 2105553) (lf 2105553)) (lf 3457321)) (node (node (lf 8560118009301034123428) (lf 9298140883638609985564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928820162635) (lf 747686059164614682) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789224625) (lf 9224119719063502241818) (lf 132506789224625) (lf 132506789224625)) (lf 3195235))) (node (node (node (lf 109962438246534) (lf 927827290380066844) (lf 109962438246534) (lf 109962438246534)) (node (lf 9002857885867424759972) (lf 9371864818334892130348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1157559257941311558) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 7748434242956652068902) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1777817) (lf 1080966172666970147) (lf 1777817) (lf 1777817)) (node (lf 16845856923) (lf 8043708259921224646714) (lf 16845856923) (lf 16845856923)) (node (lf 8389369933) (lf 747674511205515276) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9224317901636362715206) (lf 3449251) (lf 3449251))) (node (node (lf 10773132750418740527108) (lf 9371864802941729341456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 9372063014101892137072) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1098976173398310934) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 103915460010125) (lf 6863008537417445982238) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1107974029354909722) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 909811794372542490) (lf 2007157) (lf 2007157)) (lf 3260783))) (node (node (node (lf 95118293082253) (lf 954849988058570782) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841255) (lf 9150485876150976970798) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 1157559258746617938) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 9002920926362240368678) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 119857371906203) (lf 1080977167783411747) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091067) (lf 8855365006862502707272) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 9076689873965052117004) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 1126010965705195594) (lf 3227927) (lf 3227927))) (node (node (lf 100617059377319) (lf 9372026936926361485336) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 945844441829752844) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 1044950569250865174) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 7583703057) (lf 9371864810638310735902) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 945846092506480676) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 9224470999834437779482) (lf 139104664461493) (lf 139104664461493)) (lf 3309943))) (node (node (node (lf 5301985311) (lf 927836086473162787) (lf 5301985311) (lf 5301985311)) (node (lf 8120639541) (lf 9371765743541136310324) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 1126035157578367094) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833463) (lf 9224471006431507546150) (lf 8523833463) (lf 8523833463))) (node (node (lf 8117414157133615939724) (lf 1144031961552699427) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 891797393312530454) (lf 761937) (lf 761937)) (lf 3490077)) (node (node (lf 10920940896786848227366) (lf 7600842270470639566876) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1663051) (lf 141300532297750) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868428) (lf 7305649328194964455450) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342675)) (node (node (lf 1378133375436873762) (lf 7379481348182792060968) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1728595) (lf 909818394999078950) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 9076599815166644076580) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506557)))) (node (node (node (node (lf 13356032135) (lf 1080943082922598416) (lf 13356032135) (lf 13356032135)) (node (lf 103915996995749) (lf 9150512894450206359592) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443416787) (lf 1157552659529269298) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 1044925280752042020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 954863182198259747) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 8043744286519220420662) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 9002704739286475030540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 1044932977333436466) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 6198817656675055681552) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 9298140915524447191126) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 909818389160312854) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 1523884) (lf 6862945487022662680606) (lf 1523884) (lf 1523884)) (node (lf 59928551710733) (lf 891801247240732698) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011328954544) (lf 8560090975604278968346) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342691))) (node (node (node (lf 1812045835) (lf 1080949679992365084) (lf 1812045835) (lf 1812045835)) (node (lf 34638307680295) (lf 9372062976718496792620) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 1157562556476244038) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 9076599816266155704358) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 1144024264971190307) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 8043735281518988918842) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 7305712370893166362636) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 1107994367904022598) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 9371873810140984098832) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704851461) (lf 141302814277665) (lf 5704851461) (lf 5704851461)) (node (lf 15503777959) (lf 945864778902454294) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 11879702695) (lf 9371765731446508404766) (lf 11879702695) (lf 11879702695)) (node (lf 647243) (lf 747687700647411745) (lf 647243) (lf 647243)) (node (lf 68727329169461) (lf 8560235090792355086362) (lf 68727329169461) (lf 68727329169461)) (lf 3408241))) (node (node (node (lf 94568470151309) (lf 1080950779503992862) (lf 94568470151309) (lf 94568470151309)) (node (lf 855785096552530086) (lf 9150512897748741242926) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384969) (lf 141302814310504) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019261) (lf 945847188461338662) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8043744296414825070664) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 909804097791148044) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 1098993765584830546) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 6862900449926877265948) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 88520082161676) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789159081) (lf 127550597431318) (lf 132506789159081) (lf 132506789159081)) (lf 3342663)) (node (node (lf 16174686383) (lf 9371873817837565493278) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157559255659610148) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513076) (lf 7453232293481722200100) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3473785))) (node (node (node (lf 1187857) (lf 1116987273641295907) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 104575551798932480008470554) (lf 747674506507763724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578889919) (lf 8560181060790966075442) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 4228112411) (lf 1117012562409111587) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 8043744299713359953998) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 84669643309078) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 128104447402149) (lf 8043600157037493141532) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627659) (lf 127554154201110) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523751503) (lf 738675008532152346) (lf 8523751503) (lf 8523751503)) (lf 3539287)) (node (node (lf 102266796671155) (lf 9371729708147047514152) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505596499) (lf 1044926383820439590) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 8560181053094384680996) (lf 140204444672183) (lf 140204444672183)) (lf 3506559)))) (node (node (node (node (lf 11342651527) (lf 981868287690563608) (lf 11342651527) (lf 11342651527)) (node (lf 134702322573477) (lf 9150548923247225389096) (lf 134702322573477) (lf 134702322573477)) (node (lf 52232641470487) (lf 1157562555134066738) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456441) (lf 1098968476817391652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1252047977422454807) (lf 1080963973643681827) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 9372026953419035902006) (lf 12685107355) (lf 12685107355)) (node (lf 9224362949183415074970) (lf 7305649320498383061004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 7748542346939895201862) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 8043492064049366286352) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 9372062999808240975958) (lf 1515697) (lf 1515697)) (node (lf 1892547) (lf 1098969576328445974) (lf 1892547) (lf 1892547)) (lf 3326259)) (node (node (lf 59926403915789) (lf 6862972508620426952734) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 945844442769276954) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 7748524308352129875994) (lf 16443662515) (lf 16443662515)) (lf 3178861))) (node (node (node (lf 5033385995) (lf 774706000279396382) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258007) (lf 7896026214343152943150) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108004270019068102) (lf 111061479817290) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702428837122097210) (lf 8560181054193896308774) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738707979) (lf 1117004865827602467) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074909) (lf 8855419042361449857082) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 801717706734059532) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 9224480031222948347974) (lf 3211535) (lf 3211535))) (node (node (lf 125356406538405) (lf 5829873772398985314328) (lf 125356406538405) (lf 125356406538405)) (node (lf 178126521434116) (lf 141296639590412) (lf 178126521434116) (lf 178126521434116)) (node (lf 66528037642281) (lf 1107994367903711254) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 3288719401) (lf 7896044219945569435678) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728646) (lf 801730896981164065) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675407238955171892) (lf 9224317877447106904090) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3178869))) (node (node (node (lf 112161730035853) (lf 837761893560287267) (lf 112161730035853) (lf 112161730035853)) (node (lf 1107989974287311014) (lf 9150548926545760272430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 1157562558757945448) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 1044926380263669798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1117009263874179107) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 9371909869724328706120) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 945832894810177548) (lf 14967038159) (lf 14967038159)) (lf 3522841)) (node (node (lf 1035927981531660455) (lf 8043492070646436053020) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 1125988426924900364) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 134148204101654) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260747)) (node (node (lf 11879653521) (lf 9371909846634584522782) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1125990077601628196) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 9002758795676143108132) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3219847))) (node (node (node (lf 14026940557) (lf 927837185984806947) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 8855337975369133785142) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 945832893064855564) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118423230) (lf 9224263847445717893170) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798358) (lf 1117024657037197347) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 9371909873022863589454) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 747687700647411734) (lf 1826977) (lf 1826977)) (lf 3211559)) (node (node (lf 128105521160359) (lf 8043618171436002656284) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486237360290619402) (lf 134151224066070) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 201219084517454) (lf 6567788572444494970906) (lf 201219084517454) (lf 201219084517454)) (lf 3375457)) (node (node (lf 133053390700723) (lf 9371765736944066543656) (lf 133053390700723) (lf 133053390700723)) (node (lf 981902380739748034) (lf 1107976778603741222) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204310323415) (lf 9224263839749136498724) (lf 140204310323415) (lf 140204310323415)) (lf 107212987195422))))))
set_option maxRecDepth 524288 in
private def p34192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fae1858fe98e421fac39a446388c618b27f3c2ef05e23f2e00b8fca9fcb031c3b486e38f961b8a7f1c1b903313f862ac862e968b2d145a1832a9fbf0bbc0cc4be397be2f8c1954fdd81c2083c37687d50e453f6e2d085229fb3166c2914fd782620b441174fd585a207641954103822e040a7e9c6ef06161acc39d4fd1898219aa7e7c01700153f361118173027d3f2e29b81649f9308740fe4fc7843a022a7e2c5a90a453f0e08b82f302053efe32a8fbe8ebb1d7437f4fc18d461da27dfc001018e18fc373877d0fc93ef603a8fbb9f661d427dcceed0eb53ede1638fac9f6b1c047d9c7cb0d813ec619783889f5f0aac0cc4fad8d0e12c418580e10e6a3eae3f586ea9f531da47d3c7cb0fc13e960d480569f4714a42914fa18b4a148a7cfc76d0b7e1a9c3e1479f8fba1e7a7cec6970f3e15ba7cdc22d02813e667a881489f2f1e3c28a4f958e061b463d886d0941311cc7b94a078a1e0ca419380530101280634986911412280429e8a069dbf168c76f4f799ef20d227c9c77d0ea93c86790837e8d3b1a7400346fd9e621bf27c8cf1f0dc53dd634986911ee93e3e00386a58d4e1a927c6c37f1f173c141a446ab8d561c1a7c4c7071f0f0d347c2c6ab0ead3e0e34d874f06993e0607980c700ea1b8435fc7df0d7d3dfe1da8f149e8304847a0814c9efb108c5c14f7b82421a4c348855b0aba0d7c0b3834902923de63aa877d0e093dde2128b6e953b1a4c34885410a862a727bac5410a862c6a7b9c4211ee30d347b7c3f71e8f1d3c3aec7df0ecd1a8e3e5875c83d30484347868d03d21934324859b0b42169c2d48f4718363074609840d0d4614527b6c0371ecb0d043c9c7410d2e1a5634a80068d471e4c351876b1eca0fca7a3c28b1e8d3dae0d481409ed300440974f0b82423c2a77fc24116d90e5e08389b683d31a3c3468467072e07a477f85190c960aac7b446fb8d561bea7b4c5190242304c7b485250a52305c5e2801102d61a4434785150f1a1e4c34b86a30de61dac09683f50402101c2ec4f69982604847b44eff9dfe07a428284fd072e126419784670242148c2cd85a918263da660d8f67881a3d727b2c42516d93d8e2d48f5b8556192a77fc68f0d1a147432582ab03d20e5c233812118263bfc7a2cf5b07ed3bfe0a1851d1826106c348868d06460c5412b8b6d0c12109460e4647800e3bfc09745b582ce04f20f4c39708ce1a3c34686470a3a192c14585b514d2313c7a285170a3a1a3c34885d7040207a2545c57d0af22a2a534c51d0a2e0484348868f1ec60fdc1fa841b080e17547b28a6903dd3d2e0908f4a9ecb1a443468231047a18246354f638a3a145c09086910d1e1db4353871d03de07b411d82010bae2e027b0c5b30b6207b47afcf4d07e93d263be876c8b6b0a2c7a485b514d31c6c35187931df916d618a828b08ce050c09086930d221a3c346832703da3d7c2da8b2d166615e40dd8a688b6b16d47ae4f5b9eb614527afc5b71ebb14541fa8f5b8f263d663d8876a9e932ea47a2c23b16e9191e7a485a10c8e3d127abc1bb03313d5634986910d1a2a8454e857715193d167a281211ea714543c7869b03321bfc0d9814c9ea3145437f87df0f1d3d26347868d0c960a2c7a44f4f87ee07bc7a6c76d0efa1c727a5c1b502993d260f281430d221a34191831504ae181c7a3cf4517530484793439782860484347868d0b4e123c325828b05560e5c76f8ba91e4e3d1611e8bcc9e8705ac0a54f39824208f4793c5151e4e07ba76fc6910d1a0c8c18a82570c0d0e5e347868d0b4e192c24782ab072e2ea660c8b95181e00fc2338121171b0e4c78643978b4e123c347868d0c96050c2338ba905162e3479c81211dbe08ec1cb4edf9dbe08042d3848f0d1e1a34325846717520a2c5c68517024204fc0b3814b1e831bfc34d871903dd3b7e2d3848f0d1e1a3432584671752050c1458b8d1e723d021cbc48f08ce3b7c1cb803f16e13d06145812103d208ec1cb803d16e10e5e5b88b3f072e3c320f4c1b503d13cfe09f801f011507a609081e9029a3cce7768718979b08ec5c14b8d8a2e04847958b8d1e662f346358f0b847a07ba5e6cc4302861a4c28784fd064e0c8c299852d077e30bc0c78f0b18b20ecc2c48a14971b2e3479a8bcc9e7b1a8c79dc7930a292e3628a87930d461c6c1c98f2f1e1a00fc5c64ba99752310279bc7171e631f743794ba98516050c0908ba91e623cdc79c839516b13ce61938315035206ec0ca4f378a2e2f4c7958c611e6b3cbc799cf270a292ea601f8ba89e6304847864f2f840a07b235cc7dd0d713cb6777875c9e571a4434784170ba93ca60f68f278f263c963d8871a9e470df4790c0070eba3c7e3e5869c9e3b17a45354f1b8bd23c662f38b0e9e2f1a44347821f0bad3c56784837e9e270dfc788c77d0ec13c3e1c9837c9e1b3c241be4f0b97ae05ac62c4f098d3e1d72783c34d1e0b3bdc3ad4f038eb229963ee874094c71a4c3468a6314ca15dc1bf4f018442175a77fc6f30fba1a5277ec1210a293bee28a834d1df31e3c77bc7df0e9d1a7e34f8ef58f22145251dc6910d1e28ec52b85b314b13bce583857916013bc621d86049ddf1f2c3c84eed8fbe1bfa775c3b306993ba6090814c9dcf1a44347868d0c1218140f885170bad3b9629a86069dc7048c0f44ee1824607aa76fc49316c5) (ReplayFast.packedGroup 6 0x1e3434b874106750826346868f15ea1a44579826f058216cc10086570a4e0494341892704121c8435687d10c36113c565813f0a9a1daa493c6570d221a34579868f15ea16cc3b588a783ca0c8c18a85310a5a2ff463582590f7708f407e476b8d22195c29386930316157232bc6910d1a2bcc3478af50d262bc462b8569145e195c294813718b21c6e2d98a728caf1a343478af518ae230c3488af30cae31642d986550b62317c3dd85a70b5216846258c1718b63cf438d876b03d6179c1f947bb8d1e1a34325828b055614547948c168caf1a3c348865720651ee63c685148caf16bc346868f15ea315c5a981250d222bcc2cd859d18be08b432b8a730386101c1378c4b0d06003c1a0820f0e821c8434b86ad0eca1f441f984470c351ede28a8f2d06f51ce681b812a8d8b02244c445df8d221a34579868f15ea16cc2d88a7315d602240438989129a044425882c701c2114c13a85d981561bac3f586d68acb1ac43dd4563955618dc577406181ae066c2b4804300c22d621e6c6930d221a3c3468b33165e28dc2b3805315e50e5e2b285170ac5070e2ef85190bb103f634986910d1e1a343418aa3153e2a841e68a8307aa113c29e87b71292044c13a80fd145607242b483970b1903f634680fd150e1a343498a9f0d1e2a8c2b3869115420f34541853d18ae1edc4a48275089e0f543418327062a1b142c681c3039a290c4ff818103751b160898397872e1ee207ec68d0d222a843db894904ea044c1e68a83089e1a4c54f83d5114e010402a805312f2249c0e78a910d8a1b1c36486ad0d5e1ac437586d90e721e1407e80a8914f143c28283aa8f6f229c3468693153e1a4455083cd150614f4227868f15461a0c193831d0f6e2a54043808514de25e4160826f0c3626dc3e881b10d5a04948004a95914e1a343488aa10d1e2a5455147b78f6e229c3468693153e1a44550868f154628ac2b48c61152b16cc54a47b7914e1a343498a9f0d222a841e68a830a7a0f543478aa30d0616bc82285250ab614742eb903b145607242b482c50b1a1edc35687e90cc612c40448978a077411429286910d1e1a4c1e6855b0a3a175c2b285af114e1a34193831d026206c481d80410d1a1a4c54f869115420f34541853d089e0f5434182750c361f4c35789b702261b1c4bc804f124e073c03d49b780821a343498a9f0d222a841e68a830a7a113c3478aa30d0641044db8567124e014c54350458b5e229c3468693153e1a4455083cd150614f4227868f1546143c2828c570ad2159c5158a87075601040298055124e25e44db827504de252454ac08714dd229e347868d15461a445508a950b621a4c54f83cd150614f4453850f0a0a0ccc54383ab00824134823904518c14136282850f0d1a1a3c5518693153e0f345418333150e0eac0208691154214f44538c57208b15a4515805300aa249c4bc904504e609d44ff89492097007c00550478d261a4434785250baa14742ad49b78d1e1a3455182c709621a4c54f83d9022a1a445508683065226da822c68f0d1a2a8c16384b10d262a7c1ec81150d222a8434183290b62112c4dbc61b0fa21f4c35686af0dd61e0c06f84f5016203e480989b6879b1a343498a9f0d222a841e6853f13fe008c34688a700152a6e03d86c7072f1abc36c80aa81fb1a3c3468aa30d0613f4194831509620b1c27a80df061603f40588396879b1a343498a9f0d1e2a8c2878505079a15a42b38a2b150e0eac020805300aa249c4bc8115039e12c41638a910d8a1ab437580e0952301040298927022a41121e6c68d0d222a843498a9f0d1e2a8c3418c5706d2411c1e687b90d5e1f4c54d8a91152a16c4225861a95231a343488aa11536315c1b48693153e411c1e687b90d5e1c34615835f080e2a442238453129200ac4ff8171002241261a5833f167329943a64a9b84e609d44ff802b12912a4662b83690d1a1a4c54f9047079a1ee435787d30db22ce43488aa10d1e2a8c341861b0c3216cc54d8a6f015240ea1e6c68d0d262a7c341850f09fa16341e683c71521411e0e681cf13fe00a44934a9b8bc21a3428584fd18ae0da46158441084e2a6a822c3d900f5410e00a800a987711d461d5041858e12c430d8663207f1f4481ec7eb0fd140ee0438948a07316c422584ab0c361dc620787710fa140de37c86df8efa1d2235ac6b50dbd40d6098818ea06708b42eb503189620382817c5150e821f743c6502d863a0c540f482b0a037169c80d502b8b520ab40ff50298a3207fa813c03d06f540961d98c36a04714a478bc59f1e2d40861fb901f800e1dac3d886a0a03b3d440a6501b8d1e1a34324849303d13e163838f850695406611d8f4086bb0cb41ae50179fa6038280ac4fd078d404e18a84fd0211404616b8196a01f13d433987f30efd4006390820e9fef0bdc0a790011fed4036293813ea01705cc0dd45978d260fa42cb50098d26165a803c3810781401639a830aa00716242c146098c121474306500184be3ffe2d281fc9ffb14840054ffb8b4218127fcc6b50f153fde0a782569feb1abc3e94fd389ea1bac3f5878081b73f4c06d47158fd61c52132c2df04c93fce27283c69fe30464261805501dd1dc63f587708f0f1acc3c384f48fe71fd43f946cd8fbe1b327f7ce1508e2382a132c2b504ca079c7f4c30b1fd2081a7f6c7eb0e41)) (q (ReplayFast.packedGroup 6 0x8b42948f3e88d7007c09f420994da15ec588406180c20234049822d044200a4193831d003201643b581b10055018601486910d1a142c27e832706460c7418a84170412022c0098015003e006421d805900c2145c28c8529036200ac302876b079b097c0fd402b8d261a3401540618d261a44347868d064e0c742eb813f0b3e0182104c417045a088404380290d261a341938323063a004c23583cd031e082403043cd80260c8c18a825701fa005428584fd08760ca408580290a1e0c9c019808100be066c1e6876a895730745e68c00879b1a4c34883970d1a159c1e68b1d13d6289c572809b0a862de2235c0290d261a34193831d003a0164030c76b036200ae2b3856d146900a634986910d1e1a34462802b00c200a4292800b04120e5c2ae851d0bae175400e808900b1082600d80590046149434986910d1e411c2ad80890411082e191831504b50726158819880531a34462869115e6002c014827308d62842014c6930d1a2bc43478af5039215a451780610d6e013c497811501c600a40f2802b0a761a44579868309fa0ca418a84ab15d6112c2d8820b0c362eb453987d901061acc4a686dd0e6a029a35bc68d0d262314005806100561a4402c86a7803600741cb44ab805614ec348868d15e61a3c57a8683010a02244a68a7308a6082e2d982c10416186c39087eb0fa111ae348868d15e609d400f894c80531a4c3468af10d1e2bd40e48569005614ec01488c30d222bcc3418323063a08bc53985b304de2f5c35b816708d60fbc81c80110e720d02235c6910d1a2bcc3478af500520c8c18e822f14e616cc59d826f05820184020802b0a761a0c285850509fa313c2358aed088e186c3e886ad0dd61fa420c8aeb09560fc4070865f15de262431880e3093511ae20d86910d1a2bcc3478af500520c8c18e822f14e616cc62786b702ce2cec5eb826f05821a4c57881c90ad200ac29d88c30d06142c282841900222bac095844b09561bcc37c861b0d2e1a9c3e887d30eca1d2435686af07ee0cf43f4878307aa197c23584f48d6f1a340148323063a08bc539869115e61a3c57a85b317ae2844093869300560e5c1af833d0e821a5c3c688c30a29072601486910d1a2bcc3478af506460c740e486b7045e1c6c63046b78d6e059c01586930d221a3428584fd0a4a157428e852f0a5a3cac615843918ca31342108aec8d6f00a45e9802b0d1a230c3488af30d1e2bd438b8aeb0b6231840e1904704020d7c00886b706791c5e0e48c1900522f4c015868d11861a44579868f15ea101c00883410e561d0410085b30d2e318438b87650a4a175c20b85990b3631346328c6907e60fd42f3863703dd1cae1a086b7a06e04b22efc6930d2214c40c0855c83930184020802b0d221a3c2ef8c610a4a036e2cf8f0080c300ac29d80290d1a23143478af50d262bc4341850509fa0ca4193831d062a06c451781c90ad20b1406d892f00c20f644c4858d01de1ed4058800b0d6e1cac3b58b7d0216079415489cf155603ec149476b98320c8c18a801317f6095c5be86c5847603f206dc3270a1e0ca4040402b8d221a34579869315e21b14508853f09fa0ca418a802b01621daa015c0db005200ac346831d064e06c43488af30d262bc43628a110a7e13f41948315174a038c15489498216033206dc02900561a34462831d064e06c4005869115e61a4c57886c5142214fc59b81cd04e601043478af50d06252405880e313120b1c06d8013182e0c8c18a8bf9046e095c07e49498d221a34579869315e21b14508853f174a13f419483150ed72de439ac10701e6273a362c0290d1a0c9c191818f00262314005402b8d1a23143488af30d1e2bd43498af1145e15a462b853d0a7e2b2c5088023001500a6346869115e61a3c57a869315e200ac508853f005228bc09e85690a4e315a227cef90a2900a60d48028841314742eb402b80521a343488af30d1e2bd401585b30b6229cc57581310112017a015c02900820494348868d15e61a3c57a802b125e08244c4805f09620b1c0988a7304de04447ee420980521a343478af50d262bc402786c480571a343478af50d262bc40158131145e15a41168c6080571a4c3468af1039e04540148041024a1a44579868f15ea1a0c53982c104de00ac4a6820f0e421c8c35686af0e6a1bb4185820920622622104c6910d1e1a3419480e3010a404c0e189cf01ee2eb2015c6910d1a2bcc229826f0d1e2bd4160869315e2073c08a81250d0613f41948315041e1c8435686d70e6a029c18580fb0216273a014c1250d221a34579869315e2082429e853f15962844014892f089e04543b5813114e61a443468af304de1a3c57a82c10d262bc429f8a110a7a2b2c10787210d5a1b5c015894d08a602aa3b5c44f0d1a1a4c578868f15ea1b16517856918c2195e2948f9a889f1a343488af30d262bc4104853d159614fc5088029125e1a3c57a85b30b6229cc5758131145e018436242098ed6195c34688c30d222bcc3478af50d260e5c1af82090b62113c28a49278d1e1a3411e8c71114f192c15781e88413195c34985270d2215743468927041229cc453821d1835249e3468209045a29ca3b5c18b0cad153629386930d2214c40bb855c84131a44346868f0402195c29388c30d2608242eb851d0ab614541af82010d1e1a440e18407089f) (ReplayFast.packedGroup 6 0x9400e894f014f1fd42778bac803b00943468693062a13f400e8329020e27ac3478b310d222cbc2858505012e025458e80fd0dae029c58983f9093610f42fe864a814f09d422982c709620444348868f0d060c8c18a84070b622eb406e81c304421bac053825a8daf00743468693062a13f4194810713d6025404b8691165e114c01284670d1e2cc416384b10222240c14583a7162616c45d680dd038608843768b950d5e3d3c207c773081d0e9e3468693062a13f400e8329020e27ac3478b310d222cbc341850b0a0a114c13a8097163a0fe421e849b0bc218c41d385af08310e9e16384b10cbe40fc30b40a78d5a17843e88616804f13bc20c40258d1a1a4c18a84fd003a0ca408380f313d5007601286ad0dd6009c5be868d0d26013c18e8327003a06c451a819f16d10076027850f0a0a0eac0538029003a009435686eb004d0076349868d120a011449d801d0015029e3468693009e143c2828ae5014e2c4c1d58333005100ae1d3802b0051029e09280250d5a1c84375868f0d1a1a4c59882c7096204440278691165e143c19483270e36038453c80a7010224ea053c6930d1a01dc02180a7146903862d9826f041d029e09880870065009e34686930d1e2cc416384b102220382012c68d0d2604443488b2f0dae00944a7845304ea029a012c68d0d261b6453c87d1120a1a4459787f5010e2e04589822d08960094139904b144d00963fa804f167e0c9c18e868d0d221a4c59786830c36009449d8043036228d2012c025004e1b22387cb1d0bce03f236cc68f0d1a1a4c5988691165e16cc027850f0a0a2e04277c3ab01b5134e08984b10e3512be348868d0a6a094c2d2860687a71ef438743cb835204f2184c7d50db10b1639b830a809f013c030c68d0d2625e2028c1a90329013e34686910d262cbc4a6894f04ea114c020868f16620c740288309058e0b144c98a3501c63fc4027802912760f4c1ab40518d1a1a443498b2f129a253c13a845300821a3c598806109de12c42578993005201540288a351276071c1abc113153503e6589808914f1018634686910d262cbc4a6894f08a6044c02086830a1e142c28284fd06520c5408589eb01f201841ab8097163a00541e0843b161a134426983f9164e0e8401483710796310480b802b00ca264c027893a89a72534347868d0d262cc43488b2f162602342d880e301e62eb2268c50f0a0a0e8406d43578d1a1a443498b2f129a253c13a8453022601043478b310d06141427e8b71014e134c36b85af0d5a1bac3f4871b0cbe264c31880e3093a2d8c23a8b2680c31a3434984fd062a0ca408589eb0d222cbc4a6894f04ea114c089868f16621a0c0308357163a025c05386d70db21ab4357892f0e6e264c071805500a22d8c51a893b01ee071c18543578d1a1a4c27e8691165e25344a7827508a61a0c2858015087611041f785e106ae16bc20b86170ee22c4a1abc0150a1e134480a8fb080c31a3434984fd062a0ca408589eb129a253c482806109a6025c58e83850d1a1a4c482835709a20e1a269c68d0d221a4c597894d129e09d4229811300821a3c5988b81014e16c42d986d7162629e435680890dd61c6c4c944d18d1a1a4c27e83150652042c4f5868f16621a44597850b08760fe42488b130b622eb40798b8081f31a3434984fd062a0ca408589eb0d1e2cc43488b2f0a1e142c26684d309a22c9c5868b1d06ae10ec1e083f909220e0458980610b6203e45d64979920a002a3fac68f0d1a1a4c5988691165e16c42d98b13010e29e2392c7f50e49253602086930d1a1a3c59889050d222cbc005801f00421ed400c8a27072e1b244f5893b04e62cdc5bc81cb01f603cc7db8ba501c6264a06fc111016a13347e980de925f143c28286eb0e3623c602083aa918b30bc5c086930d1a142c27e8c4f0876108c58e47d384ea185c05587c78fb21b763c486dc8e370b1c07043cb8d261a341e883cb16191b1660d8bfd06460c543628b808de71acc08986dd01551b1612b86c48d931a4c34686c90a7a1c6a364c6930d1a1bcc57246b18d621b223dac4fd06520c54085472b87662c3a378c7f50de11a6e34d874f069107ae3ef87c681b7036c39586910d1e146c29085d481b700a4349868f0d1a142c27e8407082e1cac196851b0a3e241448680db0ace30ac6268c1903d610e4632842111e11e361488f268ed7047c0918bc48e9305d438b41eb82461a44347868d0b32181430385d7083608c410083f31e9a07aa350c6a1000d1ce611f80fc8e6b14a42eb472b80c2002a104cc2b189a1084632402b8d261a3c346802b04122cc206dc6910d1e036a38dc543144d1c5e294813e8de714fc50740858d221a3c04280830385018601486910d1a142c27e8323062a004c00a80610a2e146438d825701fa181c37984ab08821c5a379c76b0d261a4434686f30ace2cba38dc6910d1e1a3428584fd06460c5411081fb0386097c20b8ef08de7005400986930d221a3428584fd06460c5412b876b01fa181c2b384ab08821c6a030c0150026018401486930d221a3428584fd06460c5437985990b3a167c21c825f0ed603f425587170ace2cbc38dc5e716391c5e348868f0d1a2ccc2f38b208de71a4434785d701121752104c56b1471018600a80130d1e1a3403086931662143c27e8327062a06ec1e382088d6f))) (q (q (ReplayFast.packedGroup 6 0x1f7c3a78ab986ca0d2a55ac6550a2a18fc7d387908d3714543c783650d352ace2c48c2a955f15e42bb8aa6955716245804aa79f123ba238dc6930d1a1c6a551c68f0d1a2bf457f863315ed2a86347868d15be2b5c3198adc953f3de477447e18d1e1a343f08905157a18cc55d4a9d8f961eb254dc47115ed2a563378473084a2c6249dc6930d1a311462883b308de24ea548ca91204a3122548cc7118aa2ed462484711ee52a3e07e857715312a1e33786409507147c0054a8182ce0e5a53fcba5187a29e601f8a7388ea0dfa537c543161124ee7798a528fc31a3c346893b15711a7e320869f0fc129b60918f2694d304840b38f9894cf0eb47d84a238d261a445708b230a86288a515c6910d1a142c27e8a2a93e71a4c34889f294bf16245be4a4f9f0e1c7a526c14d0d4b001c35287049497162460c4a4382461e32507c633141d290618a832304b212ac07e868f18e2300460e8c45076628d431a8a8e947f048480e47bb862a0c8c12c8c3718662fac3dd8c0a943b1d4433787cb0f5a1612500c515000e1a943ca49eb93d6280461949eb93d6287251cc9ff0c1128d63498a34946f15e458446d98d261a3436c8a50946b3d0454580fc945f06cc7a04a2b804a10ec3044a299512289e2f28afa944b1a4c3488b1b0bca2a62500cf77184d27ae210842716e926463498990895727ac5b584ab047e2f9a491c6c90d261a44491863514022b1c2a18aa692471a4c348868f124528767be8c50941713f428584410d2630dc62f8c71170e109c5058991943a3dd456c46c98d221a3400e86c9132215045734a2196d6108c5fa4a1f8a7e150452749f394ce27cc2a18a4c8f7719bc3dd4a178e72316a50ac6910d1a007458f853f144128466388c370d26142c27e8441170e109c11f8a98941f3d845344a0b8b1231a24ffc2311e4d27f620d8efa93f70d344fcc0070e9e1f7c34c49cf8d261a444e78a9d14fe14fc54049eb895608f477f49cf8d261a444fd89fd0a7a27e24dbcf510295264e50a8a170a7a282a4c8c6910d1a1b2451449898cde16124c3cc370a1613f42208b87084e08fc54445e78d221a342f349798d261a4452b8a550a7a292a39ccb79182e19bc39c496789fa142c22086930d1a31c461b9025170e109c36ccaff0af22be22f3c6d90bce17942f18a3e8bcf1a3434886d901fa179c53047ab8fbe1eaa013c323062a096401380fc929f14f450f494d847a304a49dcb170c6a2c62497c7970a29248e5968a250a862b8a486c50f0a160db2482c6390c6e0f02462c25f03fd1fd63f68b070c6a2c123f6c68f0d1a2abc55a863315651fa62bb892300ca26923e8c57d0af600723dec1211f311dce349868d13ae274c2bc89a08e83236428a47238a7a2c0a390c5151df20d2238dca4b15aa15e456746c181e601d40038f1f0d811c3e0888271015517062e085cd0a45163634581cd0a821632377c1db01011bb62c1837b1e221eca375c4db0d011b665208f1d14bd1b5e05680908d970b6c33446c587b6401a359c3e3096a144a357c3eb010117462e884bd0ccd1ab634782830b8a18aa353c2c70cc100ae18f830f00551a5e0038f9101811a0e2ce8331082e100a277c5a10c9513467c2814a88971064048440f8b56148a070c5a301c109ce139817087831a3c34683c1121a002a1e0c4fd062a004c00a850f064e0f1c0dd868f0d1a2c4400e857b14d90e9e3c486ca81f31a4c34886a681c31a44346852d0c09036e5bc84231895029e2cc8525010b14b429140618f121bba014c0291322261c05e8966805300a44e480b51589013e347868d0b36192a015c537037500a605b80b313cd009e5fc8c5b047a305a00ec6930d1a2414821868d0d262414005868d0d221a4c597801d1326009c0148085129e044c34184530fa6178428584fd06460c54009825f08821c3a014c0270a0a013c18e83290d1a1a4c00e899301de143c27e8327062a0184009801501021b14462810b127627ac0328b0d07820aa424880d4804f1a34349801d13261a3c5988691165e16c42d980f8803b1a3c346869316620b1c2588691165e029c5898029003a253c2298026803b00a400e868f0d1a1a4c59882c7096204440278691165e1a0c2878505064e0c743fa808714f2037437686ef0d5e1acc39187ef01c2198c09281b1005500a600e804f0d261a34287850509fa0ca418a80b1020e27ac05a8b27074e253c3fa84d116ba310c1d183950051029e00e868f0d1a1a4c59882c709621a4459786830a0a13f419483150b62112c05380b1020e27ac05a8b27093a126431883ef0cbe1fb4357840e814f1a343488693165e1a3c59885b1003a0b1c2588111009e1a0c287850501ba1bbc35987ef0cc60e8c01480db07362d72013c11104ea029a00ec68d0d221a4c59780271626112c3478b310b62007405882c70962044406b89050d060374005808d0dd6007c01086ad144e1b243e882730c35009e00e86930d1a13bc5938491009e143c2858505004d17f61fa85d98eca1a5c3a0834089df119c00e80d709fa0ca418a810b019d0096191831504ae14d412d401d8d261a3427e8329062a041c4f5801d164e02d4012894f0d1a1a443498b2f04ea114c3478b31058e12c408880a78bb20372012c68d0d260c5427e8329020e27ac05a804f0a1e1414053401d8d1a1a4c027850f0a0a) (ReplayFast.packedGroup 6 0xca40cc82a920262e944d389d68d930d444fb853709fa14d428586c9122e05644e785e90882253a48bc3290a3e08241a8853709fa143c1e3835515c6295c80983850d2606544f78a0700ce01bc490891b0a82245a4fbc5370a6224321a8c327062a06ec1a849f194de2a9a4c9c6910d1a3c6c1a647e985522312390c6130bd90d56349899306aa150c29f8ace86ab1a4c3488b090a822b421a9c6c90a1613f419183150882097c50a894e86a3082428f86930d221a34194819506a60d5429785331802316c0da89ef06a227c41db8c45070a295c50390130fd227da1aac3530a1e13f41aa8721180214b41e38a2113e22fe2390c35506a60664104851f0d261a44347868d0a1e13f480d8721205a0f1c52b8ae314b627c452c8a950a5a0e5c6198c71188a0d7c319803d1f192a56571820920361a4434685391852317c61e8633007a0dfc3ad87df0e9e1bfc1a68f4b083608c4304472182420d541a981990d261a441548a950a5a0e5c619835f07721c8254ac4fd0a1e0f1c1949013121a27bc4988a6b974a1dcc4d3c0f316f11c6e19490130d261a341dc87e917322dbc07989a686ab0d4c28784fd036a2fac600852d078e288438d835f06921d3c3ef878f06aa2f9c501c1230a290d560cc8329055229aa1a9c20906aa280c2978aab0bce2a541a9901b13de2fe2555c5e106460c5412f4a958a5e179c1a989ef15ae317a52bc491071128f651e86910d1a296c2f28a5694070d542f08323062a097c2f0850b09fa11042f343558d261a441aa852f072e0d7c50181b517d628845f383490246113a52ac51d0d1e1a3418e831505622e443248a550076119c1bf8bf294df178c5464a0386aa14bc27e850f078e066419482a9202606d45108a0294c3143c2828a0b83520eaa1aac5e103320ca453081b50fa20d5450582af14d7404c501cb910ee603cc5b5435586a2280c1aa4a618bc214e252ac2090a3a1a3c3468a53891e1922515c48f0561287e2f687530f9b1ec43e64a1b823e3da23f1c7b10fc528562f489ce93e31a4c34889f114ae14fc52a49f7803a29ac29f89f694171a4434687d1036a2fe46008c050cde0074587853f1435280e191831517f2300436485e90cde273c6028faf04b127d624a81e88413082448ec51f20850d5629b8315064e06ec299852f0d1a0c8c1a88355129e2fe462d81b50bce298412c866f15c2317a104c50b09fa27d429a84390a3a1a3c34683290a0a08243258649055e126480989eb0a3e13f428783c7070a14d4298891d02b2054c0c88a53126228541dc8577144a30ca498c3b9185124760ca8a1f140e24744e88063126108264fa853513d60822491c9230d9215dc501420993ea28ac0cc815302b2082428584fd0a6a10e42988a0a94bb1a4c348868f0d1a2ab457c8aff15f62bf4509853f0c6a317a514ca2915fd28ae4fa853513d6082428584fd13ea14d421c8531145605640a98a0b921a282c4a78a1694a71a443468aff15f62a2451885e518c928ae104831d062a0ac428584fd13ea14d421c850f078e147c0ca86d915c60e141c48a070196287c48ec06700de2472104c9f50a3a2b64570850b09fa27d429a84390a1e0f1c29886930a0a0aa424d8fb115c6283c515819114a62a544c88209159a2aaa529caeb146231a2515c50b09fa10e4347868d0db2296c52c8a530c662642507c4fd0a0a126c28584390d261a340d986d913222b3477949f5941e27d451549ef8d2227ba38dc315064e06ec27e850f078e1a4c3488bf914421c6c36489930af229ba4c9c6930d22264a507c315064e06ec27e850f078e27d419182590a1610e4348868f0d1a06641458a5d0f7628645068991077204840da85e714b6295c52c8c1d141e314252ec315064e06ec0cc89f5055e29748168a2094330c5419381bb09fa143c1e3850b08721eec1dc86d89407248c348868f143218d4501853f1561264661b899118e128365068c00924f249c60f4a318d261a3c57c8afd0ad228c254acc2918b610846254a5d93ea1474347868d0c920abc233902d17d62b9c6004a2187722faa50fc6930d1a294452e857714c127d627e850b08762a5427e850f078e14145708315064e06ec0cc82a909363ec4571851d0d221a343048ee713ea07c450f8a5314762b346364a1f943e06d45f54a1f836a28824fac4fd0a1e0f1c4f9cae30db127be4f98a1f13ea14f44f74a95952a30cc287850509fa0c9c18a8ae118e20f1c0dd81990552126c7d8893a95db0aa40ff4aeb8d1e1a3428284fd15fe2bf4551863509360aa45564a0d97d610845fa494f8d22253c5064ae79ee62fd2572c53f18ad2a5628584fd08720c9c18a8ae1037606641548a9495c70edc1dc8c22952b13f4282849b062a0c9c0dd832304be2a540da85e695c31474347868d1eb52b7e32a8c2e95bb249403189b29323108462a494f8d2226447ba894e941330a462f8ba51412312a56dc12303dd28364c88adb0a7e283256cc19902b207fa56bc66f01fa1b245fc824116f12b4e55a8c64959b2b3461d8ba0959b11cc2378b9c952b13f4285843d0d1a30145c88c0116d62a545fa4acb8d261a3c00e863316152b1e23383f6943328642a08ad2944730bc55a8c2a8e471b245cc8c370d22143c28284fd093a0efc6118475144615dc3918acc958b0d342c18abd953a1d4255dc5150f1e)) (q (ReplayFast.packedGroup 6 0x1fb434880270a32008c34687f511ae181c1188c2902421c8c7ff8201032e06640cd8137036604a2391c7f5184630a4318814302420c9c191828b05522e6423a890d0e46063c8118a2291af18c445a47f58286008c3fa87ed004e1464348868d00461fd430382310242235c1548f5291af009c28c86910d1a008c3fa860509fa181c20d82310a1e0efc090890d11ae239e3e8901c8feb1fd40a1894c8feb009c28c814311ce1fd24a6c3150646096428784fd077e18c42558a410cde03f246dc9a71299235e28c814302420d343a787550fbe1df43ad870514fe0d540b38135029608c40fd47f5804e146428d85050c6213f424e850b0882101427e850b08821414318849d0a1e0efc349868d159a27ac5518b190aee2c52013c1430046009c3fa87ed9dbe0822277c68f0d1a13ba207c7ed120a103a466c68f0d1a233446b863311b51fd601380230d221a3428584fd0b4a181421d86c98662148a207c68f0d1a1fd2013c6c9081e0cc428784fd004e1cae1e38a56804f050c18a83230d92008c19885230b5609642ce901b0d22143c27e83bf004e312460f8c7118be31b4812823d0c262a32013c50f09fa0efc0a186c92036008c19885230b561eec2ce81431482050c18a832304b21a44346866f004e03f411e8c1b181e184c395440f881e40b449bc1990366050c09085150f1e1f7c37f84ab1dd1103e36483310046103a473c323062a1fa245acc33185230dc559866f00391b260a1868f0d1a143c28589370a420db447388b513a6269c36487ba93a7142c287836d0286239c4a68198934f06cc37e48b583d222d2473c52106460c5401287e9116b141427e832f092e1a3445a8c33186e19bc56688fc916b141427e832f092e143c1df850b08722a4456688b5119a0d1447346fd828612ac18a832304b2142c27e843913d61a4c37e4937828624dc0cc8315064e06ea49bc50b09fa10e40a1869306460c5449b8259205a0abc3dd894d036612ac4f586fd951e1bf24a6c143205a0abc28584fd08721eec18a832304b20a2c4a689a70fa2179c60e84ab1469269e0a187bb0a1613f421c894d13d61b624a6c143062a0c8c12c850b09fa10e434983ad095627ac37e893b81fa15e454c47b58a0a13f424b8143062a0c8c12c893b0cde179c07e87d10f6a1b6249bc0230a461a44346850509fa0094154859f093624dc6198c29186e2e646138c2f0cde184c2398b28926f13f428280250552126c2878937078e0e2249bc0250552008c29181f502860c9c18a81bb09fa141424d850b0872143c1df8a911276179c3e88a0e86a3048c1a849358b4219220f7ca4f03dd03e601186910d1a142c27e80f88413008c348868d0a1613f4191831504ae0822499c50b09fa146448b492d865e008c28584fd1ef6146437e8491122d249608580d4918b1a3c34682af13ea19323dac42112991bf625589eb154d1b0e19183150a322312306c08901a504a65e4816b029a1bf40944351840a04a2104c43b0c19056e3be86c282ab109c1a64135864e0c8c09a818e81f3169477840258d1e1a347b140238a3e410c011802502aa2a0a011c15b0412147c28784fd064e0c541e381bb0332008c5718a2114ae40b2011c315064e06ec0cc84fd0a1e0f1c104851f0652008c1a88a57055e1ed408580f88f6b14b418a83270376056c01281670d1e1a3460e89cf18023114638812314b629640a4803d0c661c1c1bf87310ec503e618a815b064614b412c8327037628f434986910d1a03e449b89350bca2a2a07cc51f01f2002a1a8c31502b60c8c011852d04b20c9c0dd819909fa143c1e3902d17d6300452a87391e0d008e18a8327037606640ca84fd0a1e0f1c0ad80250412147c28e85170d221a3c34683290646063c3da81a9026202042eb8925205a295c0058023036a296c52c897906a1249618a832703761a4c5fc8bfb17fa1dcc2c48a3b00c624ca38dc9b300ca24920adc0250a3e056c0aa800a82b7147c8218315064e06ec0ca851f09fa143c1e3815b15c60e14503892d03320aa438d415b925a0c5419381bb032a13f428783c7004a059c43f815b134e14b47cc8c00934f0c5419381bb004a147c28b8323031e3c5c0988a3b00163164011897882b724b418a83270376056a496c7d106520c5419381bb03320aa4809819509fa143c1e380250a3e1a4c3488323134e273c296818f035202040058935004624b40da8bf8925b274c031892d0a7a24ca4e9c9d30a7a272a4e7c1b51801269e18a83230bc2097c4d3493793ae018c49b493593aa018c49a49a7862a0c9c0dd81950a3e13f428783c715c214140cc82a90bc2269c24e8385140e0ca4809850b08821ce4348868d15ba289c57f49a78412147c28e89318a1613f448bc44108091ce6348868d0e723c6407e47398bc617a45464351952a2fe20adc4fd0a1e0f1c19183150bc2097c51e402586a200940ad8a828d930abc325402586a214c448b86c90a6a316c0cc8931055e317c0128738926314c429b84fd0a1e0f1c4988329202629aa364c3510a6e13f428783c70a6a1b2461983b913ee0d524c9c42714bd245e1a8853709fa143c1e385350a6227dc48b8c5b1866246e1dc8354922f2b841a8853709fa143c1e385310d9230a44988c5f0cde245c0d981590b0a03f43d98f931325245e29b8531126213f428783c70d1a) (q (ReplayFast.packedGroup 6 0x36c10586910d1a008c2d186050836181c118868f11ae009427786490516119c2478ae3069a1d3c3ef87190eb62b6c60788ed807a0dfa46bc0230416036c2d186910d1a181420d88d711da305c09183b91df523b627e850f01b6082c2d188d700463b7c1e383310d221a34302841b0c0e0c7418a88ed14ae0ac44868199029e246a476c4fd0a1e0f1c571834d0e9e1f7c3c788ed1406307a476c34d0e9e1f7c3c78a03181e00f41a6874f0fbe1d6c1bf8a4b1595235e1058027095e2fe460288d711d9248e154819891db036c10586910d1a008c2d18605004e2fe420d8aba91af1a4c347811f177a408c5fe8bfb0feb19542c4890081b7082c01186910d1a142c27e80db06ab168477841ef82463d3a06dc50b09fa10ec3fa84fd0a1e0f1c10586910d1a18240f78c5f01b60ee44a7892683df082c3fa868d0d22008c302852109fa143c1e381ef0712119c1aa8c55170e1b6621188d686ab082c348868d09fa143c1e38609046203e4285835502463c9c1458199029e0db4491435587720d520f7c68d0d22182427e850f078e03e4282849715c607bc145840f18aa2e1c211893b0db1239e2378f708feb13f428783c7041603e40138327062a30145f38bf503760ee40cc828b0e56106c7b8846708de3ec45f9472b82461a443468a3883df08c43958c55183e2e1c091842303dd1cae1188a6d06ab1a3c3468c1316da108c7b8834d0e9e1f7c3c7851511da18cc477420981f20822105c68f0d1a082c49983550b4e294a1aac93311ce082c19787f5004e143c28584fd064e0c8c18e831518e2317c6028c1f0e56048c5da82b1032e0f1c1c283b900760db4530835517c6106c00889fa92670ee410588e7065e24cc1c4846709fa142c21c8967132731444f58f7092f3048c7a2493389fa143c1e348e78fea009c287850b09fa00946388c5f180a0f1c1dc890d08820d52105c7f50d1e1a34287850b09fa0efc473820b15c6269c2d3864908ce264c220896686ab1ce4349869106aa24cc0a786d912f2178c51b49a798e2307c09189fd12cf0c8c18a893784b61ce2105c8e7004e1fd4453850f09fa0efc347868d0a1610e4571893712ce0abc326846704161ce44c9cc1d188a048c01e8f1492cf239c5718967183a31446228bb1024600f42388f1492cf1fd428784fd077e009c45388e715c624dc346868f0a0a1264326828b0a1610e439c8231129e10845368c12929f1a4c3488afb0db22be40a78191142628c4572494d89fa141424c850b08720c8c18a825b13d61ce457b8c51188a11c45d849378a1613f421c86930d2231c462f89910e722bec36c8af90a7e053c50949178a1e13f41df8c49204a245a473c0270fea229c28784fd077e142c0128c71189224dc81285ab11ce07fc2208b8712ce109c528893b829e297249bc7f5004a31c401388a70a1e13f41df850b08722b8c4c886d9122e1ce40a782a914b9245e27e85050932142c21c8c4918aa264454d8bb4914f143c27e83bf0d1e1a342858323062a30045f98c050766009412c8be702461ce421c85a70c92119c249851517221e5401f8f128e731ce4348868d14511fd648b87f50662143c28584fd078e295c220890d114e0ee449b48a798b62de43378427114d24de27e831506520424499866f17622e0c0798365139524ce348868d003a2c3c29e8ad4922f13f428584410a1e13f41df893715c6245c191831504b6285c39c8c1d188a048c01e8f0906fe24cc56549178d1a2bfc3378c45007a245a49bc7f509fa0cc431883290a16141418a85ab11ce07f42208405080212740858089019924ce2c4899318c9249e347868d15fa2ab431a8afe8e570cc428784fd0e55245e551834d08ce1fb2473c5ab0662142c28284fd0552127448b47f593d61fd446dc32f0a1613f421c850f078e0e2423388a70cde314446bc3b91ee1229e34683b915fd1fd628584fd087218c428284970fc327ac3f047ed9e0a0dfa3f0c50f09fa0efc5718aa28dfb142c27e84390a1e0efc4f5850509fa18c424b868d15461f841d982a9188a2b343378b18826b0cbc29141298552126a013c68f0d1a009c28c8129026a229c61b4135826a008c09080270d22146434686070462181420d87ec826b04a4013851902860c8c18a813504b21bf480d8c1f124e03f46388b871422109c55747e981fa1a4c348850f09fa0efc6248a8b204a27c237ec1350a1613f421c8143062a0c8c12c8693095627ac49d86fc8f2f0abc0cc43cd932228621a9c1e9152104d60a1802702520094638813518be24341a941358a320c8c18a8135079904a634880270a32008c346812911ae181c391c2310e0f3d2c38387310f2e3bf2094c0270a32008c348868d0fea1c8c49b8723025240b446d84910fd11c8e34880270a32008c34687230feb181c302841b046204843f6c7ed11ce0d323f6c121089d1c8e01381210e460a2c81481990a2a08c40d9878f1dda3ba234fc66f0d3d1c8e39187e908ce009c28d85190286048428584fd06460c54220825f080207ec48681350ba61fb456b8c5a8fdb0d4c5698c6a8fd3009c28d89328e47009c28c814306460c543f4850b09fa10e40948631004e141424d8fb1075a24343f689eb069a2a843ab86ab0e451fb65048c5a8e47050c090832706463dd44a78149031e06cc09981948253050c01187f511ae) (ReplayFast.packedGroup 6 0x2b8c4d540e1803a036c346804f0b461a3c324848f004e008c1988523004a0384293876b06a1036e00e804f0b460cc401380230d261a3c28784fd06460c740f48c37014e148c617852701b62f2461583c1023e05345f584af181608bc10283c7081d05361e080230b461a443468607046214543c787910fbe1f2c37f87a3029a06cc2bc8195033615c20f4c691009e008c346801d0b46181c198850f09fa0c7418a81e9064e12bc1e38a5705622432193c0270046007402785a3066207a4348868d0c0e0384287850509fa0c9c18a8edf078e06ec1c28389032a06641d583f900aa07c4049435380761b020f4c04f03d212bc013854d0ed60074070835188362b8c77d41e9803a013c0118edf0a1e13f41df86910d1a168c3038231004e038420d8329064e0c540dd810b03320aa4571834d0ee61d543be87051e962dac0798b90809f0074198802700461a3c346804f004a169c324852308ce124c24785270ed607a45cc8c231856082601f8b8c83d30074027868d0d1e169c324848f004a009c01183310a46149c3b5850f09fa0efc233850b06460c54220825b15c61ce462281c9807a3dfa094c01302c5013e00e8331009e03f6009800a809f007419880270046013c61b8c330f7619bc2d583c10a46036e2928adf1855013e00e83310a1e13f4193831d062a013c06d83c70376295c0e440f98366066206dc01d0662008c194850f0a1613f41938323062a16ac29186c30552110412f8107078e06ec06d8bb11706273c1dc80f31341036e39c87d10bcd013e28784fd077e0074198802700460c9c18a81bb009e2b8c06d80f901fa106c1fd834d0a461d3c29387df0ed63e5a07ec50f09fa0efc18a8323009e09645718739148103e618a832304b21a3c34680f908360d343a787df0eb61e3c07e8c45139e00f452d8a630c66296207ec68d0cde1d0207cc3310046101439c85191802273c7bd40db862a0c8c12c80da809f0c5419381bb0a0a13f402789230939013e00e83310b5624c200ec0230d221a3428584fd003a0d5400e8025004e143c27e80f90a9a1dac0278c2701fa0cbc1e3876c81fb00740278c33004a302c28584fd0872143c1df8760809f0ee4027801d065e13f428783c70712119c01380f9004a15343b580fd046204a446b80230d261a44347868d0c96066428c814f0ab904a660e8f73182503f627e804f065e143c1e3838908ce142c21c87391325013e01380f90a9a142c27e8439003a009401186930d221a3c346850f0a0a0efc57180fd09320abc325804f0332065c28c819b0ab615741af8167029e1ce460e8c6b17b60d441a48ef70de903f600e802515c6143c27e83bf0d1e1a3432682af129903e628584fd08720074012850f06460c5412c80f9181630cc5f5823d03d203f446283bf0e723d542bb85e3144903e607c801d004a0c5419182590a1613f421c869313d612ac07e8899153204a423389f518022fd42bb8f7282530094347868d0c9a0a2c15781e91e4e2f9a07cc01d004a18c401380230d261a44347868d114e04841a982af0c9614642ad855d06be059c4f584ab09a1007601386930d1e143c27e8323063a04a461b801d01f2302c104854d17920f341e3832f014e30bc1178c2b040a19541e0840f94ee15dc53a43cd8252309c00e80f91816048c61b80270d221a3c287850509fa0efc611849708de0f34571840f16062c141458f61014e30ba104c20900390f36349868d119a23f42bb88f4803b04a461b868d0652143c28584fd062a30cc21c866f078200741e6832f078e0e14615856913d6042c5198aff13be281c0328938879b04a461b8c330cde142c27e8439184e1a342828c23092e11bc4f58b188417048426841298252082c01380230d221a3428584fd0876181428c85de84170824094c50f09fa0c8c18a83c70252082c12d83cd183e31c41dc8986879b27ac46d420b89fa143c1e3850b08720c8c18a8ae3041624dc638420b8a0a13f424b850b08721f82094c0270252153427e850f078e0ca42828327063a0c54105832f070a0e2424d82a9032e06c402a8948841713f41948505062a125c37e891705522492094c4fd0a1e0f1c2858439004e0c9c18e8315037604a41e68a190772066450682b1036a24b43da4129862a0c9c0dd84fd0a1e0f1c282820b065e0e24094819884170c5419381bb09fa143c1e3850b08721bf44c889f281b7301460f8c71047a1fa2013c0230d221a3c34680db0416009c01285a71816192c091828b0f1a27fc303478d81b6082c013868d0d1e169c324848f004a302c28784fd077e142c61984410ec1009e06d8c3704160cc40138beb00461a44346850f09fa0f1c45a84af0b46302c30381230462241452b878d173124160918c2315c61454793803d0f2a241478948ed85161cae0cd81968417008c348868d0a1613f439583550e56036c27e850f078e309c1058c0b0246142c61984390ec20cbc3b6c38908ce14543ca877d0eda27ac1fb476182461a3c3468c2315c600f439c851504621e54793877d05161d84326846706fd1cae06d84fd0a1e0f1c613820b1816048c0138beb0d221a3461b85150f2a1df43b0876d116a23b4197838908ce0fdc20d86090e560a2c486c19902ae002a476cc2315c611bc47648b581b622d246bc28b1e4d082e06d802717d6009425788b481b7))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8256bcac30166263a528c03b14a12b560098a8c95a711c41fa4ad1807e0dfa567cf0906ed2b36008833c804b00944c44acb881a0cfa563c01702c52ace79d8f251dc12ac628d9042955f06cc0ca4aad81c6024a555c2a901a92a8e2128f4495433cc450d4a9b82b601d254cc03b1f012a56248838695230eac07180ce939318cc4e44a8f8362065a546c51b00152a2e20b84009507005c1ad4a7f8b4e148a399c23f0e65007651a801c94ef004c0ba803094eb00541ac45eb8cde17aa3efc7df0ae929be11e8aa694d700441a04a6982d60522531c175027929867ac83f494bf3d7c0f64a5d846208040fd493382ce24ca52dc11f002228c252ac38b0679294e5638fb094a303cc03a4a4fa06e04ba525c167144129067c98348947b14643254a3b881a1e2251cc1b5029128de01d8f8e946b0cb48214a33802a0d6a518d02f067d28a681e862a944f11bc1fb4a2582423bd2511c23b14d92886008812a94333e2c1bd4a1782ea2852379c6f30615285600981609427003c19e4a1186ca283e19e8a0d96720d22504c4b3093927fe4ff8198940f16a47e44a0383ae142a4ffc2fd021127f62c487df0ae527de2d38493080527d61af855e93e70ecc1bd49f188420d324f7c6a306f527ae5bc8b770655277e32f903d2009275e21283f293ab0e4c1a0837d080e119c20149d38462058a47ec52703160da447e813d06b207743e549cf8482052a4e5c41b1357101c20046c18d821cba4d3c41b080e0ff24d0c4930fb9264e1188ee88b6b151c0cd85b4932308fc56d49878662002a231c28708c5259e16881d1065522d6328864b096e22d24a7cb51169e0caa4a6cba1173e0caa4a4c40d0b7d24ee11e8ee09273103468f493783ba142a499c201027d24c60c5813e924b14c4492465b8cb6129c0a647ad884a1eb2496c4210695249e1ef8358924b05dc0b0491b8d460df248bc407121b119c1fa490587ce164a47ec52703160da42af48f587e60d7c20d835a91cf0dec2b5858291b7106c77548d787260d02386c69d0f261a8c38648cd9e4a1a82462c6510c920b3c27748b585aa13ba130c27d07990976130830f04b9229e0d98a688fd706cc77447e9847e29b23f0c41508051c361af870c8ba7174c29547df8f3e1ee23eec5a708091cfe1f987690eca1a8c532837b0e7e0cea3c9c79306791f567c9834c8ef7005c3bd47d384023b823e8c3e50a151f2e1ef850a8f833f041fa47bf9f260d2a3ddc28b020d1ed61e683968f63166c29285228ec311c43b0478d847e1e323d6c24101451e8e1bd879b9e060cf2227c44f1dd50d1e1d983468f33090477447958d9a028a37fc6ff0f9d1e461c987b68f1f1a04802478d840a3b822a1c5ed0a86052a3c5c17502711e2637f85148f0b3d1c1f947839f1e1e0638e8ee08eff1194048477d845205023bdc32d00151de610081388eeb0be408547738402176a3b6c421084a340a386c70d06b11dae238835906b60eb420d876186fe3f0431747558d460dfa3a7c2d909dd1d061f98f4d1dc11cfe1af83ad06b11cf6102873b9dc21ce679b812e8e6f1d1433d85748e673e5c398c1eb0bd91cb620683f28e3f194c2c3856e8e1f038c02f470d875a0dea156c5a9055a07f237fcf4907e51bf67e0837c8bb317641f946ef8b363e8a375c37b1e060cea317c47107ed15962b2862e8dd317bc1fb866d08ce1942373c111202d1b9634487d281bf12a406f46d584f23fda369c1111f591b2e0888fb68d8b113438746a78d0e1a9a361c27f1fa91a463488fe08c371a2430d46198d12186206ec11101b919ce34286728c2f1a2430b465d8d0e1972095c11f025504be08f812e825b047c096407b822a01ea055c113015502a608980a88cbf1a1c32f46638d0e198a330c6870cc11b063c4877a8d7b1e243ba40078e62001a35dc7310e3d1abe39886e88d531cc436a46998e621af2349c77d0dcd1a3e3be86d28d1b1fac3bc46818fd61cb233fc7b10f8119f63d886e48cf71f2c3d1466b8f961aea334c7df0f35199e3ee87be8ccb1f743cc45158f2a145227ac78b09e918be3c284f48c5b1e0c27a462b8f0213d2314c77f09e90c2e39d830a800f1aa400346278d32001a07fc10f01fd16360918f2e83db048c0f6414b8242052a0a3c121028d0526090814887ab0f542c645e789b21b122efc68d0dd5174634785d088c71a4423145958d1e1b2a2c9c11d0ddd164608e86ae8a9b1a3c7e8450f84fe3f5a040c11d010103be08c80ee870b0cbc1c2410b822e042a285c6930b291416349859289fb1a4c2c84401866210021ffc33107fd0ff619883fc86b70cb41ad4359865a0d62201c33108051016198840487070cbc1c14387865e0e1a277c68f0cd512be348862e89571a34340440f8d2218b21e6c6910c550f26348862887871a443134105822e0412084c11702110f06346867e877f1a3433e43898d1a19ea1aac68f0cd10d46347866686531a3c332432785ae3fc2191c16f063b0c2c39b83158faa1c320f4c6530c9d053618584f51ff21cf2083c0e301a50386399830a81b70c2c39f873c809f04847a140278842239a012c5151dde1eb2011c3c909f60f0a00ec0230d1e1a34194850f09fa0c8c18e8315004e0074198804f0b46036c01284ef0c92029c29182af091e149c08383bf045e03845b78c0b185e2e645e480f3040a) (ReplayFast.packedGroup 6 0x17bc2bc88cf17070fb421bc1e30a1510be01184df078e14241ed8b0308710d9e091811f046204846e983a306ce106c1c7842f1ada10dc6f38b6903661d841d68d01000a03cc05180751f661b3a3b0cb911f6110de1db811f024610bc6b6841b0242374c29b8017046200143b08de9086a34046f780f301461b3c3478fb30d461f3c03a8ad114e617bc0d984671be219b40b085a704f21944177825a885f106c091811f0462001421b84670f3a37c421783f71bd2124421a8de71bde0edc1bf875b03d6120e33785ee885f1da435187670f56048c08f841b086e1e746f88467071e04846e983a316d206cc5c18de709062e441d683bb1312144c2178dee9723005c1c28b23170f115c3594b83800a2e061db837e8f3b119c091811f000a12542498de71bd20fdc3b483b70ea910de091811f02b210dc2408df0886f048c08f81590f3a10dc6f383870986033a3cec38f0246047c3ce84371bcd1e7620d82310246047c0908dd307463ec41dd8b69075a144c0d9842f0f3a37ba21bc631161e048c08f841b0242374c29b80170462056421b846f1bd210d406a8def05de096c13c816103660edc3cec66f131217bc3e687ae886f106c08f8005024623ec1db837f0ebe3d641fb8de9086a10c63378dee871f0564091811f09ae10dc21884df09c237bc6f48fb11a02379c1c78d6d090237c4237866f11f50e3e23880f310a50d9e091811f06ce13dc0908dd3002e14dc1ae84d9077a13941c74481855e0352223c2a1032d0e3e08f81231bce04846e980170a6e0d741d6835b07ba0d7c0ac8bc3177e00146f684810366280c5c08deb0b121e7442b88f311d2240c3768611088e178c252838f1bde2b84302846f0b4637a25c0c123023e04846e980170a6e2df61b4835a8903048c08f81211ba6005c29b835d06b60f74240816096df1d1435190268903048c08f8ded1bce04846e9818102f237ac80483a10b120e4c45e43678246047c0908dd3002e14dc1ae835b07ba0f145b784670246047c0908dd3002e14dc1ae83ad06b60f740ac83a316d206cc0dc83670a26120c24084b71ada37c41e08d0101e62a645bcc85b0c6a21721b3c11f024604846e980170a6e0d9c1ad4b6f8246047c0908dd3002e14dc1ad835f0746000c5b7838707162da40d9833d0e861eac08f81230242374c00b853706ba0eb41ad8ded20060da46f54b7580ea03cc6804b698a6e005c5b44b7184f22d8a5b7c123023e04846e980170a6e0d741ad83dd07892da60b0827903320bbc1e8cb6903310566091811f0242374c1e88b710aca2dbc0ac8de50a6e0d725b7cb6f07a1159617c84c789c6042a0acc3d105f2042c2b281591152131c2338123023e138c27488c711b218e46f886510b4e16846f484211bdd2dc61e881590246047c0908dd302ae06625b7c2f911cf139c08544c78aca239c26384e71195239e1e882f910c713740854565823e048c1d181211ba60eb41db83b91bce37947d88385002e2c8c29b84dd0d66115c1ae43d187a2131e0ac8123023e04846e981990372042a0acc2f302b20f4408543d58cde23621e8c11f024604846e984e709c613742748fb11bce0edc46c88cb118e22542f48def0a6a183c2d085a31be211bc6f44159823e048c0908dd301e22f0c5df800516de06cc0ab814f032205645b684c709ce138c26e8fb106ba379c6f283b700ea218c43788cb118e3ecc35f815b0ea21d6c3d98349204e239c2c1844507a212942b283d496df047c091819516da13ec27384dd09d23ec46f383b711b221fc2bc8937119d2db6179810a96d706ac0cb4b69832a2d8e0ec82cb06552d7613c832a96b320dc021887496a705cc7e6851702c12d462c4866f12052cfe7ef815c966f068c0ca47fb823a046c00987fa9003045c08c82a901990e8e1d18b2e8ff705d401643a3880e1434190811d02320c6c2888507064a0c4c08d811f00060e8c3fd8b37168a01640458057071608840cd834108322f542a68bd107421d142d5867b0aea19545ef848f0556193a3fdc11d0232048c3fe8fa516910e8e1d187fb167d1ff608c811b1f8d1fee005811b0232048c090808b043a004c5f243a38082047408c85110a0e0cbc3fd87fd074601144004b3f823e048407e8bb8901f010c4074b3b88463dc259bc123023e2f02597c11902360232596c5ab08012ca61ef8b2783ae4022591c53706b12c861f484fc963f028c1a68b1d8d521d5a58dc4551633137c2894b178b5207f258ac2f309ba032c0844b13824240ba588c1d50329277e22c840e89e713b427884f30c6a0b944ef4691850e1a42587c4e105f6180c1df4b0d85b20d52585c0eb01152c2623284ae960f149c0a04b058a3e146c2ae4b03891e0e1a580c19505e2065a57fc4b50976100a4b3c17f049a058a00ec01d12cd1ace00e86b28d8700743614513803a144a195c01d0655299e2338a6695fb0e2c57dc3ad07092be6197904295ef059c0a34af585160662579c32f1f9d2bc6197800a95df2b5c4f24a49816a2612523c0351f1d29165238a490c662912575c011067e40dc0964ae782ea058a572c167027d2b8e3098ade95c31354176900e8f3b16242a29003153a1e7256fc58911fd267656f83409337124c067495192a2267405b899a81bb0abc0cb406180c2037256fc11f205d26de09089b695bb3d241fa4ad98476)) (q (ReplayFast.packedGroup 6 0x38cc71883930f460d9400580151c5528ae02381a9074628761e588950282065c0ca8b0111a70b2446947a3800a000c3d14909855e034a475c197032a235617888d383a60caa45bc0471157050413f813c9143088c44f404b800a000c02585730d321e9a44fc187027d22560d483cb04fe050243ac455088101ce02381a700e61df2404c809103615a440b486f802e2c8a434c175100501ce0398a8c82a321e441d8043103501ce0238529024604840d381db032e0b3416482cf054204e40a88e331c7238d432a801b10f220ec7d28073103520de1148b0a900704f4168813e8fff005c1ae47af834e065a3cec2cf032d1e3e0d381948ec3145c0b143a990de233c2b488d4874b0ea428183a48bd7056445e886d0ad22302240c123024238e43378e3682b305642b5856710f105660ac8874886f048c0908e3916a238c21a7c589120505662b68900812f2c1c023407380863292023c3a3023e001409181211ba6025c0ac8535069e05940b181b3036e06e43b0817d03020cac6f58437193a011c24090030b1214143d987a902b61e7c03985730086066c41b85e3859a065a240c123023e37b2231c6070c1e11642574047823e048c21b8c9d0242374c0ac8535012e0d3c0b181811bd605940db83a3037205f41958761036637b400290030b1214143d9815b00e6011c022887505ae20da21bc123023e37b4091811f0242374c04b81590a6a0d3c0b281b7074606e40b1817d065606ac0c08deb0ec206cc00290030f66056c039819700ee0b3402b438f886a183a1a7c123023e04840098dd282b30564091811f0242374c6f7843703661d843ff834f002e34046f2815501e61e743a88d6d153a2624240434f886e048c08f81211ba606e404b838f085e0d3c298818102c510be27284aa869f0d3c08f81231bde025c217846307aa17942f1889888c710dc1c78b29023e048c6f5834f1bde025c0908dd30bd622643ce8de50a6e0d6c23181628bd7048c08f8def0bd221a4474442f869e1d843ff811f0246025c45288ef013634021eac8a111d617a4484434f871e10dc08f81230242374c0dc81b71bde025c1d184df09560f541968537069e058c2178df10f1e17ac6f58b2910d2227c48185e511fd17ae0bf832b05421f2c0cb855b05b228f2217c123023e04846e98097071e0f5429b8163069e10dc0dc84df0956106c3b081b31bde19bc4c488b70f5e1f342f58181023e048c6f58b290a7a240a1eac41b086e1d8408f8123036637bc6f2842f069a28746f8438f886e1d8408f81230242374c0dc81b31bde025c44a880307aa0e3c6f2879d158a0d344638751153a16142f288d30f1e14c46f588698b1237b23c7c4590f1d0e3e21b8761012e2254091811f0242374c0dc8def0a6e2c8c0b1835d071e12ac46c85e511a6156414389de8ec3048c08f81211ba60e8c1d683b70772379c6f280170a6e0d741c787608fff056404b88450ffe048c08f81211ba610dc0d98def000a213403a815b0f6616144c485e50bd237c442c885108b210bc00b85370f1f058c14389df0f620f3221bc11f024604846e98def086e004c3c7485f80c620723c7c11f024604846e980971f9637943ce878f069a1d447d386a302b20e8c002815d033206541e8828b054a0bd41538d6d1be219bc539885d0c82379c23380b5070e0c9c41e479d8246047c2138d008f1f047c09181211ba6025c7e58b94886f047c09181211ba6025c009817d02b9025e091811f012e3402218c5310f610f5608f81231bde37c41c483d486cf123c3ee41db83320b2c0ca40978862047c09183671bca05640908dd30746025c42884271bde095429a824d03b6048c08f8de507720564426811f024610dc6b6878f05160a8416782cb1be2216c3ce863310ba204e27283c08f3b2abc54c478f82b2048c08f8847032e06ac16b8ded193a209405b88530bce0e6c4254603853e03ea04bc11f02460d9c6f283b9012e047c09180f31ada10de14f815901f7039406640978246047c1b38de5046204846e983a3012e03ec2138def04aa14d412681db865606dc0bc8a1481f70d3458e80a0812f048c08f80fb08620d9c6f282310242374c1d18097118e0d343a987cd0c0606cc031881307c210dc474857911de17bc17d8def049a0cac0ed81948c07047c09183671bca10c45e18bbf0242374c1d18881036e06e40a7832b10ca09dc56281cd1722223c15e82b510e206444554431823e048c1b38de5046204846e983a3000a106c5cc834d0ea21d4c7d98a9d0da2180c0d981b70372053c03a8073158a16140e782ed145635b45ba80a10f1e0a7c157832b1be20934218478f823e048c6b6841b02b204846e983a30f1e0cac1268def0cde12066f8879d09011e3e08f812317862efc159831704b617e45c8885f10d20a4c13a878e9723047c0908271063b0c740b64b75823e048c6804a2b800a048c08f83671bca106c5cc834d0ea23ecc30181b316e9180e118811f02460d9c6f2841b17320d343a987cd0c062e4426f8f5900460f1c0cc83db032a0bbc1c382cb08ce0fdc6f4849114552e46091811f02b204846e9884d10fe23640318811172215e46f788cf0a6a0fb40f19009173b060450a4603883608c408f81230cda180c2f78dee9733047c0918367172b0ee46f24b9182b20ee41a6887f109a1d4c03187cd1022) (q (ReplayFast.packedGroup 6 0x157c1cb852d050638dc1958a2b160e224c46185e9090222ec58184590871025e0018a0e8097025c11284e5075a048c09085b51c5a2c1c025832f008e000c1e083e31c620a842998a111c550a860908123008e16d4716832f0096025c11284e5160e0f041f18e31075a0a8433680030dde38d471985890afe1ecc3d486df0f3e0cf41a085b106be0d9447f8e2b0bea28ca1f1c527078714b47ed42258542048c09085b51c5a025c583866d0096011c1d18fb1044a0f8c71983c30c8a065c0cc819b034e068c0d9832b0c4a38c42c485730b020f263d587a08787048c09085b51c5a025c7d884db069f2c1c1e04225812e048409185b51c5a3ec426d84b5160e089402342a1824604842da8e2d012e2c1c025832f008e0f941508fb1096a136c112ca0b032e08941e042a1869e13941e084fd0a4e3f6a04bc04b024604842da8e2d012e0e041ed83c90542048c09083db069e38e402384c10786149c324cb29166e40221e1c123024238cc2da8e2d065e011c1d185230c9212ec5058a1d07550d3e29684fc8543048409185b51c5a0e041ed83c91c720cbc71984c1078612ec15086490a4614b41a78e308c93048c09085990b4638d47178655081a23821e1c121024616d4716838107b60f241e144c189821e721a7c121024616d4716838107b60f2432484c11c660d3c2c489348e9f0754040464987b60f0e0238a0b0786065a1e4c04707461684324865109820b3c1538a0b032a0eac27785291129025e0258121024616d4716832f008e000c7d884b5012e065c0cd8a0b1c660f8c1f283c90b42192c329874f0aea029c37787a51c6214cc36f8e2b0feb0d9419e43c98242048c2da8e2d008e065c7198fb1096a38e458682a107921624718852d0316157a312c1890c3e0e5a1e4c8af120618d448042a1808e048c09082a0812f048409185b51c5a3ec425a80470746025c505819505e208941d588950a4e2c9c1e1c121024638e40238a0b032a0bc41d18e3307561e7444a82a18a52149c71a87f51c61089609181210b6a38b402384b51416065417884670746000c24783ab1c5e22542948e35019310342fe40978242048c2da8e2d1f6212d41f3839d07ca329471984370322025c15082af0c8603bc1d482251011025e09081230b6a38b41f2843705e20644719839d194a0f9c7d884b50f3a0ea4404809705620324112c15116b215a42bb887a812f048c09082c9059a025c5ac85891c61012e09181210b6a38b40238b1d044a012c17882a705e60a940ca8d7f064e0f0c1c084b5086e0f9450543c38902217447d80b51079012e1128b1d024604842da8e2d008e065c0cc82fd00963ec41e183db1166217447d8a0b017a130c0688d7e8097048c09082250b6a38b40cc8047032e38cc0d48ca505fa066c58e8381096a282c1f383e5009628f409081230b6a38b41c08197090212546bf83270aee22a441780b31099012e025885700ca233a1e1c121024616d47168197008e3ec41ed8a0b0982193471c8259116218cc45642598c6a18e447c4225808e08940cb81a31ead089658e8123024238dc023822504b214241f28e33086e06441e485290a4e38d471883c315c510de5628437110a15f446744378af215dc43f43c9808e0e8c45b807311d604f212cc121024616d47168fb1096a011c1d18a0b032a20c409181210b6a38b40238fb1096a282c0ca8e370a52149c71a8e331c62184c12c8b2715bd09661e48283050e04e2112cb1d0246048471b85b51c5a011c1ed82591c72225c280839f098612ec2608ca51c66089429485271c6a38c41e186550c26241a112c123024238cc71c8e37008e0e8c46e819503b6068c19582251c6a1954240890a844b011c11281c30c4a13f421b48dd8246048471983a3032222dc039832b0902280c0ea887b107a010c40448978246048402383db1416065412c8b1d1c6e225c2938e33165210da44bc04707b6282c0ca83a3106322541d5425987b62c7402382af04b206a4418884f89ee0eaa12cc12302420a841ed85b51c5a0e0458e80470746065412c83ab112a1464294854d0c91096609181211c6e140425d84c10c9214642d3859b116e38bc71a83cd04b2103446f88970bca238a418c121024635fc1ed85b51c5a0e0402381a9064e0eac25d84c10c92169c2cd8e2f1c6a103441888dd016a04244274b2389b619141df4b1d824604842da8e2d160e10bc2ef8fb0960f0bfc17a8198958b2364481857b111528f646c885d00ca2072515c2f71fbd28a632689ef8ca2166c277479d961a1e741aa49358cda23cc0918121120218cc49a8e3891ab135c5c345b5876e16d2469c06700ca210245ccb01037516d60918121000a16d445c8e330e8a0e4c4f7489583520f2c44a88d3028122e609180030242235c71948ab9452197a3d1c46f07e919a60cb8195027a050445582c911a916d61b78a2b0242048c65283950f4628f4002837b0eb21e7c35c875b0cd20e9445c8023024604847198ca5008e16d447ec52f002a23f22dac407008e001400185b50cae08b40cd889f009a15d406b8653011e17740e180af0b32103a2dac0470242048c7188e350b6216242da85728b6316c429e856e947b04840918407008e146429485271c6a0e94718840d06ca38bc7158401085610d471b83c30c2622fa515c1210246011c515851b0a4e) (ReplayFast.packedGroup 6 0x193422982750d0e13fc086831301b61f6c32e46598ca609d422989770c9a1a1c08c811d122a13fc0868511064a0c4c804898b039e036c18587db0dba196432ec9830c3119663f886530c9a038432c865d0c26318c561c5a10c9d196608c83250a2240244c587db023a24541ec845304ea1a1c08b895f021a196427a80f581ea02a232cc45309fe0c4c32c8a499006260e2f084aa92ef046408b80e109fe1444192831318ce25dc1df8029149214ec80489829493045c08c895f09aa1a1c08e8915021a29144c581cf07b2036c0a687db0cb2186a522c511064a142a4bbc6870232047448a810d0a2217844bb853b0c321f6c06d89c5838e073c4b58937131525de0708c670232144419289c48be3194c2f8864d12ed27168048c5d130716244c5497781c2046408b895f128f03cc5c245f18ca6143427f8321062617c41df83cd0b36193a2f8c653022e04644af832301c217c42fb8977012a193c5c240e189fe0c4c31883c101c1251608e81171232073c4e14943822e04644e280b51305250608b81191491198e08b81190236250405a89448aab02cc25889e48647045c08c811b128e02cc4a142478a220c942aa900881c3141c18d863106aa045c08c802915de2dd428883250a162afc2bc8a450a0e0c6c318835515de2dd428883250a162afc08e892b039e19bc08b89c1023225fc56184b1058e0bb408d894b0d0a04341898b870b5e06ec0a18323140a053c53d809504d2038439282468647073c13880db06461fc42c48662970f141c18d863106aa2bbc5ba811713822b0c5c3865501e62dea5c3c0f316fd2bbe08b81190c7218d45774b75822e04643198a499492271a533c33b0e8f1d0c3a38ef71eb20d2453383f496e30bfc0dd853509552d860e881b096bb03cc6bb4b598532065a5a9c4d708752d46089810f0846027a594c4b901dd2c9e14185cb095d2c7601d8006963704840034b0d86b60f741ae4b05853611cc7f24af5870e0f6e1ed8fb095c70edc7904adf8ec60dfa562c2a9043a07dc0fe85191246065c09f81d105ee069c5ae4a9b880e024a544c2a9032d13a627483be94af0cbc52b4a7783fa09dc0ff4a75825e29ce47681ec94c30a2c0cb4a3385de05045b88716943b00fc1d98eeb1e0a29ca3eec3db0b4e2bfc2d387dd1636100a507c3f51f5218fa493c30d054e2c1c51448df9dea2a74801471b8e36237a480c34914c21d4a47ecf830ecd1c6e28884ff0e3623f41a183c691fb23f44938af31201249e38d8381119d23f638d8381023a0464507871b07020c9418981bb119e2844400819911fa0a2c01a81b5124e3d02508c03500762d02507c03500b22d1a38dc3850716000438d89030681253e7748adb126b06cc57a492784762cf238dc7471eb21c6c23383f51207101c5974901806a2d2a47ec035169122ee1af81670ac11c6e01a871b11be00ec47147398a1a0474288811b06da00ca38dc8df065e143427f8321023a045c08c83131f4a016402b838b0702066c39c848f0922002c009801511fa22cc01d8ba717662d845c788bb1756029c5d7844104be109c120871b151122ce00a850d023a144408d836d116600ca39cc119023a015c0cd8fa5022e2f3c01d8b9f1002304446e873911ff0a2c06648dd8232046c46e48fd91be309401d8491172d238e190831b064a0c4c4a784911681238608e811900ad237e08e8117023200f401a803b169a2e6c7d28bcb019a20041458c0d023a046408d805703361ce446ec20101151ce6000873903d9234e28885070741233e08e811900b1233630e85d6917b168c29148bb800a22de32a87de91670c841928013031d22be163865e9153149430e8560912f066c09748958b3e07ea449c8cd15b522162038201011d21fe2d4829d0c951d3e1f0874e90f709fc13b8162907b0874806477d834e1df214dc47307ed096e195829b04b520c61b48a74905f0ed44fd481187720d941a4444383a6075c582443f888613e421f480b871a0e44316480384ea185a3d9c4e902151e7623983f48ec305940b181fb03fe0bc40e9827f04360caa0d7c45d08aa0d6a0d6c1ad035e0caa2e8c2d50ba108367f5820c8b2f165c49390088abf14c42af464983a20caa312c42307e516d6203808c89030e1c1f082a189b20f1a04bc0e3019901ce0ba80130a4e14c4492804b827e298c0b182f704ee0072023c04b008e0e8c0398481036e0a840cb8097035216422d8ca9b0f6516460098591050209ec3b0813e8b2b06a40cb4591805a164453b44fd876e0ee4739448180e606620aec4b706a901ce02583a302ba06dc0dc8191090201cc1954481808e012c0b98439844604e20aec04b0026011c0258b53032a012c02383a3034e068c19582ef0542004c0ae43e5910a018c42b42a1808e05d4025415982b22134469880682b30564405806f1021056603188d310fd025e0cb8199034e068c0dc832a8097011c1d18123024216d4716804b07160e140ac80970a4e38cc1cd8ca5044b06a450e41598242048c02385b51c5a012c1c583871c660e6c65281a9032e056402f84b70c86165204bc3df0c91012e09181210b6a38b40258385012e08941ef84fc844b048409180971c62012c45e85891c65025e02388fd008e149c09181210b6a38b40258385075a0e1c26c83a31c56025c1af818b100604f409f81a30f96)))) (q (q (ReplayFast.packedGroup 6 0xc6c28383550b3603d42e7852281eb02a403d80bd016e046408b88270236170404740b5815201ec05e8119022e02dc413811b09fe0c6c28383130992132c4ae802909560f042fd85ff0a46193c27785cd0b9e023a03dc11d022e144419280b5123201ec1ec850b138501ee054866300f6250c229810d022e046405a8957095203dc07a8029099613d413a815281eb02a4331807b1286114c13a80f7022e046405a89570952043407a84f502a71ad405540f5815201ec4a18117023202d44ab84a90cc6132423689bf08a6045c42484ff0636141c18984ab078217842ff85fb0c9e148c27785af0b9a200c3b889bc80f703dc08b80b5015204640a9807b01ea132426589bf05c200a207bc117016a212408c831b0a22141c192868b0d0a1a1c4e18029138e402432c84ee80f7045c05a811912ae02a4331850d064211342248451137a26fc4dc82e1005203dc4a2824700f6103c2578b270bf2170c4d489af12820b0413682e90da501ee07b8945022e270c0a9811d12320c94189853b0ab2265c138807b0d8e0c540b781430af206ec4cf4247822e047448c811912ae14442838041008a0eac4dd40f78a220c9407b4153822e047448c8511064a0f641eb89c3137203de2a9900881eb02a408b8119016a255c2548663021a1e1c31584f50fde3eac35a80f51386091c4cb8271015503d60548117023202d44ab84a90cc6038418d85110a0e03d42d784ef12821a9c2b389bb11e2134a07ac1170232255c18d8507115e271c27785c5135209b405540b5816a141c18d8977016a0384326894681b30c6c2838a28816b046405480b50a220c9406c850b1301036605480b5023203644b6811d00c6244206cc0f7015202d427f8325062612ac1e085e10b4203d44a1815316e203620a9c0a90cc6114c13a811d023202d448883d90d161334086831b0a0e1e1c3ec86170b5e13bc32740f589fe0c4c255811d023202d448883d9039e1a2c26686630642043418d8507064a17dc170897312fa02541348b7b089216244f5861d09de2dfc32d894081b30464415831b0a0e129c251898512f6170427740a982a6144419282730236054c4a580f51582114c13a82c5023225fc08e892b022e270408681cf07b20afc05480d906ad0afe08b80f7138102a60e7830b0dba03cc05440f5858a054c08d894b023225fc08e892b022e2704070850d0642043418d8507057e03d4138826904da281453d8a71048e17dc55f802907b2135416f84ef079a1a4456b85e1154a12c42288ae085bf046c4a5811912fe045c4e0810d0b5e172c2e28ab715ae12b422688aa858b054c28883250d1609ce2858abe81eb054c19182bf04e6046c4a5811912fe04744958117138203842868321021a0c6c28383250616401416283a70dba0c1481e8315154a03d450286c5156e0b7c27784af15ae14ec2a984b10d4e05c455f812507b215a403d8a2d008206c207ac15306460afc139811d1256038412380f507b22afa191c1171382046417682e7005217dc53d42bf8232054c4bf811713820c6c28382bf058e29c43388ad681eb046c4a5811912fe045c4e0850d021a0c2c80286dd207a0c14552869105be2adc256844d01ea0532182c6dd08a202aa16fc5af0b862b5c258865e84e7047449581cb039e28141238abe82a7038408e8117021a0464191815301660ae448f827309d613c4276844d0892114422989db13ba27344f182df05c200a4182853f01b6072c0e789990aae278229fc50d022e09c41368999135a172c34843058a1a0c8408b87f90fe219cc2f083cd0b5e170c35842e189fe0c4c2fa84aa85bf045c08c82df05ca26d42fb802884e7045c0a980b3023a247c15c8323021a04641708999039609c41828029148a278434583d90aaa0b7c4da85f713c614fc1ab82710396045c08c831b064a01040218951015606c436d812507a609ca2aac2710c350c161918271023a045c059891f0572043434282e50c350b8608b81530166047448f832301c2043408c831b0a0e17c4170830504d209d413689b513c626b412389e107b217dc014865d0bc217e44ee84cf0ce61fdc3c385550ce31714277465d822e046405985f70052047448f83d90572143408686ad04c215544f2864d0b5e31bc32f87ef0ce21e1a2fbc4ff062617dc25542e182a602cc08b88550232197417082df05ca268c4da80290fae1bce27f83130de51f5e0a784ff06420c6c283832506260d542778659031e12ac30086ee8de712ac56183c08cbb054c059811d022e247c28883250cba073c28589e08d63197c4f2465d82a602cc191810d0be20ae437945578a220c942ab90088be3045c345868913c2091c4f1415382320c6c283811b0be2263c27781530b8a170c047461b83961bca0a9c507063604642f8898f06aa13bc2cd85af022e257c171811d122a20d41918511064a263413a84530cba40244c581cf07b2260c3ed82b7056a0a344b589710b9e148c0a989690a7e186c60a87d7043e1ac40d8804100f5054e19083250262063c0a981988fb7046408e8915039e114c13a86890b5e13fc086831301b61f6c5244983823217c44c78507063625de4f783548cbb0464283831b06aa13bc2cd88350ca2196627f8313014e12aa2f8c1170232257c171811d122a0c8c28882bb0be2263413a845312ee196429d89c50ca6) (ReplayFast.packedGroup 6 0xd9457545cf925e08ec2e6c6ab14da172e49a8ee88b8b04bc0cd8197051613a22e1cf311e4a29d22e0c2310c15164620d82310c22182a2c5c3270b03065c2bfcb010561155e28c8557070d15ce3a3833e888f06ac2234569852211cc0f74567873e144a2b1c2050ab30a442398a5e8aaf0e7c46245558ede1e722a9cf5d095a153e233838b070d14fe80f83f489eb048c55944f382461cca278c03f0ed513b6091902084b70bbc12d44eb807a20ba274c11f1e69134e08a8b9089a3048c58e44bd82ea1642256c011133912ae2948a328953047c79d411382261b92253c1b9167d12865b48fca893f06dc59b40df88a6037a07bc52d01ed03d629680f488a316ac202444d8a5a259a224c5ab1f91038617a80e0885f117c59343d78a6e1ffa1e4c52f10610c0618084e8874f0c043d943838a6e2a0a039c7fb00e50dee1448b0886470bd459143158b5607fa182c5ab03f90b961c5838485c3103449684210f090b7e233841b08090b161f08080857f0b6415dc4bd06a909d61b28acc84e70ee40da8aa684db0c4418f8256848f128427b849e83d3109c1a5416f953a1c020a9c4b706a10536089826d2009043600a85e681c3191426d83c081bf09d430c40d9840a3e7c1f940d18cce16fa054c5350a450266327864d0b4210ba03dc5a3086a1012030c59f044207f202ec18b027900a639580d90132045c08c80d100522e9c03d8b9b0152017408e80df17123e945a0803901c22ecc32786530aea1e94788837d06f60194489892909520b8c03040e1822e0464068802900f602a45d383a30fbe18c406c811702320344014807b015213fc18983c10299018615c806081bf00a408b811901a2026406f864f176603645d3807b015203840868575029b158c31986351551043604c80df0c9e13fc18983c081ef149430e855a81eb149430e855c81c3004408e811b0f4a1e9c36f86fb067a28841af81670065037e08b811901a200a45d3807b173602a408d86530aea1e943d386df0df6004446b8885025d036603d88d2816b1eac2c04061852e01843974099822e0464068802900f62e6c05483a309fe0c8418d85110a0e0c94189850b013212ac5148355176602d45d5859d129a11bc01e8f0c816b045c08c80d100522ebc337807b015201745d38b3507461434190811d0b5e195445b83cd132a2cc4595893d15920adc0218b330b16185406f40998a220c942858ba7074613fc190831b0a0e0c4c2d085990b460d545d983c11756253432a846f164a2cac2bb8ace80f7045c08c80d100522e9c1d1831b0a0e3ec40cc8197075a0e1c0d9819b071601ec2778bab013202d42d088b7176502d608b811901a200a41d184ff0636141c1898baf095600945148bb28133045c08c80d100522e9c3278bb3074622da03dcba70716065c0cd819903660eb419784ff0a2201ec5c783c70a6e026429185251746162480183c90ae502661d1859b0b322ecc0128bae80f70c940cc8313028606ea033c42114dd017601481170232034402e807b00ce02641978507063613bc5d385890cb22e8a04cc1170232034401480a90e560262054cb9b07262e9a04cc117023203440148067174e194c1d187de80cf01ec03384ff0626026203dc0d900cf00a408b811901a213fc1898bb300ce0f0403d86370c6a279a03dc9c91381019e08b811901a200a45d9850706360d5427f831313ca271c31c83c113d9017601481170232034418d85110a0e0c9402e83551766142c4e189e10c6e27a202ec0d900ce01ec01481170232034427f8313095616840f48ba7022e047428883250a16248433681190afe1ea43cf856f0ae20e2c022819b00ba2d02033c07b0052045c08c80d10636141c0548a290a220c94285811d022e248405a8067134902d608b811d124227843368ba703660eb408e81190b021ea43cf856f0ae20e2c022837103360e0c02e8c90815313fc1898653015101ee08b81190a220c9403d850b12c101ee08b811912be255c068802909fe0c4c03d89650c6e2ecc054c64d01332b0c255407b822e04640688029174e16245d188270636141c1aa84ef0cb228a2014c117023202a403d80bd016e29144b08827023624fc27f831301ea03dc01484ab0bfe029c300895d12aa02645bd858916ed00a607b85af01ea02d408c80a900f602f408e8117016e243c522896107b2073c345811b127e03841d1810d0636141c0148a2905ca0d5463389650b12129c15d865f18ba1fbc3f885310a5e1e1c06d8c03186a1124228827104d2134207bc0f50a3a02d408c80a900f602f408e8117016e243c522896107b2073c345811b127e038428683210636141c27780f712ca193c01484a70576319c1728589029a3174229852d079a258a07ac0b5023202a403d80bd023a045c05b890f148a25841ec81cf0d16209c08d893f01c21434190831b0a0e03d42778965094e0aec07b80290c9a0b94633858918ba0534224845108a625744ac8963079a153c2f98522829b045c08d8119127e14340868629029a1fcc13482750ce625544b185e104c103de283831b09de1bca07ac0b5023202a403d80bd023a045c05b890f148a25841ec81cf0d16046c49f80e1021a16bc07a8965094e0aec32f87ef0f0e1134224845312b625744b185cb05c2254c014826d09e503d608c80a900f602f408b80b7104e)) (q (ReplayFast.packedGroup 6 0x1fc60db87f08cc7198c510495b840a256a593c11f14012c9610080d707e2023c052809e95bf08ec720499795be265a3f8c1b90fe12c8e382814a96430e6c01a8f648b6306d42d846ed876e1bb22d8c5b12005082623882088e7f19f406346eb8e7e106c1ad835d06be0eb437546ff884a1bfa517c195051628ba37fc6ff0e412c667a487ce961303cc57d4b058c2610942794afb9fca0fd2577c6df1e92153e2a7834095d7080427a4ae78dbe3d2447ac8f5067d26fe01d89be95c310943c44adf8dbe3d242a78a6a95b308ec7a54ad79f620f5c1c24ad39d4a14947504ac99bee14946fd48d58c160bec40943d7870221bc46a83d6958708fc2414a1987662862560c03f08e23c3a3d3c03f0f4d00be2828b2103c6078401746fd87261bf255fc03f076a2c7456f4ab784fa12ba1bac423140214547c98f49128a0dd41fb49ed824627b2559c3b31ee12abe1dc80749553108c3174aa7813601d2552c0a3017a2b6a541cd0b0a4e355a53dca7b0a4e14a46ac4a7b9a1214946864a7194f6149c5384a7b9aea14946bc4a718a52370a537c5271b59299e1b2893e94c3299c5304a699cbe14947334a678a4e14a476d4a619c3e149470b49e993d23b4a52fcd570a4a357a4fcc9f9127d295676485251d991bf601f84710dfa294e2068ad2949f1d8c4f94a498846048c11d85cd129e1dbc3478f8f07ee02ec0514a45881a27346784a339f2624fa518c2050022170e09185c2945b36c42928dac933f03cc4cf4a298076324a50fca1f03d128365068e110a4e3b52506c5290a4a3832502ce970a4a3a6a4f7ccf90a4a33d24f6cf8f132d27ae6e085251b8d27a62928ed693cf36dc2928dba93cb0e6c0cf804c93073e3c4c149a5823e00444d2851492f725ec30749e3873601324f0c40d0c4927761cd8f6c93b700dc003491b8246246a4e6c93f1e8e18923c2c423081a1e1449f4901881a299c1c58387070a119c1d68900939306443c549c78a52146424a80dd055e0e1c0d3854c938b048c23982911569270e11d894f8e0a1c744a749c18a52328a4bbc0f312ed26fe091890d9eca001c1c5876f121a0e1a4dec39b0fe926ee01b8f8e93730e6c0cf89fc936b3ccc77049af818e1a4c38e49ad8e3a07b24d4cfbd069126961b28f930dbe0d2457e87f493470ee40da8352933f109c051499d8e0a3ba24ccc1210b9a24ba4cbc20513052656102873a90ab081442a498f892a3ec24c6d02f0fe9262e32986f6930b0e2c57d834893071be438e8a7484eb0d2457e827492cf00ec4a280f312cd26060b586f90e0a25fe095866314d125f60d987988ef31ef435d81670ef207b24b2c16b12c91ab62118f931e921ab44a249598eca1dbc798895892f719b42c24973847625ca3cac7950e3125de1488b0492e7028c36886cd0ea61d9c358497184a62b9a4b6cf93102110e60c3843891fb0ee447e496b870e0d9452a49698caa25224b3cfbb00e1259611d814a92c700ec5004269813e028c13480aa92c300ec003895f8eae1dbc358495d88463dbc49f495b8df6256635d8a7492af10343e345c39e76170c3dc40d9881a03620f7c76703de1b344aac0b9014513a614884e88fcf1aec3f346d388461b4a4a9c2ab032d2546206853f88e200fc29f494b86ca283413a454d8a9a193a4a3c4731eb92516211834c91fb108c47e86249287111c19549418366264a48dd01f0c491d1648d87448ad70cfc59c893e8a930d947988a650cca288413a856b0a9124fe211834a927b06ac5ac492b89ee140421d4929834a065a490c41b07ad247e071808c9233146415181ff05ee0662168c29905a2065a48ac283095d031606b80c492270b2418a4911870a136424d490f84a6057a478c2d10592065a462c3e7074122be32a863e8def04bc2ba867b0ded215611d873a8fd7084c195473b9dc21cec38c819b1dda1fac0ca48499e9a0fca41ac2f7003920c65278a6a905f01fc02d482b81da017a413c7570695200e07581ab00ad18a61c986288fff060403f836b005d1fe617f86068acf0e742b3442b8a32145c21581af08011f6615187d88fe73ec457a8b188fe30cac126817d02c5041626e81048fdf0bf408547dd8236046404547db85fe0f022a8c5510c0d1f6614c87d9036e0caa3ecc299032a069419547d78cda181a3e3c2050bf51ece37d86bb0ee11ea610287708a9f153c1fa47a788e20df23d2c6f90e3a1dc63b8812c8f0f146428b860b0c0e116c270843a8adb3d6431240d9840a00441f980d90eca3cc4532812f0ada29aa3b8c16713a63b822abcfb115ea3fcc2ab476b84a607ea3aec7c701551d1e0ea81ba8e670f8402d45cf8242173a397c4210f1119d67d88af50aae19d41e347018832118404546f3896612ec1c346e583ae06ea36dc39306ed1b4e363876f0c5d1b1e01f80068d8b121422046b59f263d24358c34d0d5b0eb452946a7941a0cfa348c2ab060919c659c834a8cc7066c557465f823e154a32ec3ad07910b861b282e08cb7123c58187dd1f61196625985128c731d741f946378b823b8231ac01516f918ce36680a08c5311c401f8f228c37066c5308ee28c2f0dcc1fa4615840a2b62300c2a903f917fe1c984ac8b8b004410285c48bf7004408f8f3b125e12b433f86fb0b7e15b409745f78caa15d22facb1b125d17ce1b28a308be311bc7ae45e782d6) (q (ReplayFast.packedGroup 6 0x153a2a9c20101251536197852d0f6214ec3eb85270b421074091854d081a25e4564454d8246154c4af8f5d08ce37541c38123183a327c2238a23051615324afc011132d154e091855315911f5e19783c28f1308b431ec18b2019158e30e8599052211cc296879d0ab21da43b782011f4e1aec4668adb0ca608c43eb863c82ef0a447528563081a1e742ac876f04021aec56d900d047605dc71d46e7801e00dc44940a98dce02a429285270f123b4470589571d9d1e2629285270a3614b43c48fcf1d7a37fc2068011137d1e263c4812312be1dbc4bb840d1c4e25e6008896292ef0fcc4a3c41b0c691e2675e8dff12ae3ae2373c6e70151158e6f985631d491b9e292852d15aa0a4451186e7128e106c01d897681870a44239803b161102a6061840d0f12283c4bc8ea91da20cb4054497995e614b44bc4a0f941e3aa4768832d014d283e29689790a5a04d42cc8e6f007603cc56c81b50e0a056c32e807492f330ec75e47898186103420384730522288c3c487e71c9e1dec75247e78b322efc61b82010ca607b431fc7e70c7d1e2620e82911446101c29681e50f12106c4a385990c3a2efc305860504ee2e824a3c40d0c6a390a3c4c47312f1030e29687890836251c20e80c31721107e0398dfe883b0cbc07e40c3883e1074091847305221e742ac8a0f0ed21d943b7868705821b8c53286bb15b6026c4ed80c2928f1e2420d852d128e1b9c5c8c6351d512c4e0918f5d17fe29b24a3c41b0dce0cbc29680a7128d257e355895f15b2378a4afc12300222c724a3c123125e1ee47ae86bb14ca119c1c3838b0682003c4a38b911805251e31a895e8dcf048c4a340c395f6030c00084b106820cfc1e786e68f13048c3c4495f9c8e37fc30a8ebc919b166446645878b0e257a572cf931309298e8018abd069127d65cc8cc4930308f40918f3909ea3e5c7768ae490931084424495f9dee3bb41a489f502912566008827586ca26045898f9304e91736210823d0b9a257a434c22d0bb918ce0088958894f21a43fd817514c6068c25340ab815618ca4d4c5150c2e2802001c00300023d7419c8f0c932306d44d4493f884608fc0f783371886257449f871d0ea6264436880bd01451e5629c852283df108c11f8c1503de02fc05d8795132107be21181ef07ed31460018c4c9857000c6154be99baa2fa41128ca68d83166c3604c2d9bf630b41128ccc938704844e1493b82422802424c84907e61d9c3b78eed0d762b9449d4c4f86ca05ac1054c4d8a2a3e4c210834b066e1e22572c20103ce2b92424c42110923c2a625c4550c15312672f839b195931161cd8cb0894f129c1954c418ac207842854931845a24c2601cc031881310e7c98f49127e0cdc3124c2b884614543c48f93185531061128cb492ab00fc23884ec8beb17d411d8f3b14da1b444aa4c3d808e2c7261dc5990269276e00789da809714c40254c378b3218742ea4c35844a333a054c599015130ce6fe876d047e15a2617c5a50a5a04d2615c337127d276607989d89853108c559c46f15653006238803f1eba3004786497f8d5625fa013c3b3004d309e2398ea8984b369c29f8ea6984700ec6d34c1d801e307260fc121023e35aa60ec03712192cae3638b2a98370a7c0cb4c1988e22b42595c471165528be517819693eb059c4fa45cb847a048c79c85cb125d305e14888928f1b109420688490f193056212823f02461a8427686d11e4a028c05e8990982708fc21285688e8308fc21287408b0f161c2c146c1884a08fc09186c08d4b1a947a54c0f847a3d2a605c47115452f6e21283f304762f6a602c395195d300619c8a0097ff02fc50049ad935a048c7c74bfd81e6031a5fdc40d17f3048c29f47c188e21f043d348938246224a47ac40d11e92566102895914a5158e206856295c700f45714bf588e2394a5f9c395190525fe0b5897e97d713841e04b7f847e2dfa570c23b047e396a3b9c03b01e62f5c35046c195c213d427984070ee50a5e23c86c1052d2f9e23982910e7f00ec079873f0d41235646a8604931708044c546398f32109431c4be5884a08fc0918f3b14da1b447ac87ad017a0fda5f1cbff044a32ca5edc7670ede3bb435d814b126624ea4ddc00f13751dce3088772948708fc5214bd78da2028a5bbc47316ed2f4e1488a98979b3cec5e4c7cd09052f16212884913212e9e3fd8ba6978716645dfc61d0bb5229e4538198970b2e146cd4bbd8352195a5dac39b0ae9277600789dc8baf35e420686ea8b971aac2e542bf8bb60afc2eb4bb1854a064a5d6c0f3175719bc42e4ba790d2285c0ba8a6302c604fc0e882f7124b21ec195404b924a05dc0254ae595ca052a5d2c87b00392e8e5f7822519512e8617d8256973f048c5c8cf5117212e6611281a911c12e561db9026972308ec27a893302952e1e090896296fb1aac5be43fd8de60ff25c2c1b50f312dfe67d823b1b192df679c823d051613d40cc8af7840206cc57b813e96ef0a4434f4ac9959214a42938eb28e8b11c401f83930e89270e7c789c28f0708ec3c14b75835228bc2ca4b7181ae03025b4c00f1941224e11d8892967f08c44494b2780222c9a4adc95b023e24ba59aceb10a4a3ad2599c011023e258a30bc0010dbe3d2430b83408e8b1d141a04b31876e3c52595c76f0ec618bc20d835d075a2b42510c495070d) (ReplayFast.packedGroup 6 0x9a424481c10dba0a34185420f83de108c00181230156376c008896083df28d40f7820f08a703f428f851b00122e9a0f7c20f03de02e4008800f09e206a42ca8195051606cc80c8e3b1c821bf422944f183de02e40078123198a0824665420f83de02e400881231be608246fc41ef817200440078003083a07bc10785cf1c8a2c1422941ef8172003c008841d03de145c2e78be883df0cbc05c8011001e000400181ef1fb603cc27885af081a14ac2e78ca70b2a0a2c57d84670ce9083e71f820f06d107be05c800f002213c420680c303dd13c62e7845397d237542948e4283df391c0f78369847628ba107cdf7035233220f7cdff03523342094c12300761a8479286d1080e03cc1b440df87d224da001c1290002037c2988003030202f41188423142a06cc07980a30d9e3ecc55741718246260a094c0030246037c21180bd04621dca06fc53b000602ac06f812902e2149c0078be30316310c11f813f0e3a1f4a0b8c011024631346f0412981be000c09186d30a7602ac0f78e5108462582055c0ab1491037e29d8003025202ac00880df02e214944988dd715521da43518ac11bb905c629d80ab0022003c0b8852703160f2c6548cb10dfa32ba0b8cddf1bae1bf46ee40df800604a400780110a7602ac19780a702e227843b286670ed21b8c3b386cd081a178421180f30146027c11a80a5041e16f406f84530eb9083e000820103ce2dc40454171996202a46ef40ab8022108c11d8c430e0a1c74774814b15b63b840df828d04d605c4388870b0dba3fb410789e10f0a1d9c1b180aa825300ec09485990a4a14b409a80031492048c3698f8f12361c742038bbf040208b40f68dd705161cac32344898d521aec226c1ed013e10c610080a50121107e57e833c8253000c094841f081a00ec48d441f82461b4c21185f51c9d04a6001804b8846048c4b0400380961dec05c8011001e012c0018431089a109411f8569083e04a40918073181637ca226c425047e14ec07980a30d9a1d9c1f9840d159230b2218c0731bf90da639f8697164a07b20bbc12317cd04a61978430817b14c40c081288097000c02580b9001e004451a8177084a08fc2b48be5017905de6678bbd1bf903e6366876707ed02f629286c11c8d02e60918962809728d407c840d03ca000c12e804b0022003c1f7843f016202e4212823f178a0fcc549828b0ece1b3405180bd01662a5c4ba84b30832117453e8197066a0c9c54240b99bfa333c054c5271731012e07c840d000602c4091804b015210945e283f30ece1b3405c8c0b1c7502e605c87ac8153048c612404b8096000c07c80a907de10fc20681e504ba02c40bb8425047e2f142ec828b07160e1c24489ff136602e605c8c1482ef000c0918c311bfa149c60e8c3481531034054878d12be3a9a07cca35000614ec75d80f9159237ec0bb800f0c6d05de60a8037185903e611f8425024600443b9404b946a03e400181770fce012a07cc00302ee103407c801106d2149c0c5813f0402156475f8bdb1c8d03e600180f886d330cc6ff41779d76304c75e40f981f210344df4147881a257a07cc1231d762ddc75e404b82ee3aa2001c04b00061874292852d0302285407a856107d2280a025c003009603e4008877b028d03e6001804b0a5a048c07c80171655051e0a386fd00e637ea0a3c0731bf103e602581230c52048c4a88eb48007000c02580f90022051c1b4852508990da61b4823b0f1237521b4c5250b420da41c98ac10f821d7c2038f250fa62efa1b4c525126237e20a3c04b028e14b41b4414781f2004402584f1028e390c37e8e4089e314ec2938ac90dfa37e20a3c23b0022003c02586e70dfa294c3b3876f1dda1aec7708adb04020a2c0cc81b3028e059c09f8df881f3000c02580f90c3a14942d0852d03ca048c4aa853f0836101c7fd860b177e19dc13b825681f3012c278804b0153048c4a8803f1c8608ec449828b01f2048c01f8a4c8007012c054800309e314b44a3895486d30da400a84f08153012c31980a9000711c400140a9815211c401f852d0a762fec56487d70b322fe42038bbf0b2208b46ff40a988e202a43c1852510aa158c203859090ab14944988dfe8f0714ec3f38ac90f051f9e37e8a530ede1aec56f8adb05223ae23c1c00f0dcf37ec31bcccd03160f2a054c03f02461b9c4a880a88b2314942c846338a5a012c01f847100221e0c31987d70c3a166429281230fce101c5df820112aa3e3c20d871d0c6d1f9e0f283f5187a1dba3ebc1231d7a0a440c08013167e058a3c1c011007e18cc05486e78a4a1664238803f17f2101c5df82010a9a391c2c8c2910fcd1536091878281533af460b8e42809702a40258ab1089b0cb41e1404b8152153429d804b0a4e2b4c75189571be5012e054854d184214b42268df30b2238ec7ed80090095164611d812313ea1b9c4dd828b0e0a1c740cc8af71dc1113600880a90a9a168429681231fb600243eb803b09a21a54350876f0e961f147988f250b223a942268407177e08043b8444d8c3a14b46108fdb0012113400885a102460cfc1f98ea306be106c59080f70ac2182c66281e104aa250a2c8c40d040a16f41f985911dc1170620d85c08faf02a42a68e3b047600442d087d71d4a21542038aeb177d21560088b128faf215471d454d95f215322a7c76f0e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e429810f022a0bdc04d80790106011c1d1832b04c6084413e8279112223dc08588f903960aac0c8813b0a520ca20e5c853008e2aac4568595016620cc0e3c4c501dd05b617b804707462b14081410b823e048c16085b30419026e0e38083008e0e8c0e5809b04920cac47880470106071c1d181cb013609241958299022a053c433825300f2224413581cd008e0a6445682b3023e048c5558853021e0b8c0b690050d02042c14a88330c620b6c1c4825911f505b65c580f316cd026e0e38079022a020c02383a3023e048c44e824310a60b9c0e7829903220cac439826301361ca439383d31fda05b444882bd040d05b6131811f024209fc0b641cf8486214c0238aab038e020c45680470746047c0ff81f70b4a16a41c488fb039e0cac16982d5106609640598d7c8487071c041804707460c740fb81cf04320caa0e7c213008d072e0e38083008e0e8c0e58853039e090c195824505520fb2122c89d008e047c09081ff03ee16942d482831bc20c0447b85e511f5090e0238299039e065c0238299115a0c5c44e811f02422eec5db81c700f204541d1801d04ca22420e7c1c70106011c1d1811f0242159422888e51bb2073c1958299039b40440e641cf808e047c090824b19fe10946f041cd81a6040a0e5c047023e04840788aab0ce9071e08a8047023e048417e81b9155619d44294079822a020c0e68815039e23cc12181cd102a072c4338115038e21cc0c88269048a020c02383a3023e0484361832b035607dc0a7807919350916023827f048909a608a81cd102a072c433808304d20c3c8054269839a20540e38873034e04540e788f301060e8c195824385fa214c3e580651195073615b88f3039a090c433424584f207da121c8050036002a08ac88304d2205426a811482db05b4433409b84c6011c09181210486091404d80950bc2239440f828911ee179447d84e10be9135618e819887db0c3c081431d808e0aa47e142b781060ada134c083057209a444142b99f5e011a134c26911e60ade1f6850a84d315e42bd88fb11962c1c40942678552034a085c0b305720a4a041c10b102a078c479808311060c4402385790af623ec4658faf1025042e188826702160e9c31988fa84cf020c441811580c6214a041c311008e0744317808311f6254c1e040ff9bc219bc6f14083862218bc0e881d5102a074c43381d711e61a2c31a810910a60bb44398047010603fc40f809504d2227415e82b70d82224207fc04703a2075440a81d310ce075c479868b022a21cc0de86a501fe22441388267113a07c40cb4271823e048418e40ff837a047c091826b1fd1020e1768815022a21cc0de811f024209c440f86a501062244135831c810721cc0de881505da09c440f86a5010613541768115008e047c02181a10e261c54378900501fe099c059889d0d8307c445646a5857a0b0c4488083810620ca138c047023e048c090827104d205b415e82b70e122244456872503e2090c44e46359512011a317c0470c6a2aac273862e8c6b074c0e881b7008e18d44298637023e048433acc1f01e633fa31bc21d027118d618881028c5f3ec431788ca8c67139c465857d1106075c2bb88f28c5f011c1d18ac51246047c09081b7076e375a314c2a9032517de0f180808beb0a8c15583be8957167c10f81fb095607f22f9c59d0805176677087191dee07a22c8c011023e17ca2b4c51d09770e1c20184050976158e22a87f28ab312cc22a84d70a25155e3bf85da8a9f00e41ca837c8a8b18bc7e087a689e3033426e80d289a711cc39f44cd8836183a25ec1b31245129e09080350d4912260c5883c88db10342a7444d845a1c5a218c40d15dd102e57a84c307550f661cd85f6852f028c1fb82e3099a0a5a1d8c03d16610d5e29a87f08617004c25343098242268a146c00f137909a60e584d284730cbc7e2423580262e9a117c53512e1083e18f84bc83df149446641c18a4a30da0b8c33114fd04a600987fe8227168c3b540c38a5e18d205fc0d505fa06ea05dc281045d02ae07880d4813f119c06a404b814210c477040038006114c04f4003813e012c0f784230176003c001836514ce1e144ae8c430ea611c438e86d1154a08ec6548bbd1c9d000e02581ef000602ac7258aa90ed21a8c5608e5e8177027c02581ef0006048c3698a491c960d943c289f91c9e00dc2948ba2813f07bc211812301860d9453389cd0f0a25743a687510ea61d5c2058409127e11b43328fb30da23c944ed8aa5046a02ec000809e8177108c4ae89cd080e048c4fc80bb017e1132061c04b03de000c06180111c062aa43b486a31582385a061c04b03de108c00181230da6380c01d8773123604a40f38170813f2d4421180f30186027c13483b102260c242a2868b0c59012e578801303de108c091804b06ca299c4e6895d0f0a1d343a98757127e119c53286d11e4a276c552823512d6000453387530da21d447d9874d0cca10241b28fb1075a030e21180f312ce01d404f81c102260d5c1ec85448097000c0f780ab17ee083c1a1804b0002003c65682250b2a2ef41458e61081a03cc0618afb1cca119c2ab404b809607ba107c1ef0846083c1b28a67139a25743a687510ea61d5c203840908ce29947d986d11e4a3ec41c38b51075a0e2c3fa894b00022a9411a823b04722eec079896700ea) (ReplayFast.packedGroup 6 0x43c1558839008e0e8c10e8093141212cc045838108c222fc289804507c22062032c02b021e011c04a82ab05460a641548079074605b4032832b0422045413c812302fd077643588770b6621e20bfc047012a0a8c14c83a300ca0cac03c82a90556043c0b6802b0422045413d819503522ca4045406583ba011c04a82a30552043c084802b093e068c03c817f06460aac14c812100c9077659b802a82ff00ac023809505460a641d1807905520aac087816d039e0cac0d1817e839f0844125811482ff065403c809501c2011c15182a9021e0424155802b053204840c88173037601960e981d703aa03ec09d815302fe073c1d480651011073e0798d1c82ff04846c481cf02fe0ea209dc21f0a5204ea0bfc0650aee205a015c10f008e025415182a900f2047c090802b183e04240bf80e1039e33fc079884d01f615f43728840839f217446c8a3d00de1d1c445417f8056047c0908cff012a0a2c02382a90556043c01583ad0546042408f81211bc6307c00280f31532031c34987e50c8205fc1ef81e082ff0254145804705520aac087802b0546042408f8121183e03cc6f18005018e1a4c3f283ad1532190437086bf00e206cc0ca8579126e0f920b6c245048d00ae04a8079162a00ac04a80e100f100ae0878047012a0aac151829905520a2c03c83a3023e05b40d98191036e0cac12481cf0056005c0b1887b02fe04542cb824709362b5c1eb84b7075a17ac6bb8a991a15073e023809505460a641d1816d036e0cac124810f05560aa403c81cf0936084c08a41cf8492140428184b3096a0f1c1c282470b56100408a844105063b920b6c3a3094205b40e7810f008e02541518299074610ec22085ab04a6044c29a860702be0a0c36188ea82db043c28483c702da06520e7c10f008e025415582a905160e8c08f81c502b20eb40e583df07c20f741c181dd039e343c6bd8a9901e621740f0c57910ad077647788810af223a20e7c11f03ba073c68841dd823e109c6b78bad1bfd072e25083c6821f011c04a82a3053201e41d184d909b6137408781dd022a072c124832b036e056621b8b8302b1072e0e5809500f2136426d84dd021e078402382a305520a2c60f820d0329072e04a807909b2136c0e541dd812a01e426c84db008e0a8c14c81f30322011c1d1843703ba1faa0f9c0470426025403c84d909b6137408781e1008e0a8c14c82a905160e8c1958195036e083460f41e1808e087402382a305320e8c08a81cb027209e419581d303c210da0e5c4fb032205b649b8436821f01e426d84d909f6011c04a82ab0552091c1c2810f02da0c7c10881cb031207cc0c89009086d07ce087816d00f21364023809505560aa41238385042207cc0fd810f07461464334416d812a011c15582a900f2091c26c8385021e07cc151829907460cac0d188eb043a05b20f9c04705460a641d181f1039609e45b188ea839713ec27b8a0b027105ce02382a305320e8c24f832b0492011c15183a3039614640f98669027e06440b983d083970e8c0238299054607ec10881ca821f01e426b84db008e090c08781c58b4a094c29a860e821f011c03c84dd0486136426d83a3012a0aac154824715ae047c0878d731c2638545d68d06821f047c0878d0f0db237f2087c07909ae136426d811f021e1db446388ef0afa2202087c07909ae137426d8047012a0a8c14c83a3023e06440db832b04c609243b6885111de21c444c810f0d0a0bb42f283d505060a1c4478865057a07141384243808e025415582a900f2090c1234259850607ea121c047012a0aa460f807909b20e1426e84db09f60a8c145820d02b206540298592841b047c09081b30376075c07f8cfe81f7217407d884c81ff03cc54c885d01f715dc42b40b385a20c1204ac0b300f20664121826b04b2083408f812119fe18c4023830d05ee0bfc18a81ff1bb2167c2d281531bc203fc07d8425114a23bc04a84d7087a116c4114259833209ac08f8121016609646f14269803a254a12cc199008e16a412c82f703fd09660cc80b30419085e08f890b11462084483809504b102ce0238199037206dc1d180b30656092410b42598bca343a059c04704b209a405942b3823e0acc14a890a81f72de442340b3833206e403c804704a6177c059887f01f30b645ac40b3808e0c140cc81b900f2094c2ef8231048609ac08f81fd0b3e03ec0598d7d1c2a38a468880f3084a03e405140b381660ad608f82b3056a19546868bad1c490ad608f8d0b1c422d745d542b39aee19546bc40b3823e065c16b82d91076216c48588b101660a563378d7a8527011c1088249039909ae023826b03ee07f428c86d5027d09ae10e804684d30b4402340ff823e048407f425985a207da122c49b096a0e12121c19905fa218c03c4217842607da106c1bb03a2065a0e7c66f1116217c42e41cb893e0caa08ac5ab03f5026e2d281fa81070a8c0cc4079808e026c03c8083042e073a041c09b008e087403c81cd01060e8c02382a30656026c03c8115032208440a0814d008d05b609d814d8a3207ea03cc09b022a020c02383a305ee081c195821104f201e44568123832204e203cc083022a0bdc1d180470136081c195827d11ee1a240b68853042209ec40f889100f2048c15a82e3029a072c3408292840f0a643d741cf853207da0e6c1f7008d)) (q (ReplayFast.packedGroup 6 0x47c00d8079012a031c081831505460a642338065022a17440418045074614c429a8537071210bc0118043036e0cac14082150a0a054407d82b5042d010e03c8095018e011c08f801b0206011429b8023000a0c5415185350712020c0ac4005823e02540638079000a35c46be8109008e006c08185ab08ce1014587804504a6020c1d18295076e217444588d900c6137c0e583e110390016023811f003601e404a80c7020616ac2338405161e01141298083000a11d468280f302422172002c109008e047c00d8079012a031c08185ab08ce1014587804504a6093c12482310836020c1d1800517ba2f847148e0b1a2203cc051885d10821b3c368868f05d61b8c3a987cf1dd617b46ff8537002e058405b828b053207c45b180c10656210c41f82c3037a077c1379005100e1c5402181a0816f011c00d8467023e01e404a80c7020601940418305108e02dc0448824824311d43378e0882130114023824f04920e8c0db832b0532047c00d8079012a031c0598103820635f46b9846f1ae1040e7f7847508e63802041c095008a020c0dc81028107011c04a8083020503fe3b684231bf9031e022801b08ce3ec457a80c7065e3f3c1e340c78036119c02380c7008a2bd41c38fb1012a01e41d184f709f2139c27283bd024203fc3ec83aa81ff011c0e2846708a2092407f8283051207ec2cf844a81ff119c0238451023e054408480ff1ae633a414a842311dd03fe08f80fe8243011c0228123074606640cb8af102ae07dc109801c821335bc2398df4818f006c2338fb109be025402380450246048409d81f502120a642d283bf0b3e0e8c1c380c700f2047c21e850108b20d440a882b301ff11cc68380ff1c25054608f8e291afa344407fc0f301fd04ee02380450246006c2338fb109be04842d2851d07460e1c063802b15ea02540cc8197064e0f1c21e801708b62e94047412385463f8a090c3a3008e006c2338387018e3ec426f80450276048c14182770242204c772843c8247011409d804702460e8c00d8467070e031c7d884df065606dc250819903e2048421d413b808e048c1d1801b08ce0e1c06381fb0492094c21f832b036e1282091c29911e207f2090c4590746011c00d8467070e031c7d8804503f607fc16882a310263b9421f84a10a6e005c0db8924821f057c361819481ff211442c85e510b9031e2d580c6808b025403c801b08ce011c1d1811f0242307c6f1847508e6375c0228dd8818f019457f8562812b006c233804707462aac04a80c701fe0be4087801d1511043e4918046818f011c1098095808e0aa400d846701a62aac03c83a3023e048418281f705f2248c0cb81d105ae0cac1248de31bb211bc6eb88e71f6101e602383a3158a01e402382110246025413c8138812b01e408780c7008e084400d84670746048408a8095070e2bd41d5814d0449048e03c8317021e031c0d480ef008e084400d84670242048c1c38095022a09ec04541238352282c1ed83a4821f05cc149410b9c9a0e6c65440c7808e01e4108801b08ce031c1c386f30986024a07fc0470036119c55582a9074607dc491819705fa007203cc047074601e40d181a706560a8c07f82f7043a073207fc083008d01e6023820700f1031e023801b08ce048404a85ab0fc1025604a8e5d1b0a11d47244095812a11cc2378d82812b2fd46c74079808e0e8c475863680cb16ac20140458b5612ea015c6f30ac5006e02383a3024201e404a82a905320a8c155810f005601940b6801b1652031c02280ff0656068c091810b1962399c1cd85eb03c605fa085c02b008e02541518299074603fc19581a30215048e0158047012a0a8c14c83a301fe0cac0d182ab00f2054c085c8eb027503fe023809505560a6403c815d008e00ac1088079012a0aa4155810f00ca031c022829900362ca40b6812101fe042c08a819104f204ec0918e668217011c1088263024203fc2d581cf022a0c8c13c827d162a042c39a8c451ccd042e460882d111a21f44618861117e212c343811105da06fc08540ff893612cc04940c7805605cc04a4045808e0254155829900f216bc0a982a900362ca4087806502da031c07f80450bd60f7c1cd85f702fd0116023802b012a0a8c14c83a303460cac06380ff00f20aa4155810f00ca05b42d7815300362ca40a882c5008905460238211073622342d988bf0512022a022c83b1182011440d40c7805601e4023809505520aac03282990b5e054c00d828b000a04846458cb5195e22bc32a87e50d26031c09181910346222403182c51035048e03c8047012a0aa4155810f00ca05b42f5819507be280a00dc079008e025415482ab021e01940b6802b0352017c02d84b9093a2bc410e801b027103fe0158047012a0a6415183a302460cac0d18195008e0254151829907460cac15480790242043c6c4828b0366075c08480e101fe3472091c123008e0254154829900f20104594802b0556043c108827d0512045424d84b3011d048e0238095053200ac15183a3024605440d1832b008e084444f80470422048428c852703f6397c12586131cd1054603c8047012a0aa4155802b00ca0a642d781530246010459481510e9e06520a8c04702a216cc10e81dd101a010c414417f90da203c416416d896a0e0424e4123808e0254154829900f2010459480650056) (q (ReplayFast.packedGroup 6 0xc941898633043e2e6c5d9894d08de189a10fc5f1043e30e431a8c52843f17c4121821f08e2311a319c4ff0a0e127403284070c6518d623a82428c67003c106462f9002046a112c11b10020892306c4230a85126e007838f806e0ca2112c00f042e046c27f8507062618bc5d9838708ce126c2d58225078218345c784a70be208c41208baf0a660e3a306c60d05da2eba112c4ff044a0e12317c5f1001e17d610b83870bd7119c12145b58402225a272c4250a85126612980bc88971ff45a142178516046c3fe88cf06360c94547411b822e046431788ff0c5e17c42fa852f0e36046c2f58c0d042e2fbc449800f0bda2d3210bc49901f9046e317852f0e36119c3198217048a233c5a4800f0232046c2da844a842f233c27282170c6a003c0088b428c6b046408d8007052a1dbc38e83f5110a07b2319c62f048a14bc05888cf18221c6c471800f052a1c7446e81ec8beb18bc08b81190bea1c6c06745f58c5e17d42f68a350a5e2d2c23385148beb18bc00783950bea189a317c31306360ac427f8507005212740cc81b3070a0eb42f8862f172618cc4678b488c5f0c4c18d82b109fe141c014849d033206cc1c283ad0e36119c31a862f0c6f003c19446358be20e141d68bb3119e2d7c319c00f052518be46785f117a62d02313c4d306f917b62f688ce8bef088434845f1823a04642fb85f11679183621a81c48bef003c597840707b62dea1e8c00d07a117d6233852e8be301642f6c12111c117ae248852e8bcb3bb414e45df8b520aac0ff45d185560c5224cc32f0662091424c45b3852a267224cc4ff0a0e0cbc19884988b2f101c596457b9f0a3ba22bcc3b7183115de77682d68acb1d4c3e687208ac73d6415c45579dee0a72096c0110259150e27583f68a7f0a543c0452f822e04640674515876a0c02282c28b115d13ae003876e89cb14342838419165d1356003882689a71a8c16244c58e421f3415c44c38692001c3ab424589fe045c08c8507019e033415784968243234c19781211f6213fc288800b002a0f1a090c19b07161c6c1228011023a046c10882d106be3cc45258032800b001409044bb800a291a250c0051719127e002872e889f00142274479800a28ea230c0051351112e002890c887b00144ed4437800a2f32209c0051375103e00285f087f700146004209800a08221f6c00513b90f960028f6687c3001455143df800a1dca1d8c00507610f6e0028b2087af001455f43d5800a26e21bac00506e90f4e002898c87a3001432343c9800a28da1dfc00516390ea600289f88747001429f4389800a1b1a1c0c00515750d4e00288b686a300143ef4329800a2802193c00509d50c8e0028ae2863f00147ae431d800a237a180c0051e290096002802485f700144fe42ed800a1a7a175c0050e190b9e00287b685c700143c842d7800a189a168c0050d290b16002869c8587001435042bd800a24ba15cc0051e750ade00287b8856b001477a42b3800a145214ec0051f2d0a560028f8e800f00140034293800a0d4a141c00513f509c60028ab484d7001434b41c9800a0722134c0051e19091e1dc834c848b234c2888507141609144598af0848b14442838a0b048e2ee4469838107922f1c134850d16ca09c41228b8904d6109c2118bd90b462f3a138c3fb16a509ae5b280f307922f1c08b83b913a109a613588d3065e09a4291426b800a14442838a0b11a60cbc0cd838b0a1a13fc08b8bd11562002c5b28bc7116614945ea88b717be123c24a8bcf087610645c48423081a2762134c2470a22141c5058321064a09a42968533031e1ce2134c5110a0e282c469824717720cbc5ec800b002a2d945e382638482109c1394247883a234a122c8010b9e2f02121c0050e7d089628883c6843f00142694217845a1f72108c0050f2508360028f64840f143408c850702361f74046822d083107e60028ace83eb062c2b0414d829a04fa0f9c4df087907c622f877e83c3149c0f041df8462077a0f1c365209107868068b630281077e10e811483bb119c34141d784a6244c08941cd8a6a243a0e5c53504a6058a0dfc40f13be117c20041bd877216120b1c16303a60592087c32902ba043c1aa41b99f4e1f220d0c45b08c210020bfc459122905ce2d2876a80bb149c02e416d853a2c5a0afc15f1b3a309c74f415f82be3abc23a8d9e82bf11c42378da882b318ac346847882af004c12b415385de097a0a8c4c509dd04ee0d481928247068c0c1813c8243291c591411f83e21834032410f882617ca084c11f0d3503ee47085130ace20aa07cc59f0a3e00243b040c784ee254c41a8fae816f07ac7768ef7084208f42a1892c812b092c10981fa8107149420b85f30b3a10045e184d70aae1102023c08b012212fc07740458b3e07f2021c52f0a45006e01d8bfc800b0114002801b08ce011c15585a90ca20e8c021808303f20bec0cb86490331020e00282b90086001400d8467008e0aac2d4865107460bfc13440798556281a021c043000a0c3c18f81bb0571010e0228047000a16a415583a3008606e40db832b049207fa022c047000a16a400d8467055603e43274043808e3ebc002c01b008e0e8c08f8079012a01140638103000a045418a82a30086043c0238005023e006c03c8095018e040c18a82a30532045402283a3036e1faa021c047000a) (ReplayFast.packedGroup 6 0x1b7c7a488f48f830adc2c48f9c8f73168c202477f86ca0f4c57282b28e271dfc0d4800b00ba347400a8d1b1a2a0d940ca81b30e251ebe18981ad0307060c09c47ad9a3a004467f87ad0f82017468d8d190f5e04f43dc822904460f423d6c01119fe1f0402e8d1b0f5a345c51a8d1506ca1ee411689011a3d1f060088cff001e06a463b47b9802233fc31e8a351a2a346c3dbc96d05651ebe28c800f18ee1eb468b8a351a2a0d941c082b308363e4c20084050692104424283ad08960e123d6c77f00020e4c35090431a291dfe3d683311a320cbc68b8461066234641978d170efe33ac1048d1c8eff1eb41978d17056e0af479886bb0efe31dc01c83288eff0cc43bf8407155a0804110822d1a2629d467f47ad8a36003c0088c77173233fa3c9c22d01251e462d285928f1b0aa40fb472f8e961bec3a18eed029604b4118872e8d3f00e41ca82e683570c5c0d5869e8f0f005c29b816080af038c02b470d8e1a26223c1c46f0391131e1578797098e035235cc6b914ca01341a080d71535131e17e84c68f03155c0f4477f92723462321c64302b910ee27d850908751dce3fa8b3915711dae01c82688ed30c540708608863b06d418e4765890a1a5226ac36509a9087e28c821e8433182c30382f517d505960b1816510f6191a0b6c21902d91d86071808a8ebb105c29487558b3a21a23a8c5170a3a176a1edc00f07b51d3e15983b90fa91d1e1c487628da7119c18f435b8a320d661b286d3157107ce1ad81f306b11cfe27387ee8e73068422543ff880e0ffa397c201112912fe25f84188e53088444a440f881a103a393c21d1ffd1c9611081728e371b8c15a471786f61e1a17cc2ef05f2033238ac64705fa03322fac3650be9176611f85d88c27184c213823f143d1c4e1dc8a628e230d94496470d957a0d3226cc03d17010d762d486fc8397169404a801302e614d412981cb03fe191c0b241af86ba2c3426c84b3035e0c6a385c1a3160e0c4a0a6c21d0299012e3688f250095010e19680428e130bbc0a0813f04f20caa380c45f189513ae27583f28dfb0aac2b4c1fd0ad207fa216c5a30806100423d842d06351bde2738a568de30edc1ca90268ad309dc2b481988dcf11d413442558a6e2b1a126c24d04aa06b2372c6f902590fae018802d07d60db2370c39b033e1bda36ec39317e51b660678b6d01a51b56071810716da033a369c41b13560cfa34fc197032a0a9414f869e8d9f0e4c1e946c7876617d2361c3b305c51b060b5812c8d673e4c36f841f883e0d22352c49512111a6e28c84910d361012350c3b505cd1a7e0db831288ff11fc3f0469d8b7a199c15b421f843e101234dc519092200ac201467186ca19c4146469788b6023234ac45100560192342c1fd14ee0072340c5a92056031c3004659899e196233ac27906250d5e00983568ce70bbc195466f86621c0404944db86620cbc26d84968cd30b2c15383128cb71674545446588ca0a241e646598bd219ca324c5a308661012323c2c905e20c4a320c46f04d102664c78495055e026231ac557125918ce11e8d008c5f34942108d288c4f345469084211a3117d62ab83488be3004446b45ed872a3a12156c4932056047c156459395da18041548923042615a60cb82f70039159e11d81939dd23e54051417d834a06dc0c940b58b1202d414e417982f205f41894559862e09fc023452f88de0c02289c2e31c1d14461b2833a8a1f3e240a444ab83fe07ec7f382c9062500a601484aa81f300a407c402b805200aa286c0290ad1031e01480c68a0f00a42ac41e1805207821abc02906ad13fe014865a889700a42b3442b80522b120d6c0290359096e014825a87a300a4475432b80522d8a192c0290cd10076014801c864300a4359431b8052144a189c029065509161b283490d4e1d440008754844b00f4003421f8052145c1ae84d9161a1004215865883c7003c0f142178682081e53282b6810302042c98b10824314d47d0411d876a409a07dc557128901261d98a788053012401481210a1a13fc288850701f60eaa08cc3650421045e2d5841704421772024c8d3005301242f88321022e0c4c0148011001e0474467844b169a2d0c5a487fb168e095c11d8b57072626c40798119168104760248b030052003c00888cf040e2d0a014c049005228841c3838508ce1c6c24783ad0be20c8418d8325062604744a68a350c1a2e5a08ec243126a0a4a014c029023a08940248119822e046410b411d8092045c08c811d042f266c122411d80522e6c1ca811d0e3600e42978b9a805300a401b8217072a047210bc029006e087c08ec9030419046e28780328053046c2f880b10092047408c80291f4a2d34508838904861d8c3a58471169e169c10b40298092046c2f880b106420c6c19283130bda2d345a28a1104860a5423384710e3a00a45a782ab169216343418b5a842f27545ab411b851600a438d80070ec6119c2f68b4d076e2b42024c11b042e01241e885f50bda17c45af8b4d08ea112c12145f58092046c2f685f50897004422545f587a217d42f843d18092046c40082258bda2d02024c2250c5e012401c803717350126112862f042e012408d421f873630fa024c4ff0a0e127400785f10c4e0e545cd80f3043e09ac2d584050092106c1ef87fd04622f2c0fd820107a1189e00783210636)))) (q (q (ReplayFast.packedGroup 6 0x115e22e84571659175674586551d090b5628e875105aa17521aac5ab0ad10b5616a8354865716ac19585688b671f2c3e88384865716cc14c82a306560f4239ecd491a8e19546a640c5818a024a39bcd2501e63642396cb61033111f62d3847d0fc11c865b681988dff1d8c3df44e385660ee452043a7874e138a286c4910a191b46203804a8d4f087404d463980222da218dc4850635084600782108aeb103431c44b18fce262c0e04307872615d213ecd3d081a34da088c111096222aa122c4211dd506de1c9879b0db5051600a81448307068c0c14163882e09f204ec1b700ef0a6418940718a2e01dc038809d060e32fc6518245195e320c36884ab02c6339c11886a719be103437f46d180e201dc65f8ca3013a09146578ccb19060c1c1b2878519be1a9e28b8a17043a272422446898482198e21385658aca2ae2330c41b086d165e20d859680e32b54038441f87f20e4607081c480e332bc0388cdf0722335c34d8c9506f300ec1bc439180ee32fc1c8803f083d190e3968b190e4116f601e8294874700f41da84c286e7145c3d2407787460dcc03b8011190616f4145830704761cac39e43738a36338412283728b7b190c00885bc8c87190c38e82950cc2337c331803d19ad198e34d803b1929198635d871d060e1034236861719ad190e183858d0b790c1e1838ce48b7b027412283a395aa32ba1c8c245164e0272038cc83048a0274008830719ca2d5420685bd19ae0e8c003820d0ede1d2c3e2839113ae0fd439687a315961324222807087470c1c672840d048a02740088c830b7a335c1d18c950c2e1c7430a821b197d16f66418245013a00441838ce50b9e11b465f80070076107e10d8c94848b2ac46658381083e337c5588ccb06ca146420d8401080a101c23385bd0002190c66b83b50489190e641869b192a17e607983b9132116f6353833f076a1d2c66b83bf0d36325220fcab119960d941838ce50f0a320a1d4c01106b71f5415e4307860e28d46654307860e337c1ad838d8836196a1adc30719be146c1ad837381fa32ba13ec519080614940fe864304f90d6e2d7806313820d6c6278cbf0476320a183c5af00c627040088c8306ca0ea4211895d060e1dca1adc16b0022203c397875706b50c1e1c5846706e60e1c66b42d78be20e4c39b42c18662029a14dc2b31e920a6a135c1b515b23ed45284145886a087a04ecce100ef149c651407180e20e34405862b1fea40f403b8619060e09bc33085be80ef16f42dc82c10cc101c634386890b71018e28d8a610022027452a803d01fa297c534806313d6086c4e18a0480c7027452a803d14c200445588b3505ae1afc135838b028a17e41da8a5101e601c403b806301ae01621bcc0111275051604e8a55072a0de400a814486f309ac59a4145813a29541ca826b028a2cd2135c09d14aa00f45308011076a0c9c106800704d61d8c4f482eb87e20de2135c03d0a320c9c4e5820c828b145c04e8a55072a00f4530801105d50276406809d146a2cd204ec9eb102620243a5875714c2004428c826b083e0d7c52f809d075a0d147d883df08ce08ec1218a05051615a204ec01105a23cc404e86630525027616b86bf05861b440b380f3052601c40a28077013a0294019426b8a3603f453440638366018c0cc828b04d5204e406803b13d5203628d821b140a03f44068a68901f1aac37d8519025a29740a5480995aa29a440489eb04362814406c5cf14bd2026530880780220efa2fccce50a4a338210dc5191232086a13ec5ab080204540e1827d0bf206fa19dcf930dbe261419d480587260acc36f833a900314643ffc011058a001c35187bf8e96275222dc45b0f7d1ff613f864680a7014c48242d985b22d822d9c27904fe04520c9c51904f60a040fd406f85460254189406b8516119c00d406980d2064c0518b1f0da201b4161406980d21d5c1a6806f00d616ca034c6ab163601a477444ab8a2e094c0b1c01702c61464255887b03f51fee1dc81548feb0ecc0aa47f386ca130a3f8c23d129d089611282bc82a30b6c0a845838f56160a3eac6fb12fd156e118897a88f731042ad431b88f60c6a376c39311ae0cf4203835f01ed08461cd8035042114ce01e81b50dd905ce299801702cb05cc129816503fd19ce293821d0e4e20f404d867302811c561b2851113960d2a0bfc5c902fd13be1888714896f12dc27744c796fe1f52249c493098d1b9e01f86e68fdb00f4350470b807a1b0a370c00f0dc119660d3870a83b3076481a42e985d219623f5c011067d1f9e2928bc2845f004c117467384f219ca321c2cf0c851f962988b9c8fbf004441844e18c161384303450788460e0221dc43b0a0d138e3078607125610ec271845906351a5e0ea88b88ac7158c1fb445588aa1a5a3eece7d08463a4a313c6270fba39142118e5a8fbb10942138e3c8c5f08f4120862e8fb3354c11e8d288faf117404847d599d608f467d401d85e200723e7c2ff00391efe25a84d706351da60ea83128e3f34fc1da8d4a81ef070438f80f68d0b1efc1594119801e046224ec3b30fda3baa217c1150b56114459687690c1e14b4217445f89ae1104280849c87fb1744063869084370aa44918685032d085610a821b06250eee110841701210d9e29985a3086a0d9c46a83bb08f60ff21ddc3bd07760c6c22f842c8f93) (ReplayFast.packedGroup 6 0x371c67b86151b3112ae11e824119d912a61208ce8842b119c10a4251846226da063c251018e097224cc3950072046220fc41f1b8d031e2d480c6883f103423040c78556031c0fe4251808628d41288da71af63634008841f1b8a1b3c6e4441f9af6004420f837519f5107e6de85d11b3636f46bd82bd0d7609546e682e18c2a33ea12ac52502e1094651a804304a209546c042db8d9e362212ac70b1b11091614e8ef70489094602185df053a0acc7768f11181e36446cc824d87260472117c23d09e9085620d8450831b1f847ec417580220892028c1710fc214aa021c215031a01441288db105720acc7928f59008636744f08cf08087014420680430a6a005c11781751b2609545738231001e3b846488201049a1e2a128c18d042a010c29a8529046906b65e48752831b35c402882151b5e06b46d8840d031a36742c88dad19e206346ce80510086108c06c84991b2506361288167031906b66d782e1035a367416d8dad0a920ada16dc04303020b6a1b9c4ab02410b86028816719e228d46ce82db0a0e36b216dc0430a6a33c4028861d0a4a15841af8a3305650636021853500a2005c0c68d9302cb16940b2425180a2010c29a8011002e09543e482530df21c743d48d92842b36cc02881ad1b3a082e210874e835b1dec021418d881a00441028ae70dc900963c38255036608c40128437075a2482022c215008902161dc81b50a1d010e6c18043010a01440c68dad035a28d46ce8365041629146d8420b889a059c4db41ad84621a9c0d6418d8912202a042cd71146a3674008808519e201442118068810b08c40d68051010a36c4206881d01350216028820b010a36b4627842319e1021602880851b260044105873b040214b430e85250fce101c67884230319082e04281ad8d92364a0c6c7890ece1892042c5990b5e00440288221012a1ca4030823104a233c42118c4f1b5a28b4296861d035a07bc2b582cf06be0c4c0c685608087360c0288db30086364c11e8085146a3674210820b1b6210343218a6f1091082e6d980511b06010c0428a351b3a10846c9823d07de14a44248407045a1134048801f0016097421f889a808736cc02880431b6202142448dad146a0b846ce40859ae200446c18a351b3a36cc02884210f4a33c2021c57d1b66360c02180851b59078e11081e30e5102160b58084808736cc3948043080e08840f1c061012202b40a940438b3e14940218d9d093e01420efc7e7057607ba0d6c40704421f9a042ccf10bca273a028ca351b3a01443db8dac80a336ac19881ad00a201ce2d18527010901460ef8db3035a28d46ce8cf100a2360c0398dad06ca176430982010e9236c2028c1df19e236cc51a8d9d035a01446d5865b1b621a244048dac83bf078c0ef81ad1b56364c0148db100a2114459685ab0e4e1044384851705b620646d741e39b6628d46ce8cf1084e077c1c08dac83bf36ac6c981ad0a4e1c220d6c1e31b5a01446d581ad0b46100420381df1ae228d46ce83310cb636c410280110bce0d946c187eb0a6a004c36f83730a45078e6d58051035a0b046d885a30802101c0ef820b1ae1077e0d68d9303be36c40f182011ffe0a2c254841f1b6912a60288dab08a2119c1388dae883f1a446d541e39b5601446c98d71165a077c6d884070bf5077e6d581ad1b260144596845103be360c2038d71146a367416081e283bf094c20f8314835b06b40ef420b840a17ea0efcd71041636cc6c18011047a077c4ca8db08417360c6d98dab1b2617bc51a8d9d19e2109c40f41e39b5a05ac1b2872f0fd5077e6d5865b00a301440d6cdab029b0cc407e4051829a364c25481df1b5a28d46ce8d8308360d9455c8c4f0af61d4c6b881b319e2012c20381e300a232420a6c4a903be36b46c1841b103635c46d58a351b3a15946d981cf06ca082c0b3821d0892053409c82ef035a36bc3388c909037106c6c181df1b5a12a440d4565946a367440d8d71005215946d8481b946a313c6ce44a9946a367420d8d8303be36b41188dab0d92364c254811490330a2c233864504e236d2254c20115721d3479886c1043a35c20efcd830952077c405c80b1b251b2611d8cf083bf106c6d581df0d9214b440f8db28d9336ac2d585270d911e2677b8eed069622ec0a541df83be36aa254c41b1b0612a440c8db30f1233c46d585a31ae236c46c182310476364c40d8403080e045440ec2010bf5206e6d58315051636c42338daf04e2206a40ccd83083617bc3c4ca3504e636722f7c24119e112a640c852d09521e246b8457d805235c2254cdb3083636ac20b8a351b3a20746c9823d09520acc14e87cd1f263bb42f7834d0afa3ba240ecdab103a08c440fc43707fa36d240ec06508ce0c5414582ed103717446da48178a4a205a40cc5251b56205e2ce86c8902b08840414709843a1c22409c5771e95203e5968451035f00540d742fb87360bea406c23f09e9202e67888098a4e2e7a384c1150e120c122fdc5fb1b5d05860b08a0301e91f862d78a7115621edc6b7421186ca08423e8c03d0f970edc17147c5862605ec12f47bf847a08ec6a5476b88de1daa3d2c24100d11e8e2d1840300561ee234ec40d0d391e6e11e89b51dd10b6e3028ab70c1d071e16d81c68ee70c640dd442d8b4610b4242840285eb0bd41e042bb859e0aea3a8c29103d9)) (q (ReplayFast.packedGroup 6 0x342418e8d0a802b143c1bc800315e20054681454d85663d247c984210d6115266f5831d1bd9143e287837906ba37a41bc853387623402287c37906ba142e51a8de489bf03cc1dc85b089a70c2468044c78a5a16841dc81b50e9e289420d8999153a156a062c40707e20312262c5cf18fd12c621180f312e50c761dc831c87db10341f644ab861234aa106c48f0b4e2c0c7d8838b075a08344d3828289531a5c0ca43a980760ea2236c03b000e11b224ec03b0869117e01d8328886b0a543f8440195420ada1d4c57714710d1e0278043146a0ea420083e908bd06be21a83a9080206bc0278043068e117e6c0844f8a3e03f221ac91d009d0ea620083a9035f010c20081af009e14dc6b5804308020edc18e8d76880315242b58d74868f0d9428e82b30b223e4c203840108360d1a1e2c2b31f263c44775841b078a1012167c1170d060184167815c879b06d44c443c588ce1362130cb2d086a01920f9c86f03e6137c28483c484b30f341308258886b106c233849c8763108c3a7404f8ad6013a0b2c46f021104860b280090241013e02783430952010a027c043009e1f446d141d788de0ec20e6c46f064505ee102838c813b094c0eb831500f60a8c30f8313013a05ec0e6441f876a1d3c180841b08ce1ee21fec2530bbd0e3615c82bd1e4a1bec3b841638442058a027c77b009d0b6e398829c842b155c3fa4051846210da027c051008608540278d6b1b1e11bc0088322809f01446b5804f1b0a3624021803d0b461ffa10ac0511ad608540088043146a0b6c6c042558766252a10ac0511b0e013c6b5835d1afe010c0088255042a00440218d89056e29943cf86ec84ab00446c2825506ff256c6c542159b16018c6c4418d847633a2084c4d306fd030e1d980fa80f7169410c81fe80a301ec02880c3008605d41f78043020635d46bb84a100021b3c51a8d6e8187014403d804f0ad60fbc02181031aee128415a82b3000219ec36f810880f7010c061807b1ae636dc6dc80110d9e28d46cf407b8186010c027838d031a01ec385845f1b4106366e0818d07fa36620c6c043031a08521c6c0431aea01ec0d7c3e91add030e021857b009e030c0d742e19636293a061c0c305c2010c1c683930fda364400882b3056e0ae436f879f1e4a1bb46d2861519dd0e361708da305723c94287804305663e4c1c68eea85c3010c2d1821500220acc2ff8f930dbe3c4420384ab11b6100210acda305663e4c788803d076a3bac10a837e835f010c06184a880f710d42d1807b035e10020c6c435101d051610f829c80a3013c028818d00860b8451a8145083e113c00886cf053a3644776896519dd113e1f48da2883f00446d0837519e90ff614e8eed12ca33da1f4c3650d8d0b860278051031a010c51a82e10022010c20f80631b4a0dd467c42e18f62149430e801107d20d7430e80110b42368c6cc8461080e1f9c100844f0b8213d20c6c04305c235d46bb839307fa00040c68d6f06ca28620c6c3fd000235dc1c9818d002a175a1fecd770726018c6bc818d07a635ba0c6c32d03190b8602182e11ade35dc1c982b505661a8c33d86df021200044f9410980c60422170c32d1aee0e4c0c68d79081a018c00080150dd504263768d7880c7103410388d680a3018c0288db70086117c6dc40518086018c02882e102e20ff4084845f8726110e2c48532821304246d143fd87fa3702084c3b302110b86027806302e2168421a840100f614ac2e985c70c16181433b86451ffe09b47ab406385c2018c6b98dbb06ba28c46ca41458b421bf2031c53b009e010c0a2817100c6010c1fec03d1001018e021806300220ff46cc8205007a153467b414582e2051425440c3886a030a170c04f0086187429282e11ae600446dc8fdb07d30b5c0cd81950366110c22f8eed0292059c07a856107d2142a22fc7430f421bb216bc393002212c420382d70fbe194c10081ee85c3013c29283310785087e3d58586809f010c02781751af5031e1598f1105723d6415b8a6508de0e4c36d8acd068a289a027c0c7009e28d4021821f05723d640138a27084a33ba10fc043048a36a2027c04f1af636f46c68043043e372400882b705662994788845e843f16742d582bd1b9a366c35d82e0809f013c6c280c7043e35ac1188d8f008636242b285ff1afe101c2d584c6843f013c6c280c71ad636246c784c5043e35fc2b2c04307260af42ff86bb080e131c2ce8d8b040a186c1a944c78cc2100210fcd89043e363a262cd6b1b12363c10f84c71afd087e18a828b008617fc203806502d7119c176404f8086013c2bd80c7008605ac51a825d05663c4415b8a65053a3bdc00880430b5612ac10f85648957368c22fc03d13a9087e2ff840700ca117c596416b853a3bdc0b58d75043e35bc1b281e919d1087e1188331002a087c29185ab04b9087e3f0821f098a35e20b5cd7d02d612a66b7870b1aed05ae11886610185013e2a4804f1ae636dc0b582bd0d56273c679404f808612a451a829d05663bb478885e50956013c2ec45e585663c4415e86fb022a080436085d99b4209346e044a9857a1aac254457d8d56303a254c4a91e9515ee1598f11146a367c1268db88a9315242b5c011044a010a2b2c7f519ed152602182b31e2215246b7824d1aed152602182b31e2235dc1c9865d204d131620d84c48a1f) (q (ReplayFast.packedGroup 6 0xec41dc80fb07720bac00082b31f260d2419a82e71a090bae1758d0487630ec4291841d065e33fc344829d13320ee40da841b0f5608c42fa85851a1219b6336852d043e1464307443188620aca364c40d07b51b061c38fb115ea213c1e346bf836628fa35cc3b305663c4436d46b19c1609147144689870211e434446ad9bb6029c6ef41ad884e09040d681548bcf109c2f346a78b3e164a188c5df03632d840d8819906220ac2352c5cf1bb10c6618683190376076a348c27111da0d4a344cd0d014e342204cce2918523822033c06701311a166838d0f1a22009c68245238a9a343a1e6c365040d0d2e148801a840f0a7477b834b1396081a0b7cc0f02de0f32202c6bf066a148a055c4270e190196032887508a101d60558074805700ac202467198560ca2291c75b13e50b7e1978a830a450a0e6f785a30213042416f828288f7188c23d46438136190c03d43cd87720f32330c3b913e11976257846309f21f6a326c2310f19084e2d581a10822084c0484643840218442dd46358d5a0aca302c31b085b1044216454985663e4c36f871489bf137c00d8d0b04e2344226fcd7900363432264c2711c4101ae035829b1be6379c2648e0307de0d941ae810312ba3412264ce0306ca18d43c88e08853701ac30284c909be37dc00a829a89870ee401d84c2853738746ba829b1a11137e03584df1bca141c680429b88460a6a26fc4c90c0a01ac3db80151bfe35bc23983e5144a37ec371859f0ad20a2c00d8d028993181403584c91bca1edc6f544c9899237dc00a8e1d0f222a2470d89230b26066c21081b30b3e1c3470c83ad1c2e0e141c5835289931edc15e86ab0f2237f449181b30f32340a035c60500d6137c26485311bcd1326035860509be12442eb8de51bd613247d844df9bea383418e8e0e80d718140358df31c060c74702406b8c0a137c6f28df51ade340c51287070dc608c418a806b0d29137e30285491ae6383401d8e0f09be341a2a4c6050c8615222cbc6850b2e081a321c7b71aea0ee40da86431a11186e2d5861a8c8b38a41318d108c370d5434a806f00fa0694242861a8c870d5434a828b08ce2a6230dc0330e72016a172c29d056617d477b86df075a0b9438a4613862606940ca46059baa0ee42fa8dda858700f416144eb807218da161c23f084a0b0c36884ea8a7f303c7dc8b94897f024425f808a800b0014499853e8bf72b843ec8d188bef0e4c5ca45ef8022003c64d45ed872630122f5cbd70585179e12084368bcb00d431b45df832a065c17887730afd02d633680b489d3394c2748e4e8bb337446e482711b99175e248869482d70d5434a828b02d5174e6eb85c78b9e34122e0c0111bad16c610e869082c717dc0b145918022343a2c3c1a909523e9219fc1a9008d081e103833e8af7088c806456b9f723d2a2acc3930dcd0b6e16d856b136d14c62d5859287130af41b7849307110b1e5b7833c82230b1c08842cf801e27920b1c163059d0276298809c89df09e43e242d58a2e0b52037c29900dd0c2e18784ee850b0a142ac41218a6a048213fcad50615076613f81d888770fe421d411782c6045a0e9c1d30ff902562d28094860304941804577801e1ae2044c5ab090e0aa43008aed01121dd406644d588ea13522b1c4070959145601f8471021113261d685f487130e241a344b18842158a252c205080103d611e8a3e81bf10d406f80f4888b0e5465f42e187260b821fac5ed197d0fce23880010a290f3e2038adc877b0ef41a340f786be1e7c07b43a3806a33120a2c1b5077205120acc6df1e9229ac3f583f302b20fd2193caad122e041a04fc0f1013d056626484a5088a0f3c0ac42eb876a00f4230800707460c9c3b1833305d512361578797020e025c24687ee860300541bc834702860abc3cb80dd096207440dd82fd012d02fe157879701ba0c040e88467017d124e24989a08ad718445404565807e14522adc3b31831143e1db826a89b30a2c2f544d58e8e136225bc4710a29129e1318d26891f12dc3254127847a049a21ac52d1151087e1dc81b5043d0ef601f8328873f2b0473c43678de23ee451c420d8de21a8c512401589fe0052034c00f09a9005600a8069028608341cf8d730a1e28d46fa83b904d6341a106c01500d202646b9850f194200dc00789c31a0d01a627f801506f208340a1839f06ce0cbc0088a351b3e25646db8cf3047601a42138dbd078626544f3436782860e7c1de420d81320de400a8367041a13fc008832f192600d44ac843513da36dc6de89e7078508361b3801106f200542ad83bd006a08321b3c01106f200541b384ff1926129c679436780220de400a855b077a1594247835d1f6236441b384bb0e0a2e121dec35d1b2900562b5801502860e7e510839f092a0abc3cb8927125206ea0c6c3bd0da9019e51086a500aa037200ac18d002a15dc00a81b507720cbc1ae857b00ce173c67d8959028e33d44f783c28af703ec676457786ba15dc2e78a3519dd15de51a8d908ad702642b5818d802a0d746b6818d1331049e27a8127136d15ae04c801505b2156c2e78c7285b300342b04099892a0abc3cb80dd05b2026417f864c8acb0d7467644a78476129a2b0c0350651156e1ae8c8c802b0fbc00a44c78006340a258c199032e07440dd830d0e59005600a850f0b9a0de42588d0f098e) (ReplayFast.packedGroup 6 0x3ec6a540bd807a0ed40b240bb8c0a1e8a03ac035191900be009802f146a01d46ff814d15e237d40eb8df280db247c05d8aac805f05343bd802f1cea01d473f841d1ce600f427e852e805f053403a877b083a05d47548e9f053600440118ea3005e256c752402f802634d40bb8347001606ac017851f1d42047c05e8ea704620602017c0130a760acc2c4802f05721f340e282951d4e23440368357110d0a6e16c8cc48057167401585f285070664083809709161fba084c23f0301031601d82c50dc611cc08480c50a8509ae06786f70db1096e31f858c838b109456140ff892a288420580d280eb03fc51a80751cea37940e2803b09fe39cc2d38011077e1bfc73c4075883a39cc6f2801100ea00f40038763073d01d603a8d9083d700d401d8c8e81ff096c51a80ff029a37d207fca3504d6004c1f78df300460edc26383470f2e0abc0058d0303d603fc21f88c884d713fc0338df5098e35ba03ac797055e06cc01e82c51f660c8c1db846700e9098601a8a2884b7053416c825a845708ac585425b946a004c578801104b6113c1308003068e12343cb82af03d633141618cce84c3096c130801100262bc469a8c7b1a7a00f4005848d0b36146c1a38d3b07262b043a285450eb21d7c3b184070f3e19f43d982010bba0314329828b0e560c1a130c01315e20814206826100061d041a3848d0f2e0abc0f58cce84c30814008801315e2098422787b284c31dbc69a8c7b091a294c1a3425b80262bc474f803d00220b1435185f71d55086e166808a83d70d5c30180e509e21fba0e2c49309fe0d1a0dcc01106e906be21086e88303109421b417f812612cc337416f8b060a720b0c46707c1011612d804482b7149423d41219d1a3a3c1468cba823f060421a836b02c1044e1e98e8c81831a4c060409f884a17ac04f84e482130efc2aa40e1865a0dca044c4791bf501ee25c849680a305bc1ae80e107660dbc03d800100a205bc0a68089035e0424024875b1dee0ec41a44109876600046f1826b1a21022600082610b562bb4044860081c305bc1ae807b000201440b781e50686053403580e10772375c68281b50566056c3838aa70e9d038629d805102de16ac198869506aa164c233828b01c2042461780a702261c6c26f410980a205bc1aa828b0d2a119c1a1881505da132471240e19a22378c6be83b9036a2a6203dc16f06ba01ea044c089023d01ee03d836f00a205bc29881af007e16ac084407b82de07941a1807b00d603847058dd71a0a0484184852d068e086c0a240e1868605bc0f2807b00d614ec02885ab06621a541aa849108ce0a2c0bf80e10a5a30bc08981b904e20b7c1848ddc83731ab41848a7a81c301440b786950922119c1aa828b02fe01ec14d80e082ff0a0c6be41219a0a375c2f38e08822735dc1388a7081c333a46bd8d6b1afa109c1208a870372120a03dc05102de16ac089807b007603841a38e0904a62bb2089c05102de01ec1dc80e11c1202743f98e0281c30264682407b80a205bc34a83550922119c14580e103d614d404e825302260714090817f00f507ae0f5828305370bb41218d0e8507090c68841eb9af60bb46be41ad88ce1e8a0b7c05102de06b41c4849306de0d1c01f83b3029a07ac6e98d0104d706d42fc840514a107ae028816f035a0ecc2fa849306de0d1c1c4814d03d600fc361850f1bb907ae249836f068e00fc19887ad1a1214cc2c883c30d862a0a0d6c05102de124c27f8de7068e05346eb83b904d634120b7c1ad02de0004028833103d6002c0098dd31a02098c20f8dee83d701440b781ad00021b0c0a68d0b0b9e37720d6c05106620d0c07e81ad1ba6379c0da83b9015634046b68a5102b60aca0d6c051066205bc07e81ad0b8e17020d6c05102de0cc407e81ad06860ee42fa80ab0bbe066c14e8ef71dda07ac3a7834908360cd41418ad91bba0d4c14d42839a16196c1a98d0c835b382c6f183b90c8a3444081826b1af905be028833105d60ecc0b78df1007a03f46e98d01035a0a0a0b7c2eb00a2053401e82e10d8637740b7841f1c410b8671182e11bc50f5e23a83d685d70bac6f3805106620d0c0558d6d01fa134c6e942eb85d6174c028834301560a7415e8eed09a233a456c8d6a86230c6418842eb829a014214dcde30d5a33fc6f08129884e2b0a084c3b30211040e24887a28157124452b8a9515ea0f1c27b86f71521026e3f281810252280c2af405185d6014404d8d070156384c700835d0f220d1c0818564815738041d9842706ba385450e80ab097a0d1a04dc05105d60d7470a836f03ca0d0c04d81cb1bb20a6c29d8c2f0a5a283470782b90caa0af433f86ab0c8608c47a5409b80a2341c7098099884e1d3a028c2eb06ba026c17580510f220d1c08183b916760fec68240518d0a108c04c805102060f82028c47900a2009c35840518552382c703859f00a207fa04dc2eb0a260ee41ae85a50ad20a2c3c8836f065e07941a1809b00d6029c15980fb0d263444674847309bd026e2d2812104a614d404d8219040218442e4869d01f63432289c35d0772144c2a68d7b1a1e00ec33845138b26248c2cf81b30a2603ec6874513884211e43868e2685d70bac29185128a6706d401e83b9047a14fc4098335153d144e1dc8e01007a144a291cde915e2341c00986a487630cd417342eb8a66))))) (q (q (q (ReplayFast.packedGroup 6 0x351c1078d4484a72bc400f804701ff0abc07f420f856e1624332879f04a50286007857705a1022607a81e50286028421f825d054e0dbc044823b08462dd41d2820f150a0dd41b28339139902261078089038e3582153c5cf054e0d940448d651202352a153cd5b0b9a351214dc04318fa003c1d440a181ea02841f4820f8186355c6ac840d056611e44028617068a0b8a050c143041e0a6c2e7831d1abe204420680a10e9a003c5328c830a2206a4254838b00b50a7e21c831285370d9418e8d470f0a3b32107c0f50286173c0528d571ab210341ed8c81088e06a45ba8439032a08c41e886970e2e00cc1af84e2838f0d9436783810002083a052c77d014a052e3be812311420c4a052c5a1054e19dc0f940a38b9e34e2050c40d06ca15ca047c23b02961c14381868f1e923c9421180a3014218941fb8adb01e2029420384670516023c32780d5038d0a4e17b846284a715c42a386530c221cd2044c71101121d5c28c8b7c849f0f946b2424986e21442107c80507e21282105cedd049a3b2a05bc20b0bea02dc1d98cda841733541228ce283ff3a9475186c9198907ce24786508117024c045870108320dec495860a829f333c1b38ea681eb04ac07a8657034619a4453844c81eb149c3be8b99025605f418982a702a2053c0cc81b301ea074e75d8ccf1d6e1b24756414f8256149c3be817d0626054415381d3033206cc0f081f3047a3ba43818f25029d07ce2938b990b9e0af4643843d19f5074e09585270efa05f41898151173226040bfc2b5173e1a8c6a5811d8dba04720a8c2a70b420f8c33b8651116a192c0a8817e829f1f4c31e4005801e001200ec12b0a4e0bc40a781d3003a04f20f0c4951442263c57a83c709ce13dc54841d7857a2e7c5be8d3e830b06cc181417d8346061409e4101820205f20e6ce911d2a1a44747418d895e18242d6818c839718d467e40fb9ce613f407d41c5854a1d84056831282a707ec0a981fc835f007c02341ab9a822e7c73f418d8a7204d20c4ce73063a3a0a0bec48b054a03520b9c199034605ae152831282b714240ad416583ca17ea088c6870221020e51a808280cb28d4032406f8b4a01ba0a7c12b03c105361078012825b004c6ec409b824a026a095c1890af503e621e81ae81c31a541aa84670a0902661c586d3070d0096012809900a228d46fa40998132004c04fc051146a375204cca350132014404f80bf812a379204fc7230e5102660288099002a28d46f9809f1bca02fc6b7850f1a0502fe0288a35013200546f983b7002600f405f409f802a37cc2d48681055635bc0ff8579046215aa04cc09900a2075c51a8dfe813302640288a351bf637fc6f28df90caa103415982bd05723d24355867f0f3a25246b78201124625043c6409d801e0a5204cc5c70132173c688409980a202544cc823b1a1a342c20683e5138a0f6c2338ce918ea06347d840958b9e340a044c23d016e1c4438c87670ea606ac785406b853e2daa012ca35002601446ea8089002a37fc04a8dfd020635bc0358291175208ec012406b946a01440448013012a37f40818d6f1baa00546ff836f06623794035869506aa029c0128467051637e46fd80f31f7e090a04aca351baa172c51a8dd5002a37fc0b58de48113014451a8df3007a1f2c6fc404585660d942fa877f06760eb419c8fb108ce1a42009c013029a0112017c69509b20d52012ca351a05004e04c802f04a6169429a80890026027c18a80250866025439285d1013a0bd4231409f8b4a05cc6fa409980260142044c02f03960fbc022c01300a200bc51a8df51bfa0224009841d008902266b782a90eda0184044404587f637ca009c14d0025009612983150722114200bca351a81004e04f8099002e004c20e8011005e00942d282531a8635541eb8044804b004c04c80251aa5027e0178099004a004c1fe8d52813310740098011002e0094112802f1d8a169412983b915da0d1c01d82930fe606cc3f28ec0804b107400980251a861f446a840258132005e009841d002200bc012829b002e3ab474f8eaf04a6169426a8aed1b3d005e017841d0026009404f82df0022038400b83b71db20e4c163835f03e60e0a04fc0e11d8900960ba829b002610740178e9f1d8e004401282bd02ce1bec1df812b029e04b2009c011044a00bc0e58013013e10740b2409f8416004e009802f002210740e5877b1d4e0edc0e68515038a3afa022caed068d004e20e802f00261dec04f401380260044212877b065211e401e8ea50016011407c409f86ba0b346a04045884a1784118824f04920f7c1a382a9008a027c0be803d07450b7e29b85351d590b664918aab0e7e3ec2141c2a905050b360eb8d3485870efc1a3414f868e08040cd878d029e18a214dc35d005d07163408346805f00bc04d8050835f1d2c3ab83588137004404d41ab8f9a0a2c0d7417b9a621c446954179800e1d5c408417787360d4a04dc14d013600bc0bb8e8f083a1c2c7404177813600bc20e8329068600f408fc4fd02ed026e20e802f023e004c194803d006a334c1dc84e30bea0d7c546809b1d81047e20e802f065200ec1a3844f00260ae414e817b071a3d6477b8201023e0c9c0d5828b054a05e44e98a6c823f00d401e8013102233643308cd5023e336a03ac03b00e9060622f834682ef03ec69341658772) (ReplayFast.packedGroup 6 0x3fe27e80fe82331df4450814b054a2bc407c819701f62e640d98467014a04fc0b3801f029205f404840a581120014100822d014a074c3cd812a814b04ac31a85cd049d022e0a28328811300140a180890103020405280e50a4e14a428d85190a2e002c045811881cb0c5c056833f0871022e090818302ae0c4c04581a70bc5029611481370b010206294851b001602940c1811301ca061c05686d7097e142422e80330ec20202072c5270a52146428b80e502430bfc14940e58a4e14a428c851702ae0c4c072808a8227060c294878f032a066407c81c5026602b436b84bf0a1211740408032814b149c29485190a2e088c114813701f2065c323826d01490226002877d01123dac09f81670226011c00f8af10242051601d803d008504861598f1102e1044e3be814b0112228431e813f02ce001415280f903660bf417f82f701aa119c0ae81130b321774203814915ba1c12089c113015e0dec5a986088227024425f843b03e21822044c8a102960014100822d02a2062417f82f705e22e640cb812101120004089412181f6119c0a1814502421404495852d031903ee7d8838715ea282c27b83c6811306ac0e380fb011106ae5cf8329001e03d20c4cb990402066414581728113022463c8ced08261f0a0b9c173057a1aec0f681c701f6349a0b9c2b7057a199c35d81ed011204ac31a81ab08e636420b8c173173e05c20b9c29b0dba1e9c3208cfc81eb31ec07a8c7c82a308b410088a102961df400282a501f2065c3e782fd06160bdc06a80e7028b119c5cc8151024204ac29685cf02890546233849709ae1824308869d02a2173c0b8c1c701f5054669e81c91a91048614e812b0b9e04840a2c3e51a7a357c18e8d5882570adc33380890c6a0f9473d4089811234ba090c5cf07ca087c69e407b86060354066867900f50466293878f032a06640d482b105de1c5c02341138652044c0af81ff07ca00fc6d24113856e199c1598f491e22044c2e7837513c23a1a089c113081a16fc230873c8227352467c80491acd03e60b9819481df0acc2de81fe818306540cb81b31326029632e8218811334cc4b48d2c80b7048473a400580b613fc02d85b100b628d40528493000a39cc73c8d91072600fc27e82e6800b030400280a50112016c29382b30dbe3c4404785a7146a00f41be84670806101c1a0800f1996110c664408980b6124c0528a35198a022402140a580b6169c1e280050a4e02947418a3509fa17d2052c0a5018306a42ca8195051606cc3bc82bc814b001402d84930086149c07c4005946a2e6405280051ce6083465b4005814a016c2498b99000a28d41068c8f0a1e31ea002ca3503d63314002823b1a69029602d85a7014a0f142498b990b4e010c65c80c100f23a0a060c33107c6129c74440a580b6169c1e2805b08fa124c5cc877d01de044c0b88a350286030405285388227105c3c940f9853a0af477b843d10223352060c05b0926010c5cc833107c6260466d8089801e2e1a03cc00f01f101d6007893a80b701e402d808900ea149c7478e8d063a030203ac05b011201d4060ca351ce901d602d8089173232ec03a8e8f0736003c197811307863a4c1318d2880eb016c0448e811d1e28943518a35049a39d202dc079146a05440448143025614a44e3805b1cf239ec6c8840d00760f6c65b85950e6e0a2c2c380d701820aca02dc9c70a4e14a40a18075035212a408c805b1d363a5c1c5840d0a222ce44084119863a18d469540758232003c03a8e9b08da366208cccbd19820d943c28c7880eb0e6c00780750232365c2368e98825705445cc877d025611341168252825702240a88b99064a066c095814502f332dc73c82fb1ced05160f08145197e3a5c03a800f02f105160a2831d1979051618e86c91d3104ae0a8832503461df45cc832f011204ac334865903c206640d981450b36113411686ef0ca2059c2a584670292176c0bec3cf0e0905160f9851d028a32dc73c8e7b07da36420a8c08902a205f410781a901ba03d473c82091b2103d601e80f482fb149c2948e731d063a1c1b287851a4d05460448b9902a211340c5820f03123a120a8cb9902a205f4107c03d01ea18dc65b41c7807a13f417382e3088905f65cc8e731d063a141088cb882a31df45cc812b02fa0c4c0a884fd053a3bdc07fc0ff007a0b8c1fa82e681ff39cc4f88e8881eb0ed419482e7066a1b1a05ac1651331023e1c9839500e1022651a8089011e02d474f8d3704762dd42758cc6816b02240478d3704762dd44a78cc7082603fc6cf408f8112023c05a81a90b2a065406e828b036603d480c820919dd03d669d80031b4502d627580a38b9e31ea047c08901ea028c0478b99035216545de85170a320da40ca828b1a7606cc7a08231047a10e469f80b508c5023e04480f50146023c2cd85290cae1134116877d0336059c129820f1d45023e2e78d3d18f61b2469d40898112023c0e381a906d20a9e3858d50838f023c04481c7093213120e3c08901ea13ac66e408f8112023c0e381a906d20c746a841c7811e0d9404482a71d86337c0e38d50854f0c7404741c78476003c359894e811f03d40448ec11a9e08ec5ba894f19ba104c07f8db6811303d4044859b0a522ef432b844d045a1df40cd8167011e094c15386dd055632040e38c82855700e405042a78b36)) (q (ReplayFast.packedGroup 6 0x306092801305720acc7888f930022170c10280c10fea0ecc68c8d1d1a3e077436d40c19a2e3924727823f01810346092801305663c4436f82bd0d32020c0688e3b1c8217c41c982090022255c2048407068e170c1008aad194e00e42a7869f033e1dac1678469075e04441a840d185663d2415e86bb0d5203ec258849f09461084084880d0fd208fc061820301a103ee68b82451a29020e0928013010603ec51a8e2a81f738dc1598f930ff6344a07ac6351a25020e51a808281df00d465940d1954a0a5a060c417084e012a041c12500260304722801101a2396c27f85c30402081473680830632043a068c6351a41030609280130182049400982bd0df600442e285c301a238f472184ff0cb61a0c723841b08ce10dc0f382ec81a3049400980110b86080415e86fb0b8a0ae43e682b31f260c6407784ff021e0344041c4170b3a020c0e186d7037d03be3fd8d188183153400885c30402030402d8407155a03966c080df80063452068ce6f0252347a060c3ef0c4e2c9c06086b50565030601a8ca6816b00ec01a8c8a815712ec64740a3970e36da04cc0e3092209aa047c1930625022e17b87f88113022457840778a322e62038ca2b0ce9016e04c8216808b195406882b68047062c06f805c800b016c0028449043a0454177842b0306039403b40058046011402d8a35000a050c0388e7f1cf2022c0d480a3016a39cc2ac8d908117008c002804500b628d40388e7f1cf20ae433f85291cf6149c73b8a251f4e19ec15986df0caa30246038519024a32dc00783db07360cf420383530ade100c0ce853d0a82119c2dd88af04ca26da038c05b066200140a1808b00b6008c2938519008a01c415983c50dbe32e4742828d1d0501c602d80230a4e011451a80050d3601c4051813701f62ca4049840705660cec0558365197902061ce882e80472e64022805b146a001404780231cfe020473d402380b60014022877d011e008c192819b056602ac6618cc118f232fc646835309c60cd41844023946a01d41d2810f09fa071c0118e8719721754742839b15d1011602d8331000a050c022808b8352002c04580b581c6161a051c69b00e21602022c045056628d405180ab801e12ea022c045015501c65788229034e04e40cb801f0435011629385290a32145c02d8005008a0ad433d82b31e220af43558a35000a173c09080b5033610e4060404585661b7c15e85cf0d3603bc21e8071191232140228c808157001402d80ab011f1df4087808e81570ad433d82b31e221b7c15e86bb173e02ac0a58005016a066c0a0813d00ba08040b387bd03662ec40778751087a3222077ccf718e60a3467a40b5823a31f46a3873d176902ae02d877d15e201d408c8201064a066c002810f011e2e7c15e82b3056a1aec36f867b016a02ac6448d63051a357205ac05b000a18f403982010156322467e8d69001e1272055c75119ee31cc1ec8cf8811f105c3aa40819cf20c945cc819b02ee32da03aca35015501ce198807280b7050c02d842b043a060c07280750a3207f40fd82a300de097a03ac05b043a052c09f82a302ce09440fb405b800a020402d81a900ea146c0474089906e006440140759732016e0408089016a149c51a826105661b7c02d85cf00e902d604482bd010202d465d843d1b2902d60448261173e01d603a8c7e810303bc07f80f50286001451a80810a4e02d404482b30dbe016c2e781211a6d03d605a8089146a03d45cf81c71d0102d60a18089146a001408085270102050c15986df016a016a080c0ef146a052c4508325054a040407c819b01f61fbc0d98467019a035c0448005057a1ef434c8167089a04142e78e8f19760e6c0e6410598fe3544007803513c503d663f820d1a85022651a8088814b0ac47ab40898112087405280b79ed606a449e851902722c040fd82790f5d0296044821d0856029428c81fd05460a64023819303060c4a052c089043a10ac3be8141027e029402381a306260a8c0fe801f1ff902961118285027d022600280b70a36029404481a9011f002c045c581045220dc00f81388113029405b85270a52022400280f5028a022c0af81ff011e09a207ac0f5020a173c6c8849b196d029607780a501ff06a402b81951602075414f40a5816e14a404480a501fe0a740e98eed022625f408240ff81fe029405b85270112044c0d98121053a0acc77b8eed1e2205ec53387990415048615e85cf0afa1c7c2fa8d5a81ff02dc29480ff020a173c2f28cb6820b09f469d83db18f503fe05b85270a52022407ac0f5053a18d477b817a81eb173c2e68d651ac21b2464340ef834e306a052c0b7011208041118229026e03e40cb81b30516029414e82bd1dee1aec0f680fe814b1b0423380a4816f022405b810501de3dac04581d7041e39ca077cb99016e04140a2822d000a022c0af81ff04d20c7c19c80ee81170acc045800f188603d2082c0b70efa2bc45cc8105023306bc09f4105845a0804002877d016e16045cc814b14562c1c07d817308ce04141458185014902de0448119024218f47b5813f0282059c0cd80b702f226040a740b7853a0af41598ef70dbe03fc2e78b7d016e356c1468d60824304640a58089040208b4095812103a607fc11781c68243052c090812b854a038c185813a82430464044829d057a3bdc07f8b7d02fd) (q (ReplayFast.packedGroup 6 0x38ec0038035007632a40218069080e10347278bbd155a375c110806280d3141c7258423001202a46eb849f1ca2029c3c88e4f1c5a0364726400780fa03ec7288423080e10347278007195201a472587e70382080411686531bae1b847264007881a393c20380fb1ca2108c05e8295000e1c743ab8a671c961f9c10082211c5a13b400181ed08ce1eec02140bd80222ef46eb407d8c6e32a419480111bae01f453380a91c95022e10e87ae80fb1d4c2b68a351c750116022807c80ff247c00c8058808b022c03f804514b6080431e8dd681170ae43f1867f05661b7c14e86cd0caa28d471d83ef17e22fb41b2836106c6392c03f80450b720804137863d1bae29ac3e383991c5a0c1408a828b046209c431d84cb0c5a18ac7fa868d0c3211dc4cf8d1680ff0af4198840700fe0cdc1998353033601746eb819f1952002c1df8043123e006402b407f85661b7c03f8ca90216284a03fc2bd0df60acc36f85af00fe375c56680110716022c0218aad0b6a1c3a045c0110c6228d471d84e90b2e38b203fc52700822e8a03eca351c76392c01885f480f70024005405f81a6218c066404f82b23922004c51b17320022018c3b9076e38ea004c00902ae0544196802780ce009a016c31300fa069402b402780a23752004c05f004e013c0a5830f0a42147c004860709c20f02004c05f001209dc13d827900621f5c013805f009e002413d8279006200b403f832d0a36147c1b68b830ab9013e004832d050e0a24310861f07d5009e0ab833102a20cb421f825d011601ec045833102a2055c12e832d065e057c198832d087e0cbc28f80271a4a340c11e830114da13d46a082b905160a441008f59064e013a013c421004e226c1808632811702f46878301011502f6198815102ae0974196843f018e035473e8dfd04760c0405e889a81ab0cbc211889b047637bc0dc8e88818f0cc41978ec502ea384a045c331065a0cbc69f8d691a1e354c6a580c71ac1009e1978421113608f40138d2680f70cc419682411136109c21285cb1ce9017e0ab833100be052c0a8825d065a10fc012808b113603a403d80d5084e109473a40d586620cb41978d2701aa34a2074c32d065e02f409380e902ca1084194803d1a690596198832d065e057e69b82a71a8503a60938331065a0cbc2138425044a3a7a05ec331065e02f407481751d8903a6196832f084605d475340bd86620cb41978d3f1ad2354c3c18d4a81170cc4196832f011602f411e87bf0476059469f8ab31ad102f6198832d065e02f412087d91a4e03566928027804e34ca05ec331065a0cbc7498e7d1d3a1e0c744408b86620cb4197862f00f61efc11d81651a7e35a42c880bc80f70cc419687dd1a61017e01280d502ae054402f825701c60be202fc30101aa022c1988521065a147c1d3807b0c260cc4290832f0a3e03a406680cf0596017c25a849709b6135c307407b86621484196851f074e0c0406a808b065e0a9403d40d5804a0cbc28f8379009d022e0a880d500d6022c254805681170cc4290832d0a3e07440c8831305ee0bf417f808a81ab0cbc28f815e8117022c30780d508b22d4a0b3c6bf0329055e197851f02ae057e0278b33004905661c98e5682af14842c941518a36147c11a8012829f02d419440618a5a149403082210472077a0a5c005060200920a4c4bb196d032671e80c91c8505161d580c081670a6405941419dd208043264033815a00ca09fc31b027b16ac1958457034200ca09dc4270f4904e62eb802f1b5100560028014826f08044d64133866214b445e412b800a0142094c28f040607b2090cd8b1b120d4c6c741098022009207dcc51065103de0f2806681830e1c150838481370e74216844b06361922041c911070d019e04d8a3500c7019c0688e2d1c56020c0608e2f1c6600441d980c700c60e4c71c8e3504aa38c416b819b01ba35fc238855b0e8a06dc07b87588183020c0338e2b01a238b40608e3281a3019c008832f010603440538e35086238bc008810308be35fa068c0671c56034407a8e2e81a3019c7188e2b06ca00440418103098635fa033ca35010603ec0ba806717e22fb42d08631002203442968a311c9e205c30e85251c920af415985c30402176c20383bf02b1034671d8e4b01a239242838d1681a30d9400881250926130c1a3406781f6034409284ff1c7a019c07240d1865e020c07d80d1014e13fc0088108823b18d468d40d181f613fc06841098212170a07dc175010603ec71d8e411c8e0cbc08e8e3f014e390c0a386551c7a040c6c082910f46119c12d411d80220f5415e85c3194e080468a811d1c7a016c0018407155a360208ec10309a23602089ce570c6a3472088c63518ed0426102810481f705d404180fb02120acc7c980d11022392a068c2b31f2626941dc80d0821300442d1810902060f34725410981fe004415e83bf0efe361a07fc7b71c9503ee0ba808301f6004407f85c3040a393c082ce59020318d468f40ff8b32187429285c304020afc0f787e70576065a07dc52d01f6040c00888170b86081472740fb8a5a0044599881706fd03de20380f681a3346c4a28e54818317fc35c840708ce168c2014083946a04940098083018238b47158d13024a004c10a8e36818328d406081250026020c00882251ca1030604180d1024a004c06081751c75) (ReplayFast.packedGroup 6 0x1362d181330a5a1542023c09b01761ccc1c2401d803a00d402381e5003a00d42f28cab005a01cc5cc804c80e70074000804d80ce04b2023c0311c5d00d62298012803b107451a8035057a011c154801d013e201c6c0863519d5011e00e809f00ce15a42cf800d081a007432f809e8083019c04f401d806a28d4020835d08560072020c0350912047401a836505660cec2068029001900d601a8a3501ea38aa01ac047006a01b451a8e4100820392023c06d07160e141d68a35009a015c0238b9880af31242fa8056809b01b42938b99146a013402bcca707363902023c04700d9013601a838b070e119c02b806d065e00d41c58385075a0e1c2338f730bea0d0c1f78bbd1892029c3138cb301de003c276403580da01cc036807b001a14a4192819b02220cbc005800f006a0b14335804d01ae1ada03dc5e5081a23f463b4073808e2e62036c0f7013d011e023805e80d73614031c02d1955000e51a8e470006001c01e83b505c639aa001ca351c8e348c2ab87fb1ce2348c1dc89451cba091c20d87b90922363c01d8b271bc6348c0318003005a179465a40698b560342032c0390139000e6c7800300ca0032001cd8f081a28d4723849f1ce2348c28380031cca19cc71c4065805238e40018d2280c739740318d8f00022e6424d8cb480c7040c286869b146a391c738842700c638e43c084f307020d7c30881f51cc9018e248876500c9017e016805e808f271c00040459bea001471e4037805a17ba000cad5000a2be401b80011b0238f40028529001a39043648ca7008a1c4c0018e2a8003011c01b80050a5200341b282b30dbe0cec20681130002017c1468caa808f00dc0028529001a149c72a8d87008e0004732404788e60f9201bc0050a5200342938037008e397c6c382b50dc63e9c0708e311a36290c1a581ad1cc5011e27f8af9000a007428c82e4806f13fc57c80050a4e14647238e651cd615241cd805f1969000651a80050a4e14a4006835d09fe00dc02380010efe10c472a4047800a149c1ae84ff006e011c1948c2b0f59011e3db8e54806f360471580df1c7900767208d811c8e017c00e8ca70336068c0d38037008e38ac031839b0141018e14880370402003c4d64047843a2bc4023846b1232023a00ec6311b0239042ac8e3b00be329c32b8197032a003400e865507361f0471f405f811206a4022858080bb1f447204059881a085a02bc3e5001901060168ca70736003c19783ef0016010402c8386808301040d3805d15ea015c505819101ce1bcc07c822301250176016832f0016329c1cd800f07de016623380c90bfa08b42268407003e024202bcaf501a6039c50540419c820c94294800d081a01041ed8ca680871d4414889ae806300c403680451b0a00ec593812c806317946554009801203f2016c48d00861d8448f80410062038c004800b00d6017c152805700c61064113802c80af13dc25986d880870104018800900160174056848d00d6010c02f404181c6010408380cf1f620bcc47340418916010406580688083025c3018041032a06940d48025033601ec0e24041812e0a94301848b0322015c38781d50716112c18980af0872247c2b18024806302644c380e300e60094020819b0062016400c876100f70804200403180621054020805300fe0e8427d807b0e4101fe20b841100da038c04b80cf0596121c19081a5038a021c08d407b80f6064404b407b8fde13ec1d04041806210543878041074101e60cd8400808706940b5404180ae0f9c387403180e6004c4c3806d00e6010c071891f0cb61a0c00c8059021a0e2c5568281146a01744fb8201033613040d2846708360094035831305ba0a94185809701e200c402084fd14361bd437c8ef71e220d341bb8e7280831a0c233865b0836010403c81b504e60ee4042896f14b208cc0b486ca80f328d403c8d35036a159a03cc03d04d100c63418467146a001c01881f880e7038c0d48fa500ee1c3c23f88c480db038c1548267012e1374034c7ef0331018e28084f9092e1b6202fc0e3020e025c26e8497096612d403f405d80ae006403d404380da038c556830d0592017a006c00d000e0edc01e82e31ccd00be2758006801b00bc0828a351c8600346ef80431cda040c2d180731b1639841b2854905660af419d8339077d010e02182b31c6a1a4c2eb869506aa362c233828b0036347a021ca351c86010c73782b31f26347c0aa8a43075a295c6c54043808613fc72c4043820200be57c8e42801b003407b802f1c6900360068e591962010c033400d80ce32c4006835d1cde347c02e8d8b08e600dc3068a351c8501762eb8e590f2239b468f816105b100be68f8a351c8601146ef802f0506362a017c02f0c6a3962017c011005d011610e80b68087003c2eb869506aa362c233828b0486347a003c0071c92018c0038e49146a38ec0548e2d00d2375c02e8e4b0856010c03c8ca900d2001c7248a351c7602a47168dd70052393c02e8e4b1a2e087422481151c9a08c417780451ca605b404581cf0cc63942034c0071c9202a40348e2c815328d471d81e500ce375c07f805d80ba06a42f28ca880fb0a4401d81370189018e2ce85a700c6393a034ca351c7600442d583cd00d2392a003cd17146a001a034c1631c9e0acc2448dd700220f2402182ad00c7394c0228e4c800f)))) (q (q (ReplayFast.packedGroup 6 0x1404a4019805a00640538c22803300b475e807d1b49005e0168d90802706d41dc82b3057a0ad451f87bd02de3e4c35d8a9d047a08dc11981690d16091c1a481bd06c6133c21487770d7a036c3fb812905d1000e001803d0652004401840038002001400b8051006a000400a80190b561a541aa85930166119c145810f022e0af435780130046007400d8d631ace000c644401d9932373c0018dca802702cc0008015021e045c1aa8695090a16ac2c9832b146a0cc4006813d003a112c00f83850b6601bc1ee801304b20e5a011c001006a00640598015021e045c15c87e3053a3bb477b82bd06aa0a2c34a84670b56164c00b8a35066200ac0098037007607a43cc8241084e0d7c0d982db032a008c49b403b8d5e006c2ec4037800202cc00a810f022e0d54145869508ce0bb46b280e11ac100ae00080350032005434a848506aa0bd400b83b9053a3bdc000834d08361c8c21740238b1e16ca00cc29d0f563bb477b82bd0032000401a802b002e091c7a581b5037a17a4008803f077e366a00cc001006a00ac14e8ef70206168c00b8011079a00dc2968035000200543d18485069e02ec28481030b46005c0a1831900320e7400f838500460eb451584cd069900de2558d96805700ac01b8017006a004401f82bd0df60acc0088b270b8a00ec25d8c96807f0a7477b8a57152a12441d6838b069a085c20d83fe805700d40158491006e079400c4037806a00dc0158491090a07940008015002e196c20d829d1dee0d341d68385073a112c22d84550456162a01bc2bd0d7600dc1028a73094900de01680010b9e2c9c01d8cf8806b000401b803f006a28c42e78d48807f167400b803700220004103835f007e0c0451a865b082e0b0434184d7088214040ad862305a900fe00b8037006a167401f82b90082196c20b841b00963512020c035000208ec6a2403f80220f3201ac037002200dc01a82bd000200fc3ea8e82807f00d401b8e85002e0af400083011d160014198803f1d0e000c65c802d058500fe00080a71d12179c693403986b6000201bc0170256000201ac017000200140288531005300040028034802f00a42d58593146a005c00080051be600d60088180802f00a400080150d2a0d5414c801702ba045a00bc03100520d54145869508ce16ac2c98a35002e369400882431a79005e008835505161a5423385ab0b26000400a8a35002e04e412182711b45005e51a801704e234ea018c001005f00140124029946a00a47398001057a00bc2be8ea6805f00a451a8d35146a00a47398001000a37cc15e86bb053a3bb44b286151d420b0475240298002001451a80bf005201d40088001146a173c05c8cee805328d4008807508be3642013c02d068d008e000814306320054052401d827e1a5200cc001002a00140a18310802700140a1852b0f29003600081430952014c2408384801716942b4829905460004118824b062606940b340098a060e740414007800223c414c81db03ee08c435f400380220adc798819f07360f6c09785b706a100060008003000e0532001c00104fe000a003c0090001000e0098001801a0064005802701f6006400180270002001c1f486c31cbe008c7344019800200f4003400d8082000c01480030d4e002c000800707f60d1a005c00b0062000c005800d0032003c5de8caa8033002c0368e2e801b002c0008007065200e401f806a8007002c001800d1b0a009c0008007009e1a8401c8062801b0004003803f0006002c013804f0d41000e0018019004e000400384b7001900660138001000e00fc006c0c319d5000e0018001005d000e01a800d003200040038059003a03742078002803302c400680270002001c01b80430032062c29383cb00f5010e20682b30dbe0f9412485f4806b049401a8037024a00041a380270002001c1f98035824a000400383bd006a1a04033403580060004003846f0392009a005c00b004f28d4000805d000d00760008007072617b40d48ddc803332b40168d86801700642d5800a803328d40138001000e002c03b82b300ca1f44657400b80020f140034001803a13fc01a8075001600042ef400b8032007451a86c108ce01d401a84ff00060d540b1828b001a0acc13886931a3a006c6c440018336007427f80350632043c00c8075065e002c0d880010246046445085b3040204c43ae8035003a13fc00c8047146a1b0418d846700ea010c1c58385075a0f7402b81330f69010e05a80030242053c3d6800f01e6010c6524047946a140428481448033007427f8a35006a00b4023801900be105c1dd804d045602342c08509034a008202fc019006a007427f804700be0094016800d00d21044046809105a601c40ca8b010b0204f4109876880e3080403c4021818201540104069806a007451a831905721f8c00f806900e20d540684071946a00d415180d080d300d418c801d09fe000c0dd819905160ac434a80e108ce0bb473440219172065200fc4ff00e1006600e84ff008e017c012802d130e02bc00c8021003e200c026846500d201c649481a50afe020418d869480d300d400e8a350b660e5c29c852b00d204d2026ca3500561b1432d4047803a00d427f805f004a28d43d1809b0176011c2428319069e0e141ee81a5009a186c068404d8f4601c4026818f03b21b5c14383f90c11) (ReplayFast.packedGroup 4 0xb407580ed0b02015404140098006006400880010602050c51a8017005a004c2ef800900b606942e184070042154a00bc0010032004400b82bc80330064009c0030002173c51a8b730026003a00cc0110ac205d400c8a35001d006600c88fd095a0c7c1c58467070e31f200cc0110002101c206801919b2170c01c85cb040233543f38cda8033004400085cf04ea17342e18201190232143f38c86802f00142688026802b00b46ca400f8006003c00b80151d59005e001800f0002050c022801d1cea004415e86ab1a6e0efc3cc84bd1b3d0056001800f0002050c022801d1cea00443c8845f1b3d003e0078001000a0054159802f00220f240134015856600040028109001e006c1e480170002001401282bd065e0424007801b05660f2400a8147164e000400280250faa00b46c88da10afa006200dc001000a009408481e50056197c203840d0002001401282bd02861f545c38da11b4a01840f1400f8002001400d801f001e32dc64f801100562e1c647400f801e006c011802b02920aca015c02b006300045448923033606cc15e84010d560502015c001000a37943c886a71246340c6fe8dfb036615d2011c00f05660e3c055401f8006000400286390ac2331a00ec0030002173c69b401b8002006c00882b30b9e12ec63d401b8002)) (q (ReplayFast.packedGroup 3 0x3c018801304ea36dc0058261164d002e0018cf31b7636e432a80031b760adc333800f00020d7409d8dbd0a5a002c321401380020014012803100022e1c0018a35001e0d740e58dbe8013002400b8011000228d4007801504ea004c15982b5053a3e4c54e80190c6a34ac330874f0e0e06d40de8d31083608c43364019800612ec65d40158006000451a800f002e0c0400c8e811d2a000c1d982b30d3e3c4465d80490029006651a800f023e05d400bc001000a014428540098002001400480248027000c15b8f3100020c040168013002e024c20386f3095a0e2c041401780020c0410088f11436066c2c040138006) (q (ReplayFast.packedGroup 2 0x140128003006200a2001c001000a00940088001000a009451a800f000e09d400586a705660af4359835f001a000c31a83bf19e900362cf8569054628d4000832f0286029c1108729001a054c27780328007000c051400b88be00040028025146a003c018800b0c6a10c467c400b800600040028025146a) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34192 : (runProg 6 (evenMask 217) (s34192,get4 s34192 0) p34192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h7 h9 h34 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u71 := (R u7 Z300 7)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3938,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨(R Z2133 u73 73),Z6444,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3043,Z7539,Z3043,Z3043⟩⟩,⟨⟨(R Z403 u71 71),Z4397,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1451 96),Z5669,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,(R Z6926 u75 75),Z2329,Z2329⟩,⟨(R Z3262 u119 119),Z7705,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z766,Z4713,Z766,Z766⟩,⟨(R u96 Z1608 96),Z5828,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R Z7309 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3501⟩,⟨⟨(R u68 Z1025 68),Z5144,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1899,(R Z6284 u75 75),Z1899,Z1899⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7414,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4113,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u74 Z1343 74),Z5407,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2203,Z6570,Z2203,Z2203⟩,⟨Z3088,(R Z7559 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4501,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5706,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2347,Z6952,Z2347,Z2347⟩,⟨Z3323,Z7770,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5862,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2518 113),(R Z7330 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩,⟨⟨(R Z1116 u21 21),Z5227,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6324,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2930 113),Z7455,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3811⟩⟩,⟨⟨⟨Z247,Z4197,Z247,Z247⟩,⟨Z1380,Z5529,Z1380,Z1380⟩,⟨(R Z2240 u75 75),(R Z6612 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7600 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4613,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1532 32),Z5744,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),Z6989,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z7797,Z3385,Z3385⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4910,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),Z6042,(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨Z2647,(R Z7369 u75 75),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u32 Z1209 32),Z5263,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u71 71),Z6358,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2978,(R Z7474 u118 118),Z2978,Z2978⟩,Z3847⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4277,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1412 u75 75),Z5576,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2281 112),(R Z6680 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z7620,Z3182,Z3182⟩⟩,⟨⟨(R Z697 u10 10),Z4665,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1574 32),Z5779,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R Z7022 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3443⟩,⟨⟨(R Z985 u81 81),Z5069,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1819 34),(R Z6234 u75 75),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2678,(R (R Z7390 u75 75) u118 118),Z2678,Z2678⟩,Z3668⟩,⟨⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6399,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7499,Z2999,Z2999⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1329,Z5370,Z1329,Z1329⟩,⟨(R u34 Z2138 34),Z6499,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3048,Z7544,Z3048,Z3048⟩⟩,⟨⟨(R u74 Z504 74),Z4413,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z5681,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,(R Z6931 u75 75),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7710,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z774 u71 71),Z4725,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1633 32),Z5832,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),(R Z7314 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3508⟩,⟨⟨Z1030,Z5164,Z1030,Z1030⟩,⟨(R (R Z1923 u69 69) u117 117),Z6294,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2841 55),(R Z7418 u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4137,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u74 Z1350 74),Z5416,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨Z3100,Z7566,Z3100,Z3100⟩⟩,⟨⟨(R Z590 u4 4),Z4521,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u85 Z1509 85),Z5720,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2352 48),Z6963,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3327,Z7775,Z3327,Z3327⟩⟩,⟨⟨(R Z905 u50 50),Z4850,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1657 96),Z5867,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2557 113),(R Z7346 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3577⟩,⟨⟨(R u85 Z1127 85),Z5236,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6332 u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2937 113),Z7460,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3818⟩⟩,⟨⟨⟨Z267,Z4212,Z267,Z267⟩,⟨Z1388,Z5541,Z1388,Z1388⟩,⟨(R u48 Z2249 48),Z6628,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),Z7605,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5752,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),Z7003,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R Z7803 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5001,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6058,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7374 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R u32 Z1216 32),Z5267,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u71 71) u119 119),Z6368,(R (R Z2029 u71 71) u119 119),(R (R Z2029 u71 71) u119 119)⟩,⟨Z2987,(R Z7481 u118 118),Z2987,Z2987⟩,Z3853⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4301,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u32 Z1419 32),Z5584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R Z6688 u118 118),Z2306,Z2306⟩,⟨(R Z3208 u118 118),(R Z7625 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z705,Z4677,Z705,Z705⟩,⟨(R u32 Z1579 32),Z5794,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R Z7293 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3449⟩,⟨⟨Z990,Z5083,Z990,Z990⟩,⟨(R u68 Z1854 68),(R Z6240 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2749,(R Z7397 u75 75),Z2749,Z2749⟩,Z3701⟩,⟨⟨(R Z1275 u9 9),Z5308,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2073 112),Z6414,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,Z7515,Z3018,Z3018⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4017,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1335,Z5389,Z1335,Z1335⟩,⟨(R u74 Z2166 74),Z6506,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3052,Z7549,Z3052,Z3052⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4449,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1485,Z5686,Z1485,Z1485⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7715,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4757,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5837,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R Z7319 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3514⟩,⟨⟨(R u85 Z1070 85),Z5186,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1929 34),Z6300,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7435,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3769⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4161,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1360,Z5482,Z1360,Z1360⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,⟨Z3105,Z7582,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4545,Z618,Z618⟩,⟨Z1515,Z5729,Z1515,Z1515⟩,⟨(R u48 Z2364 48),Z6968,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R Z7782 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z920,Z4877,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7351 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R Z1147 u118 118),Z5249,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u7 Z1984 7),Z6344,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2958,Z7465,Z2958,Z2958⟩,Z3823⟩⟩,⟨⟨⟨Z288,Z4229,Z288,Z288⟩,⟨Z1399,Z5560,Z1399,Z1399⟩,⟨(R u48 Z2260 48),Z6648,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),Z7610,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z4636,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1556 96),Z5765,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),Z7008,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7816,Z3427,Z3427⟩⟩,⟨⟨Z968,Z5058,Z968,Z968⟩,⟨Z1797,Z6076,Z1797,Z1797⟩,⟨Z2669,(R (R Z7378 u75 75) u118 118),Z2669,Z2669⟩,Z3645⟩,⟨⟨(R u96 Z1229 96),Z5286,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z6382 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,Z7488,Z2991,Z2991⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R Z322 u3 3) 7),Z4345,(R u7 (R Z322 u3 3) 7),(R u7 (R Z322 u3 3) 7)⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,Z6712,Z2313,Z2313⟩,⟨(R u55 Z3228 55),Z7632,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R u96 Z1600 96),Z5813,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2466 48),(R Z7299 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3460⟩,⟨⟨(R Z1015 u4 4),Z5122,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1873,(R Z6264 u75 75),Z1873,Z1873⟩,⟨(R (R Z2756 u50 50) u53 53),Z7403,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3708⟩,⟨⟨Z1281,Z5332,Z1281,Z1281⟩,⟨Z2084,Z6419,Z2084,Z2084⟩,⟨Z3026,Z7521,Z3026,Z3026⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z4037,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u74 Z1339 74),Z5395,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2183 u98 98),(R Z6516 u118 118),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3077,Z7554,Z3077,Z3077⟩⟩,⟨⟨Z522,Z4489,Z522,Z522⟩,⟨(R u85 Z1497 85),Z5694,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2343,Z6945,Z2343,Z2343⟩,⟨Z3319,Z7720,Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4773,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2508 113),(R Z7325 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5203,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1941 34),Z6316,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2921 113),(R Z7439 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4177,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨Z2236,Z6602,Z2236,Z2236⟩,⟨Z3121,Z7587,Z3121,Z3121⟩⟩,⟨⟨Z632,Z4589,Z632,Z632⟩,⟨(R u32 Z1522 32),Z5738,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),Z6984,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R Z7790 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4893,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u34 Z1730 34),(R Z5934 u118 118),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R Z2626 u119 119),(R Z7364 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3617⟩,⟨⟨(R u85 Z1185 85),Z5258,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6350,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7469 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4241,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1408,Z5564,Z1408,Z1408⟩,⟨(R u112 Z2274 112),Z6664,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,Z7615,Z3175,Z3175⟩⟩,⟨⟨Z679,Z4645,Z679,Z679⟩,⟨(R u96 Z1560 96),Z5775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),Z7013,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R Z7825 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z980,Z5063,Z980,Z980⟩,⟨Z1814,(R Z6084 u118 118),Z1814,Z1814⟩,⟨Z2674,(R Z7385 u75 75),Z2674,Z2674⟩,Z3661⟩,⟨⟨(R u96 Z1238 96),Z5292,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6394,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2995,Z7494,Z2995,Z2995⟩,Z3863⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4361,(R u7 Z356 7),(R u7 Z356 7)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,(R Z6921 u75 75),Z2319,Z2319⟩,⟨Z3256,(R Z7700 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z739 7),Z4701,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u96 Z1604 96),Z5824,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z7304 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3495⟩,⟨⟨(R u68 Z1021 68),Z5137,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1893 u33 33),(R Z6272 u75 75),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u55 Z2796 55),Z7408,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3735⟩,⟨⟨(R Z1302 u81 81),Z5353,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2110,Z6428,Z2110,Z2110⟩,⟨Z3035,(R Z7534 u118 118),Z3035,Z3035⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1312,Z5365,Z1312,Z1312⟩,⟨(R Z2134 u73 73),Z6446,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3044,Z7540,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z497 74),Z4401,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1452 96),Z5671,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2330,(R (R Z6927 u75 75) u118 118),Z2330,Z2330⟩,⟨Z3264,Z7706,Z3264,Z3264⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4717,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1624,Z5829,Z1624,Z1624⟩,⟨(R u112 Z2478 112),(R Z7311 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3503⟩,⟨⟨(R u68 Z1027 68),Z5145,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1919 u69 69),(R Z6288 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7415,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4117,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u74 Z1347 74),Z5408,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨Z3092,(R Z7560 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4505,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1503 85),Z5707,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2349 48),(R Z6954 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,(R Z7771 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4822,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1654 96),Z5863,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7331 u75 75),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3566⟩,⟨⟨(R u85 Z1122 85),Z5230,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1972 u98 98),Z6326,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2933 113),(R Z7456 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3813⟩⟩,⟨⟨⟨Z261,Z4201,Z261,Z261⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨(R Z2241 u75 75),Z6620,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3141,Z7602,Z3141,Z3141⟩⟩,⟨⟨(R Z641 u9 9),Z4617,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1533 32),Z5745,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),Z6991,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7798 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z936,Z4916,Z936,Z936⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨Z2648,(R Z7370 u75 75),Z2648,Z2648⟩,Z3633⟩,⟨⟨(R u32 Z1210 32),Z5264,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u71 71) u119 119),Z6359,(R (R Z2026 u71 71) u119 119),(R (R Z2026 u71 71) u119 119)⟩,⟨Z2984,Z7476,Z2984,Z2984⟩,Z3848⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4281,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1413,Z5577,Z1413,Z1413⟩,⟨(R u112 Z2285 112),(R Z6682 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,Z7621,Z3184,Z3184⟩⟩,⟨⟨(R u74 Z702 74),Z4669,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1575 32),Z5784,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),Z7025,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3445⟩,⟨⟨(R Z986 u81 81),Z5070,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u34 Z1820 34),(R Z6236 u75 75),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2679,(R (R Z7391 u75 75) u118 118),Z2679,Z2679⟩,Z3670⟩,⟨⟨(R u96 Z1247 96),Z5304,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6400,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,Z7500,Z3005,Z3005⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3993,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R Z1330 u10 10),Z5374,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u34 Z2141 34),Z6500,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3049,Z7545,Z3049,Z3049⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4417,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1466,Z5683,Z1466,Z1466⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7711,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4729,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1642 32),Z5833,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R (R Z7315 u75 75) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3509⟩,⟨⟨(R u68 Z1031 68),Z5183,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1924,Z6295,Z1924,Z1924⟩,⟨(R u55 Z2843 55),Z7420,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4148,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u74 Z1352 74),Z5453,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2217,(R Z6584 u118 118),Z2217,Z2217⟩,⟨Z3101,Z7579,Z3101,Z3101⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4529,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u85 Z1510 85),Z5724,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2360 48),Z6964,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z7777 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z906 u50 50),Z4854,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1658 96),Z5868,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z7347 u75 75),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3589⟩,⟨⟨(R u85 Z1129 85),Z5239,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6338,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2939 113),Z7461,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3820⟩⟩,⟨⟨⟨Z270,Z4217,Z270,Z270⟩,⟨Z1390,Z5543,Z1390,Z1390⟩,⟨(R u48 Z2254 48),Z6632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),Z7606,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z660,Z4629,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5760,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R Z7004 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7806,Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5007,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6066,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2663,(R Z7375 u75 75),Z2663,Z2663⟩,Z3641⟩,⟨⟨(R u32 Z1218 32),Z5269,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z6370,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R Z7482 u118 118),Z2988,Z2988⟩,Z3854⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4317,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u32 Z1424 32),Z5585,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2307,Z6704,Z2307,Z2307⟩,⟨(R Z3210 u118 118),(R Z7626 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u74 Z714 74),Z4681,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1581 32),Z5801,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7294 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452⟩,⟨⟨Z993,Z5097,Z993,Z993⟩,⟨(R u68 Z1863 68),(R Z6244 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2750,Z7398,Z2750,Z2750⟩,Z3703⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5309,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z6416,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7516,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4025,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u74 Z1336 74),Z5391,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2168,Z6508,Z2168,Z2168⟩,⟨Z3054,Z7550,Z3054,Z3054⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4477,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1487 u21 21),Z5687,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2340,Z6939,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7716,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4759,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R Z7321 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3527⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5189,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1930 34),Z6306,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7436,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4169,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1362,Z5498,Z1362,Z1362⟩,⟨Z2227,Z6596,Z2227,Z2227⟩,⟨Z3108,(R Z7583 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z621,Z4549,Z621,Z621⟩,⟨Z1519,Z5730,Z1519,Z1519⟩,⟨(R u112 Z2375 112),Z6969,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩,⟨⟨Z922,Z4879,Z922,Z922⟩,⟨(R u34 Z1723 34),Z5872,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2615 113),(R Z7352 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3614⟩,⟨⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R u55 Z1989 55),Z6346,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2959,Z7466,Z2959,Z2959⟩,Z3824⟩⟩,⟨⟨⟨Z289,Z4233,Z289,Z289⟩,⟨Z1401,Z5561,Z1401,Z1401⟩,⟨(R u48 Z2261 48),Z6650,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7611,Z3158,Z3158⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4637,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5766,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),Z7009,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,(R Z7818 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z969,Z5060,Z969,Z969⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨Z2671,(R Z7381 u75 75),Z2671,Z2671⟩,Z3647⟩,⟨⟨(R u96 Z1232 96),Z5288,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6384 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2992,Z7490,Z2992,Z2992⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R Z323 u3 3) 7),Z4349,(R u7 (R Z323 u3 3) 7),(R u7 (R Z323 u3 3) 7)⟩,⟨(R u32 Z1431 32),Z5624,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R Z6917 u75 75),Z2314,Z2314⟩,⟨Z3234,Z7697,Z3234,Z3234⟩⟩,⟨⟨(R u7 Z735 7),Z4693,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u96 Z1601 96),Z5815,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2467 48),(R Z7300 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3488⟩,⟨⟨Z1017,Z5127,Z1017,Z1017⟩,⟨Z1880,(R Z6265 u75 75),Z1880,Z1880⟩,⟨(R (R Z2757 u50 50) u53 53),Z7404,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3710⟩,⟨⟨Z1287,Z5336,Z1287,Z1287⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6420,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z7531,Z3028,Z3028⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z4041,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3078,Z7555,Z3078,Z3078⟩⟩,⟨⟨Z531,Z4492,Z531,Z531⟩,⟨Z1498,Z5697,Z1498,Z1498⟩,⟨Z2344,Z6946,Z2344,Z2344⟩,⟨Z3320,(R Z7724 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4774,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5857,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2509 113),(R Z7326 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩,⟨⟨Z1095,Z5211,Z1095,Z1095⟩,⟨(R u34 Z1943 34),Z6318,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2924 113),Z7442,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4181,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,Z5513,Z1374,Z1374⟩,⟨(R Z2237 u75 75),Z6604,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7597,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z633,Z4597,Z633,Z633⟩,⟨(R u32 Z1523 32),Z5741,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),Z6985,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨(R Z931 u81 81),Z4900,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5942,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2628,(R (R Z7365 u75 75) u118 118),Z2628,Z2628⟩,Z3618⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5259,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2004,Z6351,Z2004,Z2004⟩,⟨(R (R Z2968 u50 50) u57 57),Z7471,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4245,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1409 u75 75),Z5565,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2275 112),Z6668,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3176,Z7616,Z3176,Z3176⟩⟩,⟨⟨(R Z692 u10 10),Z4648,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1561 96),Z5776,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),Z7014,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R Z7834 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z981,Z5066,Z981,Z981⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨Z2675,(R Z7386 u75 75),Z2675,Z2675⟩,Z3663⟩,⟨⟨(R u96 Z1241 96),Z5293,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6396,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2996,Z7495,Z2996,Z2996⟩,Z3864⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4365,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5658,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2326,(R Z6923 u75 75),Z2326,Z2326⟩,⟨(R Z3259 u119 119),Z7702,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u7 Z741 7),Z4705,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R u96 Z1605 96),Z5825,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),(R Z7305 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3496⟩,⟨⟨Z1022,Z5141,Z1022,Z1022⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6274 u75 75) u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u55 Z2797 55),Z7409,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3739⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5359,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2121,(R Z6432 u118 118),Z2121,Z2121⟩,⟨Z3037,Z7536,Z3037,Z3037⟩,Z3894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3954,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1316,Z5368,Z1316,Z1316⟩,⟨(R Z2135 u73 73),Z6448,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3046,(R Z7541 u118 118),Z3046,Z3046⟩⟩,⟨⟨(R u74 Z498 74),Z4405,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1456 96),Z5674,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,(R Z6929 u75 75),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7707 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4720,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1628 32),Z5830,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R Z7312 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3505⟩,⟨⟨Z1028,Z5146,Z1028,Z1028⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6290 u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7416,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4121,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1348,Z5413,Z1348,Z1348⟩,⟨Z2205,Z6574,Z2205,Z2205⟩,⟨Z3093,Z7564,Z3093,Z3093⟩⟩,⟨⟨Z565,Z4509,Z565,Z565⟩,⟨(R u85 Z1506 85),Z5712,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2350 48),Z6960,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,Z7773,Z3325,Z3325⟩⟩,⟨⟨Z883,Z4843,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5864,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),(R Z7344 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R u85 Z1124 85),Z5231,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6328,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2934 113),Z7458,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3816⟩⟩,⟨⟨⟨Z262,Z4205,Z262,Z262⟩,⟨Z1382,Z5537,Z1382,Z1382⟩,⟨(R u48 Z2247 48),Z6624,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7603,Z3147,Z3147⟩⟩,⟨⟨(R Z643 u9 9),Z4620,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1534 32),Z5746,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),Z7001,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7801,Z3393,Z3393⟩⟩,⟨⟨Z941,Z4926,Z941,Z941⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7371 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R u32 Z1212 32),Z5265,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2027 u71 71) u119 119),Z6360,(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2985,Z7477,Z2985,Z2985⟩,Z3849⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4289,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u32 Z1414 32),Z5580,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),(R Z6684 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u118 118),Z7622,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u74 Z703 74),Z4673,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1576 32),Z5785,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R Z7028 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3446⟩,⟨⟨(R Z988 u81 81),Z5071,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u34 Z1821 34),(R Z6238 u75 75),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2680,(R Z7395 u75 75),Z2680,Z2680⟩,Z3697⟩,⟨⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R u112 Z2070 112),Z6406,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,Z7513,Z3006,Z3006⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3997,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1331 u10 10),Z5376,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u34 Z2144 34),Z6502,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3050,Z7546,Z3050,Z3050⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4433,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1472,Z5684,Z1472,Z1472⟩,⟨Z2337,Z6935,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7712,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4732,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5834,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R Z7317 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3510⟩,⟨⟨(R u68 Z1034 68),Z5184,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u34 Z1925 34),Z6296,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2866,Z7421,Z2866,Z2866⟩,Z3765⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4153,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u74 Z1353 74),Z5459,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2218,Z6590,Z2218,Z2218⟩,⟨Z3103,Z7580,Z3103,Z3103⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4533,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨Z1511,Z5726,Z1511,Z1511⟩,⟨(R u48 Z2361 48),Z6965,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7780,Z3331,Z3331⟩⟩,⟨⟨(R Z907 u50 50),Z4860,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5869,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7348 u75 75) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨Z1133,Z5242,Z1133,Z1133⟩,⟨Z1977,Z6340,Z1977,Z1977⟩,⟨Z2942,Z7462,Z2942,Z2942⟩,Z3821⟩⟩,⟨⟨⟨Z272,Z4221,Z272,Z272⟩,⟨Z1395,Z5547,Z1395,Z1395⟩,⟨(R u48 Z2255 48),(R Z6636 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z7607 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4632,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5763,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),Z7006,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,(R Z7809 u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5028,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6070,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2664,(R Z7376 u75 75),Z2664,Z2664⟩,Z3642⟩,⟨⟨(R u32 Z1219 32),Z5272,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z6372,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2989,Z7486,Z2989,Z2989⟩,Z3855⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4333,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2308,Z6708,Z2308,Z2308⟩,⟨Z3211,Z7630,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z715 74),Z4685,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1582 32),Z5806,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),(R Z7296 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3454⟩,⟨⟨(R Z1010 u4 4),Z5104,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1865 u98 98),(R Z6252 u75 75),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2754,Z7400,Z2754,Z2754⟩,Z3704⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5312,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),Z6417,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7517 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4029,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1337,Z5393,Z1337,Z1337⟩,⟨(R u74 Z2169 74),Z6510,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3055,Z7551,Z3055,Z3055⟩⟩,⟨⟨Z518,Z4481,Z518,Z518⟩,⟨(R Z1488 u21 21),Z5692,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2341,(R Z6941 u118 118),Z2341,Z2341⟩,⟨Z3317,Z7717,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4763,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5853,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z7323 u75 75),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3528⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5192,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1931 34),Z6308,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7437,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4172,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1363,Z5505,Z1363,Z1363⟩,⟨Z2229,Z6598,Z2229,Z2229⟩,⟨Z3109,Z7585,Z3109,Z3109⟩⟩,⟨⟨Z622,Z4572,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5731,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2376 112),Z6970,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z7788 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z924,Z4880,Z924,Z924⟩,⟨(R u34 Z1725 34),Z5895,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2616 113),(R Z7362 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨(R u55 (R u7 Z1167 7) 55),Z5253,(R u55 (R u7 Z1167 7) 55),(R u55 (R u7 Z1167 7) 55)⟩,⟨(R u7 Z1990 7),Z6348,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2962,Z7467,Z2962,Z2962⟩,Z3826⟩⟩,⟨⟨⟨Z293,Z4236,Z293,Z293⟩,⟨Z1404,Z5562,Z1404,Z1404⟩,⟨(R u112 Z2269 112),Z6652,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,Z7612,Z3163,Z3163⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4641,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5767,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),Z7010,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,Z7820,Z3430,Z3430⟩⟩,⟨⟨Z972,Z5061,Z972,Z972⟩,⟨Z1808,(R Z6081 u118 118),Z1808,Z1808⟩,⟨Z2672,(R Z7382 u75 75),Z2672,Z2672⟩,Z3649⟩,⟨⟨(R u96 Z1235 96),Z5289,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6390,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2993,Z7492,Z2993,Z2993⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z326 u3 3) 7),Z4353,(R u7 (R Z326 u3 3) 7),(R u7 (R Z326 u3 3) 7)⟩,⟨(R u32 Z1432 32),Z5630,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z6918 u75 75),Z2315,Z2315⟩,⟨Z3249,Z7698,Z3249,Z3249⟩⟩,⟨⟨Z737,Z4696,Z737,Z737⟩,⟨(R u96 Z1602 96),Z5816,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),(R Z7301 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3489⟩,⟨⟨(R u68 Z1018 68),Z5132,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1886,(R Z6268 u75 75),Z1886,Z1886⟩,⟨(R (R Z2759 u50 50) u53 53),Z7405,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3722⟩,⟨⟨Z1293,Z5337,Z1293,Z1293⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6424,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7532,Z3031,Z3031⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z4045,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u74 Z1341 74),Z5404,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2193,Z6528,Z2193,Z2193⟩,⟨Z3080,Z7556,Z3080,Z3080⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4493,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1499,Z5702,Z1499,Z1499⟩,⟨Z2345,Z6948,Z2345,Z2345⟩,⟨Z3321,Z7732,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4778,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5859,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2512 113),(R (R Z7327 u75 75) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨Z1111,Z5217,Z1111,Z1111⟩,⟨Z1954,Z6320,Z1954,Z1954⟩,⟨(R u113 Z2927 113),Z7453,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4185,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨(R Z2238 u75 75),Z6608,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3128 u57 57),Z7598,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z634,Z4605,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5742,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),Z6986,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,Z7795,Z3380,Z3380⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4903,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),(R Z6038 u75 75),(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨Z2645,(R Z7367 u75 75),Z2645,Z2645⟩,Z3619⟩,⟨⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z2014,Z6352,Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),Z7472,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3830⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4249,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1410 u75 75),Z5573,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2279 112),Z6670,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,Z7617,Z3180,Z3180⟩⟩,⟨⟨(R Z694 u10 10),Z4653,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1572,Z5777,Z1572,Z1572⟩,⟨(R u112 Z2431 112),Z7016,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R Z7835 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z983 u81 81),Z5067,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1817,Z6092,Z1817,Z1817⟩,⟨Z2676,(R Z7387 u75 75),Z2676,Z2676⟩,Z3665⟩,⟨⟨(R u96 Z1242 96),Z5298,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z6397,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2997,(R Z7496 u118 118),Z2997,Z2997⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4385,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1446 96),Z5666,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,(R Z6924 u75 75),Z2327,Z2327⟩,⟨Z3260,Z7703,Z3260,Z3260⟩⟩,⟨⟨Z743,Z4708,Z743,Z743⟩,⟨(R u96 Z1606 96),Z5826,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),(R Z7306 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3498⟩,⟨⟨(R u68 Z1023 68),Z5142,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6276 u75 75) u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u55 Z2807 55),Z7410,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3756⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5360,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2130,Z6440,Z2130,Z2130⟩,⟨Z3041,Z7537,Z3041,Z3041⟩,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3981,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1328 u10 10),Z5369,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2136,Z6497,Z2136,Z2136⟩,⟨Z3047,Z7543,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z501 74),Z4408,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1457 96),Z5679,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2334,(R Z6930 u75 75),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7709,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z4721,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1632 32),Z5831,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2480 112),(R Z7313 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3506⟩,⟨⟨(R u68 Z1029 68),Z5147,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6292 u75 75),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2840,Z7417,Z2840,Z2840⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4124,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u74 Z1349 74),Z5414,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z6576,Z2209,Z2209⟩,⟨Z3099,Z7565,Z3099,Z3099⟩⟩,⟨⟨(R Z588 u10 10),Z4512,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1507 85),Z5713,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2351 48),Z6962,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,Z7774,Z3326,Z3326⟩⟩,⟨⟨Z897,Z4848,Z897,Z897⟩,⟨(R u96 Z1656 96),Z5865,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),(R Z7345 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩,⟨⟨(R u85 Z1126 85),Z5234,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1974 u118 118),(R Z6330 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2936 113),Z7459,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3817⟩⟩,⟨⟨⟨Z263,Z4209,Z263,Z263⟩,⟨Z1385,Z5540,Z1385,Z1385⟩,⟨(R u48 Z2248 48),Z6626,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,Z7604,Z3150,Z3150⟩⟩,⟨⟨(R Z644 u9 9),Z4625,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1535 32),Z5747,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2401,Z7002,Z2401,Z2401⟩,⟨Z3394,Z7802,Z3394,Z3394⟩⟩,⟨⟨(R Z958 u51 51),Z4932,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6050,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7372 u75 75) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3637⟩,⟨⟨(R u32 Z1215 32),Z5266,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u71 71) u119 119),Z6366,(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨Z2986,(R Z7480 u118 118),Z2986,Z2986⟩,Z3852⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4293,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u32 Z1418 32),Z5581,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,(R Z6686 u118 118),Z2295,Z2295⟩,⟨Z3207,(R Z7624 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z704 74),Z4676,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1578 32),Z5787,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),(R Z7029 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3447⟩,⟨⟨Z989,Z5072,Z989,Z989⟩,⟨(R u68 Z1853 68),(R Z6239 u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2748,(R Z7396 u75 75),Z2748,Z2748⟩,Z3699⟩,⟨⟨Z1255,Z5306,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z6408,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,Z7514,Z3009,Z3009⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4013,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1333 u10 10),Z5381,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2159 u10 10),Z6504,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3051,(R Z7547 u118 118),Z3051,Z3051⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4445,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1473,Z5685,Z1473,Z1473⟩,⟨Z2338,Z6937,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7713 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5836,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R Z7318 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3512⟩,⟨⟨Z1037,Z5185,Z1037,Z1037⟩,⟨Z1927,Z6298,Z1927,Z1927⟩,⟨Z2885,Z7422,Z2885,Z2885⟩,Z3767⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4157,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1355,Z5480,Z1355,Z1355⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨Z3104,Z7581,Z3104,Z3104⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4537,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u85 Z1512 85),Z5727,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2362 48),(R Z6966 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7781,Z3333,Z3333⟩⟩,⟨⟨(R Z908 u50 50),Z4875,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7350 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨Z1138,Z5247,Z1138,Z1138⟩,⟨(R u55 Z1980 55),Z6342,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2946,(R Z7463 u118 118),Z2946,Z2946⟩,Z3822⟩⟩,⟨⟨⟨Z287,Z4225,Z287,Z287⟩,⟨Z1397,Z5548,Z1397,Z1397⟩,⟨(R u48 Z2259 48),Z6644,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),Z7609,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4633,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5764,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),Z7007,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,(R Z7811 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z967,Z5053,Z967,Z967⟩,⟨Z1796,Z6074,Z1796,Z1796⟩,⟨Z2668,(R Z7377 u75 75),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R u32 Z1221 32),Z5284,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6374,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2990,Z7487,Z2990,Z2990⟩,Z3856⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4337,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u32 Z1426 32),Z5597,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,Z6710,Z2312,Z2312⟩,⟨(R u55 Z3222 55),Z7631,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z721,Z4689,Z721,Z721⟩,⟨(R u96 Z1599 96),Z5810,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),(R Z7298 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456⟩,⟨⟨(R Z1014 u4 4),Z5107,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1871,(R Z6260 u75 75),Z1871,Z1871⟩,⟨(R (R Z2755 u50 50) u53 53),Z7402,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3706⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5330,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),Z7520,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1338,Z5394,Z1338,Z1338⟩,⟨(R u74 Z2172 74),Z6512,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,(R Z7552 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z519,Z4485,Z519,Z519⟩,⟨(R Z1490 u21 21),Z5693,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,⟨Z3318,(R Z7718 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4768,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2506 113),(R Z7324 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3553⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5197,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,Z6314,Z1934,Z1934⟩,⟨(R Z2892 u118 118),Z7438,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4173,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1371,Z5507,Z1371,Z1371⟩,⟨Z2232,Z6600,Z2232,Z2232⟩,⟨Z3115,Z7586,Z3115,Z3115⟩⟩,⟨⟨Z628,Z4585,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5733,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2377 112),Z6983,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R Z7789 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z927,Z4882,Z927,Z927⟩,⟨(R u34 Z1727 34),Z5930,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2617 113),(R Z7363 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩,⟨⟨(R u85 Z1175 85),Z5257,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6349,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z2965,Z7468,Z2965,Z2965⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4237,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1407 u75 75),Z5563,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2273 112),(R Z6656 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3167,(R Z7613 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨(R u96 Z1559 96),Z5774,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7011 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R Z7824 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z979,Z5062,Z979,Z979⟩,⟨Z1809,(R Z6082 u118 118),Z1809,Z1809⟩,⟨Z2673,(R (R Z7383 u75 75) u118 118),Z2673,Z2673⟩,Z3651⟩,⟨⟨(R u96 Z1236 96),Z5291,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6392,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2994,Z7493,Z2994,Z2994⟩,Z3862⟩⟩,⟨⟨⟨Z353,Z4357,Z353,Z353⟩,⟨(R u96 Z1440 96),Z5648,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2317,(R Z6919 u75 75),Z2317,Z2317⟩,⟨Z3250,Z7699,Z3250,Z3250⟩⟩,⟨⟨(R u7 Z738 7),Z4697,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u96 Z1603 96),Z5823,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),(R (R Z7302 u75 75) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3491⟩,⟨⟨Z1019,Z5133,Z1019,Z1019⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6270 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u55 Z2795 55),(R Z7406 u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3724⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5339,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6426,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7533,Z3032,Z3032⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u68 Z175 68),Z4101,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1342,Z5405,Z1342,Z1342⟩,⟨Z2202,Z6532,Z2202,Z2202⟩,⟨Z3087,(R Z7558 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4497,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),Z5704,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2346,Z6950,Z2346,Z2346⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5861,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2513 113),(R Z7329 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3561⟩,⟨⟨Z1114,Z5224,Z1114,Z1114⟩,⟨Z1959,Z6322,Z1959,Z1959⟩,⟨(R u113 Z2928 113),Z7454,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4193,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨(R Z2239 u75 75),(R Z6610 u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7599,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z638,Z4609,Z638,Z638⟩,⟨(R u32 Z1531 32),Z5743,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),(R Z6987 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,Z7796,Z3384,Z3384⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4904,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),(R Z6040 u75 75),(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨Z2646,(R Z7368 u75 75),Z2646,Z2646⟩,Z3620⟩,⟨⟨(R u32 Z1206 32),Z5262,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u119 119),Z6357,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7473,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4269,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),Z5574,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2280 112),Z6672,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R Z7618 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z695,Z4661,Z695,Z695⟩,⟨(R u32 Z1573 32),Z5778,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R Z7017 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3439⟩,⟨⟨(R Z984 u81 81),Z5068,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨Z2677,(R (R Z7389 u75 75) u118 118),Z2677,Z2677⟩,Z3666⟩,⟨⟨(R u96 Z1244 96),Z5302,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6398,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,Z7498,Z2998,Z2998⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4389,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1450 96),Z5668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,(R Z6925 u75 75),Z2328,Z2328⟩,⟨(R Z3261 u119 119),Z7704,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z747,Z4709,Z747,Z747⟩,⟨(R u96 Z1607 96),Z5827,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),(R Z7307 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3500⟩,⟨⟨Z1024,Z5143,Z1024,Z1024⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6282 u75 75),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7412,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3758⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5362,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2131 u73 73),Z6442,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3042,Z7538,Z3042,Z3042⟩,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34192 ok34192)
