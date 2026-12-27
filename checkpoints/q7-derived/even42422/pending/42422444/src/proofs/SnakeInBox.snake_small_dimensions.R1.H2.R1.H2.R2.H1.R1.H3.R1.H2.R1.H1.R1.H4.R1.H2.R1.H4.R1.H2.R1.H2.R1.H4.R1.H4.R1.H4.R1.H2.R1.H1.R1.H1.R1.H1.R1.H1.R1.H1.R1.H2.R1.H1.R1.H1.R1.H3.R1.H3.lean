import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36367 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3162451) (lf 1125990074984284196) (lf 286731)) (node (lf 128104447385737) (lf 1135020366734786638) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504204) (lf 9298122885732774887482) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1153054011328954544) (lf 74770146295816) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96217938927759) (lf 3277179) (lf 16509747310) (lf 96217938927759)) (node (lf 32439284441139) (lf 7822131139562495524888) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443449557) (lf 1157554855733985288) (lf 16443449557) (lf 16443449557)) (node (lf 136905641238713) (lf 91268860657676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330573028833030774804) (lf 837755297094647836) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11585104751533025091634) (lf 9372080982320913285148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453652033690) (lf 137449758998548) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105473) (lf 945833994456023054) (lf 2105473) (lf 2105473))) (node (node (lf 12819095695) (lf 837765199141748782) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 7600869301964008489006) (lf 1564861) (lf 1564861)) (node (lf 197919610052648) (lf 16778215457) (lf 197919610052648) (lf 197919610052648)) (node (lf 3473695) (lf 115459056353306) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11342585993) (lf 3408225) (lf 91266847686694) (lf 11342585993)) (node (lf 130304007577741) (lf 1117012565295038554) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 9372062994310682837068) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 738665109035188232) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44533509398537) (lf 3539327) (lf 134148204118066) (lf 44533509398537)) (node (lf 1098981675520925860) (lf 6715326497336932417564) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164807) (lf 17248124940) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946297033705294348346) (lf 1062926485256241164) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10404368998033204142090) (lf 810737553727979550) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074925) (lf 7822257243650597011486) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 11006148641) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 11006148628) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 837768497676632116) (lf 319523) (lf 319523)) (node (lf 581699) (lf 8855364992568851546158) (lf 581699) (lf 581699)) (node (lf 16779149547) (lf 108859033698337) (lf 16779149547) (lf 16779149547)) (node (lf 3457321) (lf 9224263834251578359834) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42333143965709) (lf 3342697) (lf 16509747250) (lf 42333143965709)) (node (lf 61027123585039) (lf 1144052852273938467) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712335) (lf 9298239993616737894484) (lf 1712335) (lf 1712335)) (node (lf 69827109511223) (lf 108860778528776) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269907) (lf 981874338628845584) (lf 1108019656671526986) (lf 1269907)) (node (lf 16577454263) (lf 8043555121041219354652) (lf 16577454263) (lf 16577454263)) (node (lf 1777879) (lf 9529729038) (lf 1777879) (lf 1777879)) (node (lf 9372076526007534436538) (lf 738668409180684302) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8043618172539944263826) (lf 810740302842593320) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564735) (lf 9298140884738121613342) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 1157552658723962918) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244301) (lf 901140) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 963870386754863158) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077639) (lf 9371765743541136310324) (lf 15638077639) (lf 15638077639)) (node (lf 139104396091597) (lf 1157560358258262098) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424565) (lf 747687701452734500) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918820095555379338) (lf 3309941) (lf 16778215498) (lf 918820095555379338)) (node (lf 3288702993) (lf 9371729694952907980816) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 88520082333708) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050661371822262) (lf 1044909887723470856) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 12282224793) (lf 918823944382414872) (lf 12282224793) (lf 12282224793)) (node (lf 12416639129) (lf 8855274910680699322396) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 1157562552718147598) (lf 67626341195803) (lf 67626341195803)) (node (lf 2089087) (lf 134149948997646) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228684) (lf 819749701120606252) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 14094180434) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 127550731649044) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128485) (lf 927853684363739212) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 9371900852629469298742) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 1126035157578367094) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162439) (lf 945846087204618276) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 115459861659686) (lf 1335435)) (node (lf 8560081976655523119240) (lf 1080980469741125716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906480269) (lf 9298140900131284402234) (lf 15906480269) (lf 15906480269)) (node (lf 16443662547) (lf 1107960283042840584) (lf 16443662547) (lf 16443662547))) (node (node (lf 113810124955787) (lf 3391869) (lf 137455463252086) (lf 113810124955787)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 1125988426656464904) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812229816) (lf 9395847180) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139161) (lf 954852741669879836) (lf 14564139161) (lf 14564139161)) (node (lf 138001528610971) (lf 7527046288075924013086) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869853) (lf 17248239642) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 1062927584767868942) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 954858789453594670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9371756733043346669614) (lf 2105535) (lf 2105535)) (node (lf 16175145129) (lf 17247584306) (lf 16175145129) (lf 16175145129)) (node (lf 3195173) (lf 134150754304026) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 1044926380397887526) (lf 1006739467)) (node (lf 130304812884109) (lf 1117024657037197347) (lf 130304812884109) (lf 130304812884109)) (node (lf 114363102445710) (lf 8855401038958056620110) (lf 114363102445710) (lf 114363102445710)) (node (lf 134706483601589) (lf 9002749773083725561864) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 734173610343907344) (lf 108859033731142) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 7822131141761518780444) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038151) (lf 1157552656979132428) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140443) (lf 78068681179150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407194837147) (lf 918823944785068062) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9150422816960100646942) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 1157552658589745188) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 1062939679260966932) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 963869287243235380) (lf 1351717) (lf 1351717)) (node (lf 1736908) (lf 9150539919346505515054) (lf 1736908) (lf 1736908)) (node (lf 68727060930605) (lf 115459526115402) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 8560235090792355086362) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9887797112474236461066) (lf 3211631) (lf 127556637229126) (lf 9887797112474236461066)) (node (lf 855780697969049742) (lf 5829855753602429288464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 9298140915524447191126) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923153974) (lf 129751499767816) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 1134986279256350736) (lf 1126029657402884204) (lf 46731190542357)) (node (lf 3825655861) (lf 8043564128240474112028) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 78073983025166) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419804) (lf 91268994875406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 927833887449874467) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 8043564134837543878696) (lf 8523341883) (lf 8523341883)) (node (lf 778273) (lf 409633) (lf 778273) (lf 778273)) (node (lf 3375377) (lf 108856349179924) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 1116992774085738550) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637995657) (lf 8855364995867386429492) (lf 15637995657) (lf 15637995657)) (node (lf 1135039063399416012) (lf 1157559260223012968) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359035) (lf 9224119724561060380708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171471) (lf 3277175) (lf 134154512400466) (lf 1171471)) (node (lf 7583703057) (lf 9372026932528314974224) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895442) (lf 141303082745889) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2039929) (lf 639588120282644492) (lf 2039929) (lf 2039929))) (node (node (lf 14429708435) (lf 981874339165716504) (lf 14429708435) (lf 14429708435)) (node (lf 16711622837) (lf 8043699236229295472668) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 1318932) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747998) (lf 78070292037646) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882915343) (lf 927836092177694764) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 7527109346167288709164) (lf 17114325151) (lf 17114325151)) (node (lf 1712289) (lf 15570313320) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 135247849963540) (lf 3522841) (lf 3522841))) (node (node (lf 89462576903014139050622984) (lf 1080976068271767587) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99740291233317385855918146) (lf 9372026953419035902006) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13503521126143666798638) (lf 639585915219591176) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293511) (lf 891802891139465252) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 134151559610406) (lf 22541666230281)) (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 9298276008120105762874) (lf 52232104534087) (lf 52232104534087)) (node (lf 1126035163149394130) (lf 8559982879317617229832) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927828394321764490) (lf 3506557) (lf 7382581298) (lf 927828394321764490)) (node (lf 64324987412517) (lf 9371900836136794882072) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 141296639574028) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979499) (lf 9396142092) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 32437673631771) (lf 1080949679992365084) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 6862999530218191224862) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369933) (lf 1044919784603189274) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 84665750994964) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 1080959579020197934) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 9150404811357684154414) (lf 2105533) (lf 2105533)) (node (lf 7449976939) (lf 141303619682354) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 945840589646479386) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033287691) (lf 3228003) (lf 1125991174495911974) (lf 5033287691)) (node (lf 1062952877965025420) (lf 1135039055815114819) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 8855419053356566134862) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 7305658325498614562824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 810737552788455440) (lf 1107994367904038982) (lf 114908697059465)) (node (lf 65424633258023) (lf 9150296715071022415900) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1157559254048997388) (lf 1777753) (lf 1777753)) (node (lf 140204578791643) (lf 1098956382188765198) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 120407060603019) (lf 981874339568369694) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107357) (lf 8855355976573503766558) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 11140382753) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 1044926379994693652) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681179164706) (lf 1116991674574110772) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 179226167271490) (lf 8855419035764380090414) (lf 179226167271490) (lf 179226167271490)) (node (lf 13429788193594314407980) (lf 10805428298) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408175) (lf 9076843004048964386842) (lf 3408175) (lf 3408175)))) (node (node (node (lf 112709673787531) (lf 3408241) (lf 135253218738246) (lf 112709673787531)) (node (lf 855780697969049742) (lf 6862891436130552741904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 137448081276936) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039678521868309) (lf 734172511369134104) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825639465) (lf 8043591149838238384156) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 1157552657113350158) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 747675610851360782) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 981877088682983464) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 8043618178033072422952) (lf 4228243487) (lf 4228243487)) (node (lf 729121) (lf 13288128545) (lf 729121) (lf 729121)) (node (lf 3490065) (lf 108856617779220) (lf 3490065) (lf 3490065))) (node (node (lf 100067236438178) (lf 954865386523361338) (lf 100067236438178) (lf 100067236438178)) (node (lf 1777801) (lf 9372026952319524274228) (lf 1777801) (lf 1777801)) (node (lf 1135039063399170220) (lf 141303082762348) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 25840603750411) (lf 3424633) (lf 15570157672) (lf 25840603750411)) (node (lf 16174686383) (lf 6862891440528599253016) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 141296371138568) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950943288) (lf 84671790792716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117658348617874) (lf 1144003925751349272) (lf 117658348617874) (lf 117658348617874)) (node (lf 9150418326558640242840) (lf 9371873816738053865500) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003676356819) (lf 17247584276) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 891790796511559694) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10551960982613844549658) (lf 1080958479508570156) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 516129) (lf 9371864818334892130348) (lf 516129) (lf 516129)) (node (lf 1990891) (lf 901153) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 747682203894595610) (lf 3375389) (lf 3375389))) (node (node (lf 101716168335525) (lf 1144026466477916236) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233317385788735498) (lf 8855355991966666555450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 7305550239107557474312) (lf 62129722695729) (lf 62129722695729)) (node (lf 3244363) (lf 945846087204814884) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 145138219417609) (lf 3440987) (lf 91266847490086) (lf 145138219417609)) (node (lf 11068532865974057410572) (lf 1117010366271782998) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61028197556239) (lf 9298086866831360507980) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 9076491713382424199176) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 3408255) (lf 1098993765584617522) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 6198817663272125448220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577667287) (lf 1157515273583230988) (lf 16577667287) (lf 16577667287)) (node (lf 69827243630651) (lf 1062926485121548300) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 32437673615371) (lf 1144003926019784732) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 8043600158137004769310) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 1157560354500165658) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 1098962979258581012) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 1144009971319816227) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 9297996778346138517550) (lf 1450145) (lf 1450145)) (node (lf 7449960523) (lf 141300532330566) (lf 7449960523) (lf 7449960523)) (node (lf 3260711) (lf 1125984577425653786) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10403045515) (lf 3178857) (lf 15570108466) (lf 10403045515)) (node (lf 26941189316623) (lf 1135043456478969976) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 9298239990318203011150) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513849524) (lf 9002758780282980319240) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674566190327676371080) (lf 927820693310300176) (lf 129749754937418) (lf 7674566190327676371080)) (node (lf 11437512784544570728486) (lf 8043537106642709839900) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901717) (lf 141296773791758) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 693632415322816526) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 120409073901723) (lf 1134996726899245086) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 8043735266125826129950) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 141298384650278) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 606228) (lf 3227913) (lf 3227913))) (node (node (lf 94569275629730) (lf 837769597188259894) (lf 94569275629730) (lf 94569275629730)) (node (lf 1712327) (lf 9372026949020989390894) (lf 1712327) (lf 1712327)) (node (lf 132507057873069) (lf 141304022384714) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277107) (lf 1125984577426145306) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3506545) (lf 15838576714) (lf 112710479126669)) (node (lf 3288719401) (lf 7895918111459421437968) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157712302146) (lf 9372081016405773746266) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775308983) (lf 891787500392595464) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182981059645553180693) (lf 783715955561054232) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8120639529) (lf 9371765730346996776988) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 1098966829294845966) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060609606975724) (lf 115458251046926) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736230924) (lf 1144006672784883747) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 8855364989270316662824) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1318986) (lf 1827033) (lf 1827033)) (node (lf 3227925) (lf 134148203823124) (lf 3227925) (lf 3227925))) (node (node (lf 22542605918217) (lf 1080966176089964602) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766020744) (lf 9371864823832450269238) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826572574799) (lf 141303619682414) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473729) (lf 134151425392676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9961593105863934074890) (lf 3539321) (lf 134156257230956) (lf 9961593105863934074890)) (node (lf 11879653521) (lf 6198817661073102192664) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 1157516372826439688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 90169349013516) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 774708756574732316) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 9298140883638609985564) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453853434066) (lf 141303082745876) (lf 137453853434066) (lf 137453853434066)) (node (lf 1153061709118619870) (lf 9076689875064563744782) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12819095707) (lf 1144008874291871788) (lf 12819095707) (lf 12819095707)) (node (lf 466993) (lf 9371927868729675431980) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 16375881844) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 9224119719063502241818) (lf 3490077) (lf 3490077))) (node (node (lf 97318121808009) (lf 1080977167783411747) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 9298086856935755857978) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057856689) (lf 693629111150739464) (lf 132507057856689) (lf 132507057856689)) (node (lf 3391821) (lf 9003056033251550101540) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548875) (lf 3195219) (lf 11140481062) (lf 548875)) (node (lf 128105521160329) (lf 1144027563506122787) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513101) (lf 9371909862027747311674) (lf 15906513101) (lf 15906513101)) (node (lf 9445818463007429755056) (lf 891787497707831304) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 113810124972175) (lf 3309947) (lf 16778215534) (lf 113810124972175)) (node (lf 1378131176279400482) (lf 8043492068447412797464) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 134154915848402) (lf 1098966828892192776) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905641107641) (lf 8707610877302113878028) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028833030774792) (lf 918823944650850332) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 94905178124558541550665754) (lf 6862945487022662680606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 141304022384660) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 8707908115977032499214) (lf 1056895) (lf 1056895))) (node (node (lf 14966579343) (lf 918829992434565166) (lf 14966579343) (lf 14966579343)) (node (lf 1564857) (lf 7822230230848925761582) (lf 1564857) (lf 1564857)) (node (lf 197920146923560) (lf 16778535034) (lf 197920146923560) (lf 197920146923560)) (node (lf 3490079) (lf 127553684439066) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342651529) (lf 3440993) (lf 1125991174495617062) (lf 11342651529)) (node (lf 103915460010125) (lf 1135026961187029027) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 9372081008709192351820) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028083) (lf 7305649318299359805448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 102265520676922) (lf 137447141654578) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 6862900449926877265948) (lf 134153036562613) (lf 134153036562613)) (node (lf 14430134471) (lf 141296639819788) (lf 14430134471) (lf 14430134471)) (node (lf 13946306040904549089338) (lf 9076861010750892507148) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10404369013426501156891) (lf 819744752982736926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094074909) (lf 7896044219945569435678) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 11007172644) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 891802890870751252) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 918833290969448500) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9150512897748741242926) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 108862456578118) (lf 1941613) (lf 1941613)) (node (lf 3506473) (lf 1062934181703139354) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42334217707533) (lf 3457387) (lf 16778215474) (lf 42334217707533)) (node (lf 11142328850567662002190) (lf 1144052854756982908) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 9372026969911710318676) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 9127411720) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1728659) (lf 1080943082922598416) (lf 1062977062791118952) (lf 1728659)) (node (lf 16577388711) (lf 9297933718055750565916) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 10805690382) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7748371179367729233934) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 819747502097350696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1157554857747251238) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 16375513108) (lf 3162383) (lf 3162383))) (node (node (lf 1324083581899038754) (lf 981884785264377910) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027382921) (lf 7822257255745224917044) (lf 14027382921) (lf 14027382921)) (node (lf 139104396091565) (lf 1126015366369067090) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 8707610890496253411364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828891648401546) (lf 3342709) (lf 127557442535506) (lf 918828891648401546)) (node (lf 7583703085) (lf 9371765723749927010320) (lf 7583703085) (lf 7583703085)) (node (lf 133605361377491) (lf 10805583892) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117028513516011702) (lf 9076842994153359736840) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14429708441) (lf 927831143637172248) (lf 14429708441) (lf 14429708441)) (node (lf 16711622839) (lf 9150422815860589019164) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 88521021014036) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 135249460641806) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103364831715468) (lf 837764099630121004) (lf 103364831715468) (lf 103364831715468)) (node (lf 17114325175) (lf 9372062974519473537064) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 17248698450) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 1099005860212703252) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999397) (lf 954875282128011340) (lf 57728185999397) (lf 57728185999397)) (node (lf 50032947060747) (lf 9371909859828724056118) (lf 50032947060747) (lf 50032947060747)) (node (lf 61030076637231) (lf 1157562559697469558) (lf 61030076637231) (lf 61030076637231)) (node (lf 3211591) (lf 1044925280483164196) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 127554489745446) (lf 1335443)) (node (lf 8560118005452542083208) (lf 1117009266760155220) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129756332400780) (lf 9371927876426256826426) (lf 129756332400780) (lf 129756332400780)) (node (lf 16846348531) (lf 84671522357256) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198697611) (lf 3416479) (lf 108856617779250) (lf 113811198697611)) (node (lf 31339638579237) (lf 7822257240352062128152) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 1157562552315494408) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 115458116829196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878685320454280) (lf 963859940924637212) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 104466222637210) (lf 8043555122140730982430) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820749) (lf 141297579540506) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 1098956382189502478) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 963865988708352046) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 7600878309163263246382) (lf 1548473) (lf 1548473)) (node (lf 16712016041) (lf 127550328553505) (lf 16712016041) (lf 16712016041)) (node (lf 3227941) (lf 135250265948186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1812045835) (lf 3539297) (lf 9003056034351061729318) (lf 1812045835)) (node (lf 846773498580074636) (lf 1117024659922944112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122059751022734) (lf 9150548944137946316878) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104933028053) (lf 9076536749378697986056) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 756694357259911184) (lf 1098987168514785350) (lf 97316511015053)) (node (lf 1499191) (lf 7895918118056491204636) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1157554856002420748) (lf 16577716439) (lf 16577716439)) (node (lf 140204713140411) (lf 891790796242714638) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102814874558611) (lf 927831144039825438) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107741) (lf 9297996769550045495326) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1157554857613033508) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 90167335747604) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 141301337702474) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457325) (lf 9002956948562189631514) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9887797121270329483274) (lf 3244399) (lf 129755660517446) (lf 9887797121270329483274)) (node (lf 104465417232550) (lf 6715299469142098378768) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432081) (lf 9371927891819419615318) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 9127706632) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 1134996725959720976) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 9371729701549977747484) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 891801246435426318) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419772) (lf 7305658328797149446158) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 927833893154439208) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 9297942731852075089960) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 1318962) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 115454224252948) (lf 3408145) (lf 3408145))) (node (node (lf 819750800968704162) (lf 1144014371850010678) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1908945) (lf 9150566944242804670516) (lf 1908945) (lf 1908945)) (node (lf 1135039063399415980) (lf 1157560359734657128) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391803) (lf 11006263332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 135254024044626) (lf 25840603766799)) (node (lf 11879702701) (lf 9372062961325334003728) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113170) (lf 134151224172660) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440393833) (lf 738667307118788620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905043) (lf 1080953530968047640) (lf 14429905043) (lf 14429905043)) (node (lf 12416524441) (lf 8855355975473992138780) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961290) (lf 17247387668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186634747966) (lf 1044913185855258638) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52231030431771) (lf 954857689941966892) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 8043618180232095678508) (lf 516157) (lf 516157)) (node (lf 1153043564894748832) (lf 17248878696) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3244315) (lf 90170288537626) (lf 3244315) (lf 3244315))) (node (node (lf 89464347826477860678582280) (lf 1080976071694614604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99739700883462732043010058) (lf 9372062982216054931510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538449985582) (lf 6124958618387998687240) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342663) (lf 7748524313849688014884) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1188972293469110281) (lf 3424599) (lf 135251071254566) (lf 1188972293469110281)) (node (lf 33538124849165) (lf 981902377450422358) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197556295) (lf 9372062984415078187066) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 8707556831907562078216) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786698) (lf 3539325) (lf 135247849668658) (lf 927837190414786698)) (node (lf 64324987412501) (lf 9372026936926361485336) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 725164211797442572) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 134149814779916) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859676187) (lf 1116982328255512604) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451571470490) (lf 7822230222052832739358) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241755165) (lf 1157552657918656538) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 891797393312530452) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 1116988376039227438) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 7600896323561772761134) (lf 1515697) (lf 1515697)) (node (lf 8255283307) (lf 141303753916466) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 1044919782925025306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033385995) (lf 3260771) (lf 13288128562) (lf 5033385995)) (node (lf 1062952877763625100) (lf 1144046255204073507) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 9298140911126400680014) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863572) (lf 7748380183268449107976) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 97316510998665) (lf 819744752043212816) (lf 9076897071433748742214) (lf 97316510998665)) (node (lf 11437260579666835947558) (lf 9297870667660967264284) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5973401685) (lf 1157560353560641548) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 84671925010446) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 1080950779503992862) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091067) (lf 9298077834343338311710) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 11141390374) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 1125991174495322132) (lf 3383707) (lf 3383707))) (node (node (lf 1315079681447600162) (lf 1135006073083625524) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1468220762757849154) (lf 9298140893534214635566) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13429734148749316948012) (lf 8657944650) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457327) (lf 9224416956638909235226) (lf 3457327) (lf 3457327)))) (node (node (node (lf 95118293049483) (lf 3441009) (lf 137452242026566) (lf 95118293049483)) (node (lf 104465350049934) (lf 8043483056850111528976) (lf 104465350049934) (lf 104465350049934)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 1044909887320375304) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10182981059645553180693) (lf 734173610880778264) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 78072707817486) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 9529868302) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069837) (lf 1080956280485314600) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 9297996775047603634216) (lf 8523341871) (lf 8523341871)) (node (lf 1056849) (lf 13288874054) (lf 1056849) (lf 1056849)) (node (lf 3522833) (lf 108859033698324) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 963872585778118714) (lf 1384489) (lf 1384489)) (node (lf 1908873) (lf 9372080995515052818484) (lf 1908873) (lf 1908873)) (node (lf 69826572574827) (lf 1157559260491448428) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375425) (lf 127554355527716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863667727) (lf 3449251) (lf 135255500439656) (lf 43433863667727)) (node (lf 11879686313) (lf 7895909108658213191704) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045651) (lf 738665108095639560) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950812216) (lf 693631315811188748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117659959230610) (lf 734173611149213724) (lf 117659959230610) (lf 117659959230610)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 141301337702420) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889951) (lf 7748524301755060109326) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 86441664369572614550798350) (lf 1116987276527599660) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 8855364991469339918380) (lf 499769) (lf 499769)) (node (lf 1925283) (lf 1319022) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 747682205505208346) (lf 3391773) (lf 3391773))) (node (node (lf 92919941079177) (lf 954876381639639118) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991998988336) (lf 8559928836122088685576) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293515) (lf 9002956954059747770404) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1188972293469110281) (lf 3490139) (lf 891803990651093030) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 1135024764781297750) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197523471) (lf 8855419052257054507084) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 9224065665972369047560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854093) (lf 3441023) (lf 127550731649074) (lf 26939175854093)) (node (lf 134702591025317) (lf 6346391615862070296604) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 1157516373094875148) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 1098955282677383180) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859659787) (lf 756694358199435294) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 9371765731446508404766) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1157562553523453978) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 1107970178647539732) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 1144009973803499566) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 9371783754641110941742) (lf 2105521) (lf 2105521)) (node (lf 8255266891) (lf 1157552660871446598) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 8560181047596826542106) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84671925944459) (lf 3211625) (lf 15838576690) (lf 84671925944459)) (node (lf 61026184060943) (lf 1144050653250650147) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448785) (lf 9372026966613175435342) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 9076545756577952743432) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252850316) (lf 927831143100301328) (lf 1126029657402867786) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 9371702679952213475356) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 725164211931660302) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 6125057700878335901710) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 120409073868939) (lf 1144003926154002462) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992669) (lf 8043744273325080887326) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 141298384846886) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 14093533204) (lf 3260681) (lf 3260681))) (node (node (lf 98967322140834) (lf 918834390481076278) (lf 98967322140834) (lf 98967322140834)) (node (lf 1777863) (lf 9298276001523035996206) (lf 1777863) (lf 1777863)) (node (lf 139104127639757) (lf 1157552661676752978) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309875) (lf 9224470999834437779482) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3539313) (lf 901194) (lf 112711552868493)) (node (lf 3288719377) (lf 8043492064049366286352) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 9372063014101892137072) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 135805995245751) (lf 9002902895471056437256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671562899) (lf 810737553325326360) (lf 10671562899) (lf 10671562899)) (node (lf 8120639513) (lf 7527109337371195686940) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 1098956383061966862) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975676) (lf 127552879132686) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 1144006675268616232) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 9371900844932887904296) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 1056842) (lf 1827025) (lf 1827025)) (node (lf 3277077) (lf 135247849668628) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241189) (lf 1116994973108994106) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 7896134305132256542774) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 137449758998638) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506497) (lf 135250937036836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9961593105864873598986) (lf 3187075) (lf 135255768875116) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 6346391613663047041048) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230484) (lf 9127075848) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775554777) (lf 8560027917512914272268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31337759285257) (lf 783715955829489692) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624193450035) (lf 9371927859933582409756) (lf 67624193450035) (lf 67624193450035)) (node (lf 122060489244826) (lf 17247879188) (lf 122060489244826) (lf 122060489244826)) (node (lf 9445881521099733975230) (lf 945833992576909326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579355) (lf 810743601377476654) (lf 14966579355) (lf 14966579355)) (node (lf 1056825) (lf 9372026947921477763116) (lf 1056825) (lf 1056825)) (node (lf 66528037642281) (lf 17248977012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 10335174682) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289445) (lf 1080977171206242382) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285802504266) (lf 9371873833230728282170) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057660081) (lf 738665108095533064) (lf 132507057660081) (lf 132507057660081)) (node (lf 3457357) (lf 9076843009546522525732) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 141841429446666) (lf 3227987) (lf 108862791794726) (lf 141841429446666)) (node (lf 6789194545579406164104) (lf 1144027565989544014) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 8855419042361449857082) (lf 14027432077) (lf 14027432077)) (node (lf 16577896691) (lf 1044909887320129544) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198713999) (lf 3342715) (lf 135256305746036) (lf 113811198713999)) (node (lf 1378133375302656034) (lf 9371702677753190219800) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1761367) (lf 1157559253780561928) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 9395650572) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107194376) (lf 927827290380066844) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 8043537107742221467678) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869901) (lf 10335035418) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 1044913186258354190) (lf 1056893) (lf 1056893))) (node (node (lf 14966841503) (lf 927837185984806947) (lf 14966841503) (lf 14966841503)) (node (lf 1564849) (lf 9150395804158429397038) (lf 1564849) (lf 1564849)) (node (lf 16712081641) (lf 16778272890) (lf 16712081641) (lf 16712081641)) (node (lf 3522847) (lf 129752707727386) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92369178460297) (lf 3473761) (lf 945847188595556390) (lf 92369178460297)) (node (lf 130304812884133) (lf 1135026963804553306) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059751022790) (lf 8855392031758801862734) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104664576213) (lf 7748371176069194350600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 734170311808974864) (lf 1044943972181033030) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 7526983236581629083676) (lf 134152768102564) (lf 134152768102564)) (node (lf 16577650899) (lf 945844441829752844) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140467) (lf 1107962482066833420) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10404369013426366930954) (lf 837759151492251678) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 8043618172535514284062) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 17248321572) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 945846087204503572) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 927840490224205876) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 9298086850338686091310) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 141300532625478) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522857) (lf 84669777920026) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217805837) (lf 3178861) (lf 13288161350) (lf 42334217805837)) (node (lf 97318524477583) (lf 1144052852273938499) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 9372062998708729348180) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 115457848393736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161240211) (lf 1080953530431176720) (lf 1099005860212752488) (lf 14161240211)) (node (lf 1107989974287311014) (lf 9371720694350722990108) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384921) (lf 9530515470) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 8560027918612425900046) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 837761900606865448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 9372026940224896368670) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 1157560355305472038) (lf 778329) (lf 778329)) (node (lf 3211535) (lf 16509747220) (lf 3211535) (lf 3211535))) (node (node (lf 1324087979945549858) (lf 1080963973643681827) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15638143175) (lf 8043618184630142189620) (lf 15638143175) (lf 15638143175)) (node (lf 132507057627309) (lf 1157562557281550418) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506487) (lf 747687705479266340) (lf 3506487) (lf 3506487)))) (node (node (node (lf 918828892453707914) (lf 3211639) (lf 129756465823826) (lf 918828892453707914)) (node (lf 3288670225) (lf 8043618164838932889616) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 2105377) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144050661371592886) (lf 78074720927756) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14429905049) (lf 954852741401444376) (lf 14429905049) (lf 14429905049)) (node (lf 12416622761) (lf 9297996768450533867548) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 141298250317844) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243663423) (lf 137448483930126) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1302559) (lf 918828892922937388) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 15570108449) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 1099008059235991572) (lf 3473689) (lf 3473689))) (node (node (lf 57727112224777) (lf 963882481382768716) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 9298140897932261146678) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438094895) (lf 76974940848136) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227975) (lf 1062939679261081636) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 10872832138) (lf 3391829) (lf 129753513033766) (lf 10872832138)) (node (lf 8560118009301034123400) (lf 1135023665269669972) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 693629112761401352) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198828687) (lf 3441021) (lf 108859033698354) (lf 113811198828687)) (node (lf 33538661834789) (lf 8043618169236979400728) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856315822162) (lf 725157614727577612) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854496202495295672) (lf 127552744914956) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 981874339434151964) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 6862972508620426952734) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 1157540563290570778) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 1107963581578461198) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 981880387217866798) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 7896026214343152943150) (lf 1548465) (lf 1548465)) (node (lf 136355549880488) (lf 141302814277682) (lf 136355549880488) (lf 136355549880488)) (node (lf 3260709) (lf 137449289236506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 9224416963235979001894) (lf 5033271307)) (node (lf 1062952877965025444) (lf 1117024657037197379) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378695822) (lf 9298122896727891165262) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 91268592222216) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 774708755769425936) (lf 1107994367903744070) (lf 114908697059469)) (node (lf 31339772796967) (lf 8043492070646436053020) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 141296640311308) (lf 16577650887) (lf 16577650887)) (node (lf 139105067163867) (lf 78070291791886) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407060603027) (lf 954852741804097566) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 9371783745845017919518) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 1098968479837356068) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 1098968476816801812) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418941878306) (lf 1080962877555081268) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1468220762757849154) (lf 9150548926545760272430) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68726792233005) (lf 141302814277706) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506477) (lf 9224317877447106904090) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9887797121271134789642) (lf 3285391) (lf 13288456262) (lf 9887797121271134789642)) (node (lf 96768768655502) (lf 8043465042451602014224) (lf 96768768655502) (lf 96768768655502)) (node (lf 1974481) (lf 9372026971011221946454) (lf 1974481) (lf 1974481)) (node (lf 1684415537855774774) (lf 134149546344456) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 1143993478645309456) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 6862999529118679597084) (lf 3825655833) (lf 3825655833)) (node (lf 2040025) (lf 141296774234126) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672658288700) (lf 747675608435441678) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 954855490918711336) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309023) (lf 9371729708147047514152) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 1056818) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 127550328553492) (lf 3440913) (lf 3440913))) (node (node (lf 95668787273890) (lf 918836589504331834) (lf 95668787273890) (lf 95668787273890)) (node (lf 1712265) (lf 9298140896832749518900) (lf 1712265) (lf 1712265)) (node (lf 1080994218401956012) (lf 1126027460996972648) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3506491) (lf 108862657576996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 43432789811215) (lf 3375481) (lf 137453047332946) (lf 43432789811215)) (node (lf 11879702697) (lf 9372080975723843518480) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 137449759055994) (lf 1744981) (lf 1744981)) (node (lf 66528306077785) (lf 9395404812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905055) (lf 1116982327987077144) (lf 14429905055) (lf 14429905055)) (node (lf 16711622825) (lf 9298077833243826683932) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 141300532297748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 78072707956750) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10551816850933027127310) (lf 963864889196724268) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 516153) (lf 7600977387255553949740) (lf 516153) (lf 516153)) (node (lf 876579) (lf 15839010924) (lf 876579) (lf 876579)) (node (lf 3277083) (lf 9076536759274302636058) (lf 3277083) (lf 3277083))) (node (node (lf 89464347826477860678565896) (lf 1117004868713644108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99740291179273090748661770) (lf 9372080996614564446262) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 78074452492296) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 891802893555384356) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 145137145610249) (lf 3359067) (lf 137450094542886) (lf 145137145610249)) (node (lf 59926403915789) (lf 1080981565829988387) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 693629116787933192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354310794) (lf 3359103) (lf 137447141359666) (lf 927837191354310794)) (node (lf 33538661720085) (lf 9372062965723380514840) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384979) (lf 1157509776025010188) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979451) (lf 135249326424076) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029725442059) (lf 1134992876326117404) (lf 50029725442059) (lf 50029725442059)) (node (lf 137451705688218) (lf 8043591150937750011934) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369885) (lf 1157554856941944858) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 945840589646282772) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 1116988373153112110) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 8043618181331607306286) (lf 1515681) (lf 1515681)) (node (lf 7315742795) (lf 141304022384690) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 1098962979258777626) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 606258) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1144046257687216240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 9371927887421373104206) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 8560036922513145774088) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 114910844559501) (lf 837759150552727568) (lf 115456103563338) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 9371657643955939688476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 1125988426924900364) (lf 8120901719) (lf 8120901719)) (node (lf 138004481663163) (lf 7305604285601620901902) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102815008776331) (lf 1080953531370700830) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058221) (lf 9371864810638310735902) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 11141128230) (lf 14967038159) (lf 14967038159)) (node (lf 3178761) (lf 409620) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 1144013272338382900) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 9371927869829187059758) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091627) (lf 17247879242) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 1062934181837635610) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112710479093899) (lf 3457393) (lf 14093533258) (lf 112710479093899)) (node (lf 1450033) (lf 9371648630159615164432) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 9298276025712291807322) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672215) (lf 1098953083654127624) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039680132481045) (lf 756694357796782104) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639541) (lf 6863008536317934354460) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278171) (lf 78073983516686) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 108861181181966) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 9371783751342576058408) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 17248600134) (lf 663585) (lf 663585)) (node (lf 3178773) (lf 1098987168514752532) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663461) (lf 981886984287633466) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638077577) (lf 8043618185729653817398) (lf 15638077577) (lf 15638077577)) (node (lf 62129856929871) (lf 1157560360003092588) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408193) (lf 129753378816036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9961448981879765196810) (lf 3473785) (lf 137454523727976) (lf 9961448981879765196810)) (node (lf 11879686289) (lf 8043483061248158040088) (lf 11879686289) (lf 11879686289)) (node (lf 51132995624981) (lf 1157515273314795528) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445145505848) (lf 9002704739286475030540) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117659959279768) (lf 711654507528044572) (lf 117659959279768) (lf 117659959279768)) (node (lf 33539064487963) (lf 8855419025868775440412) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356763) (lf 127550328414228) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578889919) (lf 8560181040999756775438) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613844549646) (lf 1135001672419213347) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499761) (lf 8855419034664868462636) (lf 499761) (lf 499761)) (node (lf 1990819) (lf 2105454) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7748380193164053757978) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402149) (lf 963883580894396494) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 8043708259921224646714) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991730552880) (lf 639585921259388936) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342667) (lf 8707908128071660404772) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 92919001391241) (lf 3318163) (lf 891803993067012134) (lf 92919001391241)) (node (lf 97318390243469) (lf 1144031964036055126) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271330831) (lf 9298140910026889052236) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675407239156768820) (lf 6125057697579801018376) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 44531361898509) (lf 3473791) (lf 1099005860212703282) (lf 44531361898509)) (node (lf 134702859460773) (lf 6420178592157042720796) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068499) (lf 9395511308) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306041455445885018) (lf 1044912086746726412) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 50031738740763) (lf 774708756708950046) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 7527109338470707314718) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 747687700647411745) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 1125984577425457172) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 1144009971319988270) (lf 1335331) (lf 1335331)) (node (lf 2105505) (lf 7896134300734210031662) (lf 2105505) (lf 2105505)) (node (lf 13355992209000642732106) (lf 1062958374515998790) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3326247) (lf 9002902905366661087258) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155085) (lf 3228009) (lf 901170) (lf 1155085)) (node (lf 34637770711055) (lf 1144050655733727352) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965201) (lf 9372062995410194464846) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 9224119709167897591816) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 954852740864573456) (lf 134148204118090) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 6862963500321660567580) (lf 16577405111) (lf 16577405111)) (node (lf 8120901657) (lf 738668412871671822) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034554964132026) (lf 90169483231246) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 774711505823563816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091053) (lf 8855419026968287068190) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 945847192018108454) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 15570108436) (lf 3293449) (lf 3293449))) (node (node (lf 98967590576290) (lf 927841589735833654) (lf 98967590576290) (lf 98967590576290)) (node (lf 1908935) (lf 9372062977818008420398) (lf 1908935) (lf 1908935)) (node (lf 139104127639725) (lf 1157554860700041298) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326259) (lf 9224480007033692536858) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552966797) (lf 3178869) (lf 16375513162) (lf 112711552966797)) (node (lf 7583703087) (lf 9371702673355143708688) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 9372081028500401651824) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 1044909887320571912) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282175635) (lf 819744752580083736) (lf 12282175635) (lf 12282175635)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 1157559254183215118) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606910140) (lf 129751902421006) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87971467575436) (lf 783720904101576748) (lf 87971467575436) (lf 87971467575436)) (node (lf 17114325179) (lf 9298140890235679752232) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 2105418) (lf 2105567) (lf 2105567)) (node (lf 3293461) (lf 137447141359636) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241161) (lf 1135009371618508858) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829174317131) (lf 9150512902146787754038) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856700463) (lf 141304022384750) (lf 62129856700463) (lf 62129856700463)) (node (lf 3522881) (lf 137449960325156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 96216999387275) (lf 3219847) (lf 137454792163436) (lf 96216999387275)) (node (lf 16174686353) (lf 6641539518842936737816) (lf 16174686353) (lf 16174686353)) (node (lf 14564368595) (lf 1044909887320236040) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554745) (lf 8707601870102859120652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48929945329673) (lf 810737553593761820) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624193450011) (lf 9372026939125384740892) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967331868826) (lf 141303619682324) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153061709118423230) (lf 1044913185855455246) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606218076303) (lf 819750800632234030) (lf 122606218076303) (lf 122606218076303)) (node (lf 401441) (lf 9298276000423524368428) (lf 401441) (lf 401441)) (node (lf 197920146980969) (lf 16509747233) (lf 197920146980969) (lf 197920146980969)) (node (lf 3408159) (lf 108861986488346) (lf 3408159) (lf 3408159))) (node (node (lf 101716168319113) (lf 1117005965339246627) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458444) (lf 8043735281518988918842) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1153054011597586640) (lf 747672307484491784) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3490125) (lf 9003074047650059616292) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1204363) (lf 3277139) (lf 11140677670) (lf 1204363)) (node (lf 8560118009301034123428) (lf 981901277938794580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 9150566947541339553850) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846332147) (lf 1098953083653881864) (lf 16846332147) (lf 16846332147))) (node (node (lf 96217938911371) (lf 3375485) (lf 137455329034356) (lf 96217938911371)) (node (lf 1378133375436873762) (lf 8043591147639215128600) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232641470535) (lf 1157560353292206088) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360888) (lf 108861046964236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563877001) (lf 927831143905607708) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393243) (lf 6862963501421172195358) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369947) (lf 10805788698) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 9003056021156922195982) (lf 1056889) (lf 1056889))) (node (node (lf 122608365592719) (lf 927837191689322542) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564833) (lf 9297969756748374245422) (lf 1564833) (lf 1564833)) (node (lf 136905372803241) (lf 17249026170) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 10335666202) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3490145) (lf 9224317884044176670758) (lf 1138699)) (node (lf 130303739076749) (lf 1144034163059310682) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378695822) (lf 8043744299713359953998) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664576181) (lf 738665113061720072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 734172510832263184) (lf 1062958370958950470) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 7600770212876601507868) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804653068487) (lf 1157540562351046668) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140459) (lf 9529622542) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 102815008792731) (lf 837756396606275614) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 8855274911780210950174) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1044925280483049505) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 1044925280483049492) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1368227) (lf 1368227)) (node (lf 1745101) (lf 9371873826633658515502) (lf 1745101) (lf 1745101)) (node (lf 68727060930637) (lf 1098987171535028294) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375405) (lf 1125984577425850394) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9887652997286160605194) (lf 3244397) (lf 115462009143366) (lf 9887652997286160605194)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712333) (lf 9372081013107238862932) (lf 1712333) (lf 1712333)) (node (lf 1684415537923154006) (lf 127552476479496) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 1116982327450206224) (lf 1108013059601711208) (lf 29139004497941)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 17248141326) (lf 1777877) (lf 1777877)) (node (lf 68727329366077) (lf 738668411596603406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618172539877081226) (lf 918826693899681832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 7600842277067709333544) (lf 4228341791) (lf 4228341791)) (node (lf 1056863) (lf 1157562554328760358) (lf 1056863) (lf 1056863)) (node (lf 3244303) (lf 16778215444) (lf 3244303) (lf 3244303))) (node (node (lf 1324087980348203042) (lf 1080963977066709046) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14564253833) (lf 9371864822732938641460) (lf 14564253833) (lf 14564253833)) (node (lf 139104127393965) (lf 1157554862176436328) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522871) (lf 9002758795676143108132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453732493) (lf 3252619) (lf 14093762642) (lf 918828892453732493)) (node (lf 7583703081) (lf 9371864802941729341456) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639890) (lf 141302814277665) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144050111280234678) (lf 8707502790911056789516) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12282224787) (lf 963859940656201752) (lf 12282224787) (lf 12282224787)) (node (lf 12416622745) (lf 9371783744745506291740) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 270356) (lf 67626072694811) (lf 67626072694811)) (node (lf 69826975227999) (lf 891790796242960398) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696870927) (lf 927836086473162787) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 15570575464) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 134148204118036) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128457) (lf 981896879892283468) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081278475) (lf 9150666024534118629430) (lf 50033081278475) (lf 50033081278475)) (node (lf 13503584177088541573166) (lf 8707493781512778776584) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3260743) (lf 1125990074983792676) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1122313) (lf 3424597) (lf 11140972582) (lf 1122313)) (node (lf 8560118009301034107016) (lf 1144030862041055267) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523139655) (lf 9372026955618059157562) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 7305604282303086018568) (lf 16846315731) (lf 16846315731))) (node (node (lf 783713206245908618) (lf 3473789) (lf 1098987168514752562) (lf 783713206245908618)) (node (lf 29140480991253) (lf 9371864807339775852568) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822150) (lf 76974471151628) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2056315) (lf 129751768203276) (lf 2056315) (lf 2056315))) (node (node (lf 17044376608779) (lf 981870486714081308) (lf 17044376608779) (lf 17044376608779)) (node (lf 1126004373065261210) (lf 8043564129339985739806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820701) (lf 1044919782924886042) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 10334978068) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 1080959575597105187) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 8855256906177794457646) (lf 1548449) (lf 1548449)) (node (lf 1925227) (lf 141303082745906) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 891797393312727066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812062219) (lf 3195235) (lf 1098969576329035814) (lf 1812062219)) (node (lf 1062946280693858444) (lf 1135039058432458864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122059683840142) (lf 9371909873022863589454) (lf 122059683840142) (lf 122059683840142)) (node (lf 136905641074869) (lf 747672308289945608) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015049) (lf 783715955024183312) (lf 1062958371093446726) (lf 97316511015049)) (node (lf 34638307680295) (lf 8855148809891132719132) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 1098966829160628236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 78072707710990) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 102814874558603) (lf 963859941058854942) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 8043699237328807100446) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1157559255659610148) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 11140382740) (lf 3514795) (lf 3514795))) (node (node (lf 1315075283132653602) (lf 1080962874132160564) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 179225630400578) (lf 9371909855430677545006) (lf 179225630400578) (lf 179225630400578)) (node (lf 13429788193594314408012) (lf 7382581281) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 9003056027753991962650) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95117487743115) (lf 3375473) (lf 134153707094086) (lf 95117487743115)) (node (lf 104465417232526) (lf 5829873768000938803216) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712273) (lf 9372081014206750490710) (lf 1712273) (lf 1712273)) (node (lf 140204444672243) (lf 135249057988616) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243022086335823893) (lf 1144003925214478352) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8120639543) (lf 7822230220953321111580) (lf 8120639543) (lf 8120639543)) (node (lf 1777817) (lf 945844441963970574) (lf 1777817) (lf 1777817)) (node (lf 114852675792889672121417788) (lf 8560036925811680657422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 963862690173468712) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 9371765736944066543656) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 2105394) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 129749620244500) (lf 3457297) (lf 3457297))) (node (node (lf 100066833784994) (lf 927843788759089210) (lf 100066833784994) (lf 100066833784994)) (node (lf 1908953) (lf 9371927873127721943092) (lf 1908953) (lf 1908953)) (node (lf 1135037413930401964) (lf 1157562558757945448) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3522875) (lf 11006459940) (lf 3522875) (lf 3522875)))) (node (node (node (lf 43433863553039) (lf 3408249) (lf 129757942218856) (lf 43433863553039)) (node (lf 11879702673) (lf 5829873772398985314328) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610195) (lf 1157502079175065608) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 1098955282677137420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100066162573458) (lf 1134996726496591896) (lf 100066162573458) (lf 100066162573458)) (node (lf 16711622809) (lf 9371864809538799108124) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 10805133332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186097745982) (lf 1098956382189010958) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10551960966121102983182) (lf 981879287706239020) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 516145) (lf 8043699245025388494892) (lf 516145) (lf 516145)) (node (lf 194620672196642) (lf 17248911468) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293467) (lf 91269800181786) (lf 3293467) (lf 3293467))) (node (node (lf 97318121824421) (lf 1135019267223158860) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233316286277107722) (lf 8043699252721969889338) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 639585917232857096) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 9002902910864219226148) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 145138219352073) (lf 3391835) (lf 1044926379994791974) (lf 145138219352073)) (node (lf 11068316686594672459788) (lf 1080981569252753494) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534031) (lf 8855365009061525962828) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867061) (lf 9002704737087451774984) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 3383707) (lf 1044950569250865202) (lf 1187857)) (node (lf 64324987297813) (lf 9372080980121890029592) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384967) (lf 738678858970333196) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 137448349712396) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 1134996726765027356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 6863008537417445982238) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 141297579835418) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1044919782924828692) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 1135002774548742190) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 8855274920576303972398) (lf 2105529) (lf 2105529)) (node (lf 8255299691) (lf 108862456283206) (lf 8255299691) (lf 8255299691)) (node (lf 3227943) (lf 1107970178647736346) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 14093533234) (lf 10403029131)) (node (lf 1433647) (lf 1135043453861691427) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9150666037728258162766) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 747672312316477448) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6493974569610265067656) (lf 918823943845543952) (lf 127550731649098) (lf 6493974569610265067656)) (node (lf 11437512784544570728498) (lf 6862945485923151052828) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5973401625) (lf 88520215658510) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134042) (lf 693632412906897422) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 120407194820747) (lf 1116982328389730334) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 17248337958) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 13288128532) (lf 3211529) (lf 3211529))) (node (node (lf 810742502202319010) (lf 1144013269854871604) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14362984647) (lf 9150666020136072118318) (lf 14362984647) (lf 14362984647)) (node (lf 132507057873101) (lf 141303753916490) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195187) (lf 9003074042152501477402) (lf 3195187) (lf 3195187)))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 15570108490) (lf 95118293082253)) (node (lf 3288719405) (lf 6862900443329807499280) (lf 3288719405) (lf 3288719405)) (node (lf 1522263958689046594) (lf 9372063002007264231514) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204444672183) (lf 891787497976676360) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132513813) (lf 774708756306296856) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825541145) (lf 8043600157037493141532) (lf 3825541145) (lf 3825541145)) (node (lf 51133398212635) (lf 141296774529038) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 9530064910) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280076) (lf 1134999476013858856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9371864816135868874792) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 606241) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195157) (lf 7382581268) (lf 3195157) (lf 3195157))) (node (node (lf 31338833174565) (lf 981886979388497978) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143113) (lf 9297996782744185028662) (lf 15638143113) (lf 15638143113)) (node (lf 62129856929839) (lf 1126029660020228204) (lf 62129856929839) (lf 62129856929839)) (node (lf 3440961) (lf 11006754852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9961593097067841052682) (lf 3506553) (lf 15838593132) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 9371648634557661675544) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 747672307484598280) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 6125057699778824273932) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117659959279762) (lf 756694358065217564) (lf 117659959279762) (lf 117659959279762)) (node (lf 67624059232307) (lf 9150566931048665137180) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407855771) (lf 141302814277652) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 891790798927478798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579279) (lf 1135001675037114412) (lf 10671579279) (lf 10671579279)) (node (lf 499745) (lf 9298140892434703007788) (lf 499745) (lf 499745)) (node (lf 16242262178) (lf 16375513121) (lf 16242262178) (lf 16242262178)) (node (lf 3473693) (lf 747682207921127450) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402121) (lf 981897979403911246) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625469003) (lf 8855364999165921312826) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279994892218925104) (lf 9076437670186895654920) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3375437) (lf 1044925280886259748) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 10268844169) (lf 3375457) (lf 945847186716442662) (lf 10268844169)) (node (lf 130304007577765) (lf 1080983768276009050) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 9372026965513663807564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675405039931916340) (lf 90169080578056) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854089) (lf 3506559) (lf 1099008059235991602) (lf 26939175854089)) (node (lf 103366442524836) (lf 6641539521041959993372) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967038163) (lf 10805673996) (lf 14967038163) (lf 14967038163)) (node (lf 13946306041455445884986) (lf 9076842996352382992396) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50031738707979) (lf 783715955963707422) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 7600896314765679738910) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 1157516374705487908) (lf 6376087583) (lf 6376087583)) (node (lf 3285391) (lf 747687700647411732) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 819754099167117364) (lf 303139) (lf 303139)) (node (lf 9445588753034933305504) (lf 8043708253324154880046) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846266603) (lf 1157554859894734918) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 9076689881661633511450) (lf 3424553) (lf 3424553)))) (node (node (node (lf 24740957921293) (lf 3309929) (lf 16375513138) (lf 24740957921293)) (node (lf 61026049777679) (lf 1144050653250650179) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 9127215112) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252833928) (lf 963859940119330832) (lf 135247849963594) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 7527046286976412385308) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 1157516373229092878) (lf 14564384981) (lf 14564384981)) (node (lf 9298289549712696230074) (lf 738668407570071566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043492070650799079562) (lf 783718705078321192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091037) (lf 9150566932148176764958) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1044926379994693665) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 15838576660) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 9372080992216517935150) (lf 1630345) (lf 1630345)) (node (lf 130307900154029) (lf 115459526344786) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391797) (lf 91270471270436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 774704907479523466) (lf 3277173) (lf 16509747274) (lf 774704907479523466)) (node (lf 3288703017) (lf 9371720687753653223440) (lf 3288703017) (lf 3288703017)) (node (lf 118211795902611) (lf 9372081032898448162936) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822294) (lf 74774173270024) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14429659283) (lf 837759151089598488) (lf 14429659283) (lf 14429659283)) (node (lf 12416639145) (lf 8043618171436002656284) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 1157560353694859278) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609204256956) (lf 9530359822) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 103364831715482) (lf 810742501865848876) (lf 103364831715482) (lf 103364831715482)) (node (lf 12819292335) (lf 9371927866530652176424) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 14093533217) (lf 1826977) (lf 1826977)) (node (lf 3326229) (lf 1098993765584617492) (lf 3326229) (lf 3326229))) (node (node (lf 26940786647049) (lf 1144016570873266234) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435877294091) (lf 9371873831031705026614) (lf 43435877294091) (lf 43435877294091)) (node (lf 69826438324303) (lf 1126034058066739316) (lf 69826438324303) (lf 69826438324303)) (node (lf 3547567) (lf 891802890870865956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113809185431691) (lf 3244411) (lf 16375513198) (lf 113809185431691)) (node (lf 8855234388183685070992) (lf 6862900447727854010392) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416787) (lf 1157552656710696968) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456473) (lf 9002749775282748817420) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330428900450345582600) (lf 837759151358033948) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924949019) (lf 9372062967922403770396) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853434010) (lf 141303753916436) (lf 137453853434010) (lf 137453853434010)) (node (lf 1153061708849987774) (lf 78072708153358) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122608365592731) (lf 819750794189783086) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098088) (lf 17248993398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440927) (lf 10335371290) (lf 3440927) (lf 3440927))) (node (node (lf 128105521160357) (lf 1117005968225271886) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 8043744288718243676218) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 9126969352) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3457359) (lf 1098968476817408036) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p36367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c5f587110e1a17248f091349b5713a46d551c984d210f42fb51bf864a1b4289ad1bf0e221c3469785c90b961c2c1ce8391226a47248f4cad900ba058a8e4d1c90b461c2c3878beb0e1a2fb43808563073a0e5c8f191e785b20b6c5a78a8923cb008c08551358e161c3c5f5870d17da158c30986152269478e19585150cee1b4443791d7911622228dfc7110e1a34bc2e485cb2392168c385870f17d62fa45f68701073a0e448eb8b4f05b2099c8f191e50cee21bc43887290e56222442985f70a9a10f43688a630656016c8df51e58e221c3469785c90e161c3c5f591e1897247828f1cd2f0e221c342e4870b0e1e2fac5f6861523c30e9c5f051dfa3b6298c00891dd82162a228edc567073a0e6c02d80bea3b3473c5e051d78e221c3469785cb0e161c3c5f58bed13960e5c8eb86090aed475e8b391cd17814756034824ea3931c44697870d239217241d391c38e1a1c2c5f6870f23862faa8e7c1b505511da63988768a3931c443868d2f0b92172c3858be90e1e2fac2bd8b4f072e0e441d3863b036a0a7a697d1cf0ae2472469751d19b9e36b42718dbaa39f0e5c1c891cf23a2474e30982a299ff33fc3358cf6a3a34744388870d239547468e785710b461c2c3878beb0e222fa43868bed0e020e741c8816315b2145419586d111121ca44288d7b0c660e9c2e88bd9036a10e45a782670af617da8e7c5710e161c3c5f5870d17da2f0431a91cd8c2e35ea5efc1170d2e346a58dcbdf0a522c6a8e5c2271b2310242e84d2f8e161c3c5f5870d17da0e5c1c882a91782185c6978cfd051e36428e4c70d0e1e0e5c1c8829f0c69471e447872d0ff610028e2c87b1059470e5f086151af547061ce839102c546fe0b18ad8a37b0e441c48995061d46ee307830ca3730e8c01883ec900f00e40a3471d88b60014403884d0e3944fe00b87938f261cd643d87348f3b1e7489f83b0a36f128c1db51b5818a00e400651b3852e06ca8d8c70b0a7615aa09ac35b026a06228d7c5870d1946b613981b504092b0e8d6831f06362b0a8d6cabd06522b928d5c707096a14642ab5187a30e0562097c3890aba0622095c12f025600328d4c03700c5469e19b91a5832e057a44ac895112e221a8d1c19706620d5c1cf446588ca13ea866c393070643328d0c6070aed467e13582308287131c24141418286001c0a051918a5e4642301c711089a180a8cec7110c05466e3ea837ea33317bc2f45191888246442b5446588ca119c30784fea2ef45dc1bf5197836a083a8cac1a5034e08128c9c6050cc146461dd8426a31f182c32f518d8e6220aa8c5c7030e0e2d8a8c4c72b10e1461e2ab8773111620828c2c88b0f51460e445880c904f1cbc4138556a3030ca48be517f8ab2109a8bec5110b5a086c20087ad0ffb20a43fe517b8f56215c447517986fe1bc48bbc7d322eb225c44a5173899a1a2a3b5c8670ed545c62cf85cea2df162c3464c998b3e173264bc273066a06d464c8c97073d45b61398335036a08aa8b5c15905321dd43e0c8730f8145a63058576a2cf06d48b2c3350541458e19a8273073d45862cf8576a2bf353c6a5839ea2bb34cc69b839ea2b70d5c18551598fe220128abc81d11051d1e43387468f93225c3e4515587b60ff2378c7030de1454e382851506fe05643ea915191161dca8a7c7090bea45361bf885510ae1f628a5c8051013219c43f4723901218843918860908b21ec42251498f2a070a417c82f0add451e388870d0e1630fc2ed8c38a28b08fc66351218c1a44828a1c7b9075d1fa640e87e88e4f1c9c3ce51418f3a0ecc89fc7270fd51c5e38b83a10fc60eca89ec3a5226d1d1643e8744a2770e840d087110e1e16340e983af03861ee63f4881d0f351c7e3dc871f22731c7400251378766116c891c7e310fa200a3f8c8670fe12656386870b07220e244ca912306161af2389c7130009445e0d09116a26b120c5f047918e4e1e4222cc3a508b143c600290f103651d5643d8754a26700ac0a58124838f06840e351318562122c893512f874a185c30a8285224a1162896c81d101120ce419856ea25715bc22c8833906644a64268806a247448c2ae84fa8f2b15bc3ca887d105d449e1d2845b050e4496404881d0f75071e11f81c6a2472654386870b0c1e43ec35c51078ade441c14351218e1e1c2c252865ea23f104c2f78c16a23b052c06b511ba1ae1eda88cc2830f6e1c5c3ca81c4a22f0ac41435115906615ba889c7b5222321ec3c3510fa2164436883856ea2170a44142473f90f61cfa86cd0d90fe144262b78285220f20cc882c84d0f71440e0548035012544062cc8d5ca1ff19145de4c3d8c8630f287ed0e307e143ee1c88389061543e640e87f28e370fbc3f8871b0e331c6400250e3a1c61fc287bc70f0e16128432f50f3874615ba874d0e90f2926568798d5c92ff1c3c385897f133a19044ca50f3a1e6342287ac56f106a1c863918721000943ce01983a30b1e06842b788350e461c840d08004a1e31e1c43d8712a1df00d400650ed876643ae3f190e98e2e1c5638a8004a1cf20bc872c87d0fc5438e38d90e1906215ba5c0c70f0e1a2e045d186171749437e2b890dd894611aa86dc5ab0b5a314286cc8671061435e43e8794a1ab0e841d18d98a1a7068469b50d18342071a867c1a3050543360d38248a1970e6c1cb81c9040d) (ReplayFast.packedGroup 6 0x1c3c38685750c692a3e388870d0e162a3c5778c5c837706940dd4aef8b562dfa547c7110e16169c2d68b7a8437086c642870b0e22307c3868c23151e16a45f08b70951f32146c7821b1a561c2c6978bc7051e33e20fbc7110e1e07dc2c64a678e621d4a3dfc39b04361c2c642870d18461c4460f8391046a2dc42d48d6e8f4f004463f43ad875a439c2b7421b8e1e1c2c6108711183e086c5ab857b1ad61c3c388858d04372f6401e81a90e161c346118711183e1e9c007802114ce064c134843d014e1d2c39487a90f7e2f1c0da8b710b520ca410d47bf8e161e9c0118a8f0042299c3878c210e1a308c30b87be8f4f1c2c3878c210e1a308c1cb83910f4e184c30b82a3178d1eae2b3839d0736019c032803501791e9e5ec803d03521c3c3858c210e1a308c2b38563073a0e6c1cb8dd514ce02f401a87a715de019428a832b036a2f1c16a87ab018e2faa3d5c18f22d51e9e2b3839b073a02f40348bd9007a06a4642870b0e1a308c3888c1f0e020e4402b8b7104c616a41948c6904361e9c3d587330e5a1dec447815f0da204342a1816f02ee2cd26eacbd9073a0e4404b8dd5036a019c03190d9806e057a6eac70b0ac60e741cb8bc717d61efe3858bd913e20e741c887bf018e2bbc0af8d43806e32c23dfc70f0e16308425e82d50e1a308c192819303520a643df87290ec204025eccc8507360e44118870b0e1e30843888c1f17b215ec5ab8dc714ce32143868c23073a0e445b885a9195600fc6a14dc78ace0e741cd8021017d350e0b18aee97b3371c385870f0e220e741c8816315de16343858d43178e371c642870d18461c4460f8567073a0e6c0da820116e202fc5ec8a669ba71c4438781f50b19350e6e38c850e1e1c2c610870d18461c441cb83890512185c86c8dd30c6a363c302858d1baa07d489a8d42a1b31c2c3868c23190a1c4460f839b0722436289ac2c50562298a6e3c391190a0e6c3858711183e1c346118dc721b316a41188b70905b20b42b74dd9805a367e2b790d907d93216387870b18421c4460f870d0ba232146cf916d0b1a2d5c2bd8d6a9b3f1c34385870f1842308c5e38dbd2399321638687110ba2089c6428d9f1af636f6388870f0e1a18d42b885c89b3f1c3438885d1044e34be1cb8391053d3216387870b18421c3461183970722184c30b82a9178d32063b9888b0ec12fb6396885497d7042c5474be9872e0e445f1c61305512f861cd839104592f660a482110b5200fc0338caa97831c4438780230b192d9e062800c969f089c2e54ad3819603245694b1b83520aa256cc7310f492a260da822c94c7159c5e0800f0ac6298c1ec85790e161c445f48a8917b210e43868bed0b4e14443878beb0e020e5c1c88ad9007a10043fc87fb0e521cb4428888f0bee0dd413182670da22d9c5a786130c2e4762531cd2f0e161c445f4870d17da2a245ec85a718d210e42888bc1001e1c3c5f589cb0e020e6c1cb8389077a371c2bd8b4f041a074456c803d080232143fc87290e9620842ab8b1b14c609a48ea80a296371c2c2b3839d073602f4042808116352b663858a8917b22f040078567073a0e6c05f91c114c52a261d3870b0e222fa45448b4f1782003c3868bed0ac60e741cb8ad90b52477c5b34ad98e1a1c2c5f6870f17d62f8430a871117d22a245a7857b1a5e371c5f18dd295132f040078d2f0e16272c2b1839d072e0e4464083a717c233e40858a8901922b640b1805502be32c6060800c97c734bc385870f0e1a158c2ae86330c0a18246ea8dbd077a367c257848b17c532165e0800f0e161c3c5f58563073a0e5c25e91dc99031c2c3888be90e1a2fb42d48b6723b62f04007870f17d61c042b1839d072e0e441d38be10c2a12e42868c810af219dc4378729101a11ec0858a89019247a2640c70d0e162fb41d38be10e1e2fac30a871117d22f0400785a916ce0e6c1cb820f036a18ec6e485ef1bb12f06697870b0e1e2fac3888be90e1a2fb41cd8397226a15e42bd8b4f1962320410785a90b4e2d9c5ec81b5074e2f0431d8617190932c6385871117d21c3c5f591350af62d3c3868bed23de008c0108a8914c6064421e8cb117b214442d391c1007a029c3a591c38e521fe420051c18e161c445f4870d17da169c6978cab00824702658c70b0e222fa43878beb226a15ec5a7802114c6008c54491f123de479c1d38cb123862d9c01f91c1a3822b628e1c70b0e222fa43878beb0af62d3c697870d07360e4411a91c3036a18ea658c70d0e162fb43878beb17c21854697871117d20e6c1c88cab196216a431d8b67036a08d28f3c70b0e222fa421e870f17d612f40c8803d0e57029c3a6872b0ec6040a89ad1db23da44d28edc70b0e1e2fac2b1839d072e479a89ac70b0e1e2fac5f084b90e1a2fb430a871117d247ac2d38bd90b522d9c697870107360e4433b88710e561d348f98c7f23b6321453182690c7644d411a81b50b1947ce385870f17d62f8425c870d17da1854380867710ea1cb43d088710e561d343888be923d6169c5ec85a916ce34bc1cd839123de44d411a83d3035237240f6863b036a2d3a89ac03d00b6298c0c99134a3d734bc8f551f185b20b6c5a78023151147be1338269169e008453151ed9a5e1c2c3888be90e1a2fb41d38bd90b4e47ae64083d31b8d47861349135887a029a697cd2f0e16)) (q (ReplayFast.packedGroup 6 0x26c5e8809d189a1f540c7870d0e161c4462e832b0e0221bc04f837f10420e741cb856302161c2c387871118b612d451a8701072204ac00680df0546184c339412b8e161c3c3888c5b096a1c3462e8515031e1c042b3855d02562d1429283510aae2ee421b8c3b01160efc213412b8e221c2c2ae839d01c2298c1a1834b181e2ee4043813481d30e741cb856323c9027638587110faa1c3462e832b031e1c3c62d870101c603945a28a63059e0d341bf8563073a0e5c04e810a813f0144388870b04ca09845b0916d16f50276388870b003e008c534826516c1026e3ea877d0ec21c34385871118ba0cac0c780510e1e316c3808567073a0e6c16a80db152602742a284b5189a038c0728b4514c60d341bf817500d202ec534809f0e221c2c1b7809b02ea038c5a2409f8e161c443878c5b013a12d462685450ec2036c54982d50faa1df43868c5d0656063c028870101c603945a28a63069a0dfc0ba8265013e2d840118c6e813b1c2c388870f18b61d8406d8a930e96063c2b1839d072e03a4066810b1886003c04e801f14d21ccc09580a68e67014421d812d874e1efa095c7110e1609940118b60813b0e7438587110e1e316c3b080db152603a416a870d18ba185c380886f0ce61f543be832b031e01442b3839b0296027462680e301ca2d14531834d02da0dfc034809b02550276410877d0e1a1c2c3888c5d0a2a063c028870f18b61c042b3839d0736190c53180e1168a14942ab816f00d20274095c0bb14d1037e385870f0e22037c62d40e98e161c3c3888c5b0e1a317430b876101b62a4c14480e9025633f206fc0df01ba31343218a6282571c34387863b073a0e5c2b1810b074e1c2c388821b0082007c53440e980a2324206dc2d5031e12f4063810080a31c34385871118ba1c3c62d803d01b62a4c0c884bd05b601445e887a90e161c440748b4501b62a4c0c88a35073a0e440af810d006e04ac65f800d181e221c09683470e66314c3bd851f02e132fe386870b0e2231743878c5b00a22f4430b8325146a1c0401b812b001a303c0968c530a0e1a5c3664217832214540638d8e83cf33fc67e40518e221c3c10b858d00a21c443858a35042e159c2b18cbf07b207340e78b611a5e06a402881bf0e161c3c3888c5b01b62a4c16d84bd032228d40f38a690022099408181e90eca1e8642b87a083cf159c1ce839b017a079c87780eb076d32fe10b80db004a02a410b870b0e22014451a839b0712093c0e64bc783222f1a10bc70b0e2203a45a280db007a0e741cb8391053e0a8c0d481b50c262dec10b8a6301de03040af91d515f92dc6387870b23252b4e387870d08fe182431942178e1a1c2c3888c5d065203a45a280510e1e316c06d8a9305b6064401e870103922ee41a8825706fe085c3ea486d806e00323ebc8730ec5079e2b3839d0736021405e40e983ce1c443858a3501d21f0e073800c81d3298c0f3870b0e2228d4074800c8f532bf428a80c71b1e3204080412f8fae0dfa074c70b0e1e1c4462d812f0c8603a462641e7873a00d45b8412f818201440df870b0e1e1c4462d80db15260b6c25e870d18ba1c041ce839107122b4c0af861315fa19cc28a832b10da21bc39987290f86222415c86cd06864762028c7110e1628d43878c5b00a20034060812f168a039c0748a63189a19943218d191a8a364c4ca91bd1bc60bfc607412f8e1a1c2c3888c5d072228d4028800d01820e740af8afd0656036c5498ad30c261c3c62d82db097a0644380839b072e0e2409787290ec21f5443781030cee19cc00785790c7a08341628b6114c6079c6ea412f8e1a1c2c3888c5d072228d4028800d01820e740af8afd0656145406d8a9315a6184c0618191007a1c042ae87731112055c36681130d1e13f462940518e221c34385839d07360e2401a80370f5209240978bb9168a01ac5348051009e086c2e88a8f1add2b4e386870b0e2231743878c5b0ac60e741cb839101860304151848302be2f446218ad30c2e33f23d4c70d0e161c4462e855d07220e2401a8037197e265418884ff19c2303c34b8c52842f1ca43d482168f8f064408280a70e5f1d8c439874c81b71cbc388870b14661c3462e870f18b61c0406d919701be037406180c1168a2bf46268a630cca12d432182cf069a34646e08d93022604448978c0f0ce646f443c82b90ee31cc43e3472f807a1c443858a35073a0e441c4800d006a00dc86c812f15fa2d148df91d514c603946268525239a1c34385871118ba0cac28a818f0e020e441c481570ee21de4399872f0ef622440b886cd068e47663478311181d4756386870b0e2231741958515031e1c042ae834d23aa055c3b887790e661cbc3bd889102e21b3428f868f09fe314a8eac70b0e220e441c491cd82220c2c60751c1912e1f0a8dfc70b0e221c3462e870f18b60e5c1c886130c2e0a8c5e85197873a0e44060815ea1b30e741c890d8a2d721dc88cc8290ecd37561a6837e9b1f0cac0ac4d2b8c2e46fa642c7110e1e1c3431985710b9531a61cd8397232d1e9e2bd87a698432f6440f4c1f8aae2fae3b1887310451cb6396874e97b3225c3bd4bc7820a32040ac486590fa2192141c1a30e1e1c3438586050cbe198431a848505560a2422b912505052dc601b812e96af1c3c385839707120b1430284ad0cbd2cd60d0911895df) (ReplayFast.packedGroup 6 0x144380801f004629b45b28269087a15ec6dd8d9b0be2372c338860510e218cc43983a70e9a308c02080a68be31c3438585630aba18f424584af189d0556386870b16021c3c144863b02aa2a5c1d38dbd073a0e5c2b1810b0e1a1c3c31d870b16020e9c00f8023184629b40dd804117c2019c09a41558e1e1c3414486350c0e18ec191870b18be0b540c78a41148a014438084bd018e33dc6758d03074e308c6de851319f217c42c981010ade1d9c3b18831105221cc43387db0eea21fc1bf815505f21a7a52ac03716cd021e28a8d8f0ee61b4203ec08700fa1f5606087d49113128c07841358e221c3409a821a8fab00343dfc3970722069414f8aee8f0b064416d84bd020245ac33b47798a2a0cac36881550ee72244399c8290ef10b3e3028576810f43ec04340e981d22bec573811d156903a63b98b2d0226302a04dcca91a26052c67b40878aba021c04d808700fa1c3c386870b0aba181c35c85730c6613ec230800c81372b4c27e4087810e1c3438586070d75021e385808b18160e441ce8161010e03a468d8d0b09c6026c68640e98e16302c04d80e91b8a13946dc40e989ce329c0a58cf28137030c30490dc811734246c382ff1a9d021e386870b16022bec57386971b0d01f6309870b073a0e6c1c8838901360584399807d04620c2c406842701160b3c07480870f0a2bec5738ab5023a34223c2c391073608c41c4830b101a109c3ea8ad30f7d0b3e1c8838906160e740b080510e160b3c4448bfb0bba32b43c28d1691130e441ce816107120c2c167870b00a2342408b8c350bba32b43c2c14b19f50b3e38580510e1a2c045788afb15ce1774167408b87220e24185880d084e01a4386870b0112022c074878516022ad457d8ae70d2e047468d44278e1a1c2c213480d8e1a1c2c2ae84ff09f6167c30786b88f0b0e441c4830b0b461f540c7870d0e161c0460a8c0b165a145419586d10a3e0d44089889302e61cc639887848fab1c2c3b98d088f7f1c2c6058b2d0226342c68684e31a3501f63998391073a026c0b087110e1e1c3403e85710c6601fc1d385d080ff159c1ce839b08161ca41df80be80fb0e441ce81610e16159c3ea840b04361ca454787bf00fe01f456580510e1637442ee8af08fab1c4438685ca8e531c44386821b0ba22a3c39447bf9a2a32ac0a58cf88f5345342fb477b80a21c3c3858c130af62d523b9c11702222d0a399c09b007503a638580e915950b3e34b8ddc81d31c343858bbf176a2f7c5cd409b80120144388870f0e1a1c2c2b3855d073a0e6c1c8838901d200e405d81630136086c21c87291b7a17448b685c90ae2167c215824f061a16340e68b5714c61984399819304d20b3c0208c9b19460ac465942cf80a21c3c386870b15fe2c045738abb15e22b2c167831f068615ec2ee914e8e670144387870b14d62974530857b03823502394c70b07360e4465582310e5229540228a5e8e5301040218ac481370e742b3839b007202ec074810d074e026a095cd411b960ac46c6409b8ace102c5698391073a058c309870f0e1a1c2c2b1855d072e0e2431d8c850c6645b41df83bd0c0e042c27c830d01361ca462f8c4514d62d8c54a8515065612ec064801105ae04aa394c39d072e158c08580510e1a1c2c3808773097a0b6c3948a6d0e6629723b9c0510e1a1c2c3808a91150a2a5c25c82d90e6715ec8f1472980a21c3438587a716be2d6c5b28b550d2e0324681409b80a21c3c3858aff157629543d38a7680a31c44385839d0722014404d816315f9109e2cf86bc880304a404841358ba22a3c655412d9a160fe464a412b831e0414640815481bf08ac2e5409d87220e24186409b8e1a1c2c3888c5d065614543878c5b0e020e5c1c8809b0e52222404e80df0b4634ac3688be317a1037e0288ca101be1c2c388805107220e6c04e823516f6085469240df8e161c4404e809b0e5222243868c5d065614543878c5b0e0234ac3688be917a1027604d872911121c34385871118ba0cac28a870f18b61c041cb8391013a168c69586d123a62f4204ec09d01361ca4406870d0e161c4462e851500a228d43878c5b07360e4406f83a71886185425c847b01922a4c01182310371037e10d805107360e4406f812b1955037e02887110e160e6c1c8804501bd04ae1188a8e81d3168c2b3839b072208c42058a8f0435037e1188b7a813f00e4658409d8e161c443868c5d01361ca404f870f18b6185c5e887110e160274621856707360e7402880bf14d21fe43868c5d0a2a158c1cb810b15260e9c10d80410876037c200409f8e221c2c04d8729013a310c2b3839b073a014405f8a6911121dcc3868c5d065614543808563072e1b4404f810b1526031c5e883a70436010406fca8f18de06d40088b60813f1c2c388856707360e7402880bf14d21c3462e8515031e363c020812c813b1c2c388880d0e1a317428a870f18b6185425c847b0e221c2c2b1839d072e03240858a9281371c34385871118ba0cac0c780510e1e316c2b3839d07361d84437809b17a2027454984bd05b6040c080800f019202fc6218a6900222d8404f81a9036a2dec01f8261074e086c21d917c813f1c041cd839707220aa410786130af219da04ec0510e161c442b3839d07360274534801f017d0276385870f0e22316c04e82d901d22d8204ec70b0e22))) (q (q (ReplayFast.packedGroup 6 0x2c043878c5f0ace158c1cd8397017e042c6388a6d152e0044020803f16ca308c5bf83a722da1d9a04dc70d0e16290c04d800c82bf1e740e2409b83ce036c386870b0e1e317c1cb839119fa026c623861902bd079e03f870d0e160e742b1839707220f4c0858a970136311c0648b010f0a058a04dc0db0ac6030c241407f826a01a406d870d0e161c3c62f80510ace158c1cb839100fe026c62384b90e5615ec5b283d90042008c00787ab14da2a5c0c9843d014a0b6c3a788570eca0414065815f85462f4a04dc72b013601fc09a806901b61c34385870f18be290c02885670ac615ec5b283d9074e008400787ab184600345368439032602943a987df1056120c22f8461189e316428291aa813701fc09a80690e1a1c2c3878c5f00a20e742b38563072200d401c81611602063c04d857b16ca0f64010800f0f56008c5368a97087a0b6c25e80a50e9e215c3b281050192031c42a8c4717a60e9c0da872881371c343858135006a0e441ce803902c2026c580407f826a1c343858a43073a0e6c1c88389077e057c877800d007205841858c150116079c118807e83cf2034213415f8182036c386870b073a158c1cb83910216079c0af82a30faa2a5a395c0db1b921c343858397072233dc1518d8d05262f4a09ac72b077a04d4395870d0e161c3c62f805107360e5c429857b16ca0efc107485381b63724694870d0e160e5c1c888528f4f3374668866b19bd17c616c81ec826b1cac386870b073a159c1cd813514da0efc05e41358e560efc39581350be20ef40f3c0db19fa1c34385870f18be158c1cb839103ce0a8c5e98619188e120c3b1c60d21ed17c6386870b073a0e5c2b1810b152e025c395870f18be01443c283bd148217c209ac70b0e1a0e741cb856302162a5c0d4839102c621c458080c9018e311c5e9813500820e9c61141358e1a1c2c1cb838918de00445b283a7192e04d2395c70d0e160e742b3856307360e5c39580bd14da1e9c0858a9710e221541ec8dd30ec521c66488c71013232e23d3c70d0e1621c42b3839b073a1cac05e8a6d0ac60e5c0858a97148a00445b28a410f4d2916395870b0e1a159c1cd839d017a21c42b1870f072e042c54b83d90e2231c4520858c90e31cac3c287a7997233b43d38cfa8f0b036c386870b14860e742b183970722042c0af8a97006e003406281430546311c0658bd28e571c34385870f18be014400787850af62d943d5802300422a5c536819105b612f421e88710e55290606d870d0e160e5c1c88b010192031c6238bd3074e0aa40da806690e31c2c38680510e1e317c3c2857b16ca0084536887103e61d8a438c03d00a21c2c386870f18be1e142bd8b6500462a5c42a80db0e1a1c2c1cb839119fa0aa46728bd3052233aa42ac0db0e1a1c2c1ce83970722058c15487d59602031c5e9478587a61e123d2c0c90a1e2f1a3c2c7ab00a21c3438587010ace15746688d9b0f4e1e942fa84350f091e9606d8dc90f56003c386870b0e1e317c1cb839110aa216c42b87df0f4a1f5454b802316ca0b640f681a910a733dc154829717a51f563b28c670e1a1c2c3878c5f05b612f408147ab80a21c34385826704d22d940108a6c8f4f1c3438585670aba106c3c2c42d187d1d8e2b3855d07360e243b1476797a618646234763885a0944386870b187e01445df85dd0e1a1c2c61f8bbf00de335a26dc85907fb20a43a8415584d210f405140db82aa15e4309870d0e161c3c62f87110e020e741c880db09b6058c5808763152e0b6c25e867710e221cc3a6885307fa371c2c643fd831e003c2bc80510e1a1c2c380839b072229b40128269087a472410083fd014d1d8e0aa8bc101b5136e0aa80db0e1a1c2c26d8bc1152d136e01e80db001e05542bc86130e1a1c2c3878c5f00a21c040c882db097a19dc43888730e9a136c8f08a6c89b71c3c06d81550e2200842c643fd807e168c11a8b7e81b71c34385870f18be0e741cb856302162a5c25e82db0c2605542bc87010cee21dc41487670322040c4388873104621bc44587f90ace0e6c1c88ad30ec60e9c61183fd02c602fc5808a6d01b600440208bd316ca45b409a43fd80a210e4386870b14861c041ce855d072200f46a1815f1602144c2ab83fd09f6316426d84df1a191d8e386870b0e02184c0aa8579073a0e5c2b1810b152e1c3c62f87850722311c1d480c91602057c0b180550fa91a7e282915482ab0e441ce815502c6057c01b870d0e16290c65845f18f4e2d920aacad30e161c340aa8bd31602063c309870f18be290c0288701073a159c2b1855d072e17c408583d9152e01f416d84bd0d3e308c3d584390a2631a45b2857b0f4e36ec33b8a6d10e2013c439800d104603042ab8d1309ba13ec62c469f95a61c3c386870b0aba0e9c62386330192181c6798d0319e213e42718c588be31c34385870f18be17c416c82db16ca008c54b45f1877e003c56986130e1a1c2c3878c5f00a21c0434f8a97097a1d8c2bd8b65004229b4134843d148219cc5228c23074e311c0648cf30be233b2522c18f00821caa520c051087a09a4386870b0e1e317c25e818f10e221dc43988290e9a1d9c053810500820324611887f874e311a3b1c70d0e161c3c62f869f152e12f4007818f0c261c0433b887710521d9c081469f877e003c569818f0c261c34385870f18be) (ReplayFast.packedGroup 6 0x139422d488b8be621f65f6882090f7007c05e4873874a2bf2433c18f230d04d60c88134810f063c043485f8e0a478a141c3a5050521760c7915290af068c897484d834244c2423c68f17711e9625d87a48ef3063c3bc4843897629023a7c7050e9d20ee3838d2a9053063c6c7481d8e1e46ba40dc2e522c51f7e387916e8cef1c1c33b46758e0e19d2338c7070ce1055e0c7815682b3063c0ac46ed8e061bb2377c7030ddd1ba638186e88dd71c0c37546738e0e19ca365c7050d9506be0cf81ae87630e841d841b1833e06c20d6c19f0359029e0c980a68147064c05145f78e1217da082c191020904060c8810081ff064407f41038322040a366c7050d991b4638286d08d931c1436446cf8e0a1b3a1f6c3a307d90fbe1d183ee87d70e8c1f543e987460fa21f8c3a307e117ce38485f28f9f1f7c3e747d19052206a3c1c8290f0500163e880048f7b1f443de475f8fa21d7a3b7c81d0edd1d7640e875c8e7b207439e459d90ae16723ffc8570ffd1fee42b87fa8f67215c3d9481390e6204a407c873101d205e44588168ff3222c3fc47cb91161f2a40ac897102920e6426885e8edb21343b6475b909a1d6a41ac867108d1d064338740905721f441d473790fa1cda412c87b10b9208e43d88388b3b210c2ce456f906a15ba2abc82b0aad20864128556903f208c2ab47db9042155a3ecc81f0aad0dfe3ed837e8e4b1f641bf40058e4a001222bc3a508ad116e1d2845a82df06340b74171831a05c20b9c18d02e505b60c6816c814b064c0524be58346442a142c1a3050907160d081c4838706840e143b387420eca0bac18d02e921c638588708ecf1c343b34be38e1e45ca3d5c70d0f5521fe0cd887e8f0b066c3c24155832605525efc70923912f760cf91b297b70b948d64bd785ca459a5e9ca6b228d02fe0cd80be8173066c05c40b7833602da05ec19b017902ee0cd80ba82bb065c0ae4161832e0582300c7110c0117fe38885fe8bfb1c442fe410b8332042a0e6c1a703991b7e38686de8d1b1c3c34641cf834e073a0e8c1a703a1072e0d381ca8dff1c2c37f468b8e1e1a2a344c70f0d111a1e38786868d0b1c3c34241b9834a06e25e8c0c321bd06de0d281b6837b06940de4189832a062237ec70b0df91bee38586fa8df31c2c37c46dd8e1a1b7236dc70d0db51b6638686d88fab066c3ea479f90e61e7a3eec37f0aae46343ee47d38fa60dfa5e0c37f0fbe1f725dfc17701212bfe01a80a900c5201e0608177100d2a5e2cd859320b110be01c8a9688530e842458afe84a710bc2ad8428849b09341c28252977315741c8838909fe0c3c5424abb8b2e2aea0afc3a102bd1ebe44b87ae82bf06840af4ba38346449a57fc4e3226d1fce5d1870f0e162bfa351c6a322ae1fca5d7cb7b08263332547c5970b3636d204dc70d0e16026a542ca8515222a3a5d6c0510e221c345d64a8f8e1a1c2c5474bad97ee1a5461c43afa1d60eba3c3c19f0f0d2e8e387870b174630f45314ba38c7e19145ee4ba197161c3c3858ba70c822e8a434c84d10d106ce0cf81b2910321344404b478e221c3c5a38ba30af62e8257fcaff185d2dfe5c68d7e96f72dfc5bd8da4973b34dc11f8d74971b358c2458d5496ff106420d8d9896f710546da428783460a1a3f1c87d0fc62db61d083ae8f0f06cc2b791c50f0d2d9e5b38dab1a192d9e27384e31a152d7e387870b00a2315c2bd8b5e96cb157427f80c509f12a4e5498a910e1a298c549869517c92d8e388870d00a2314434a8c0496c3164488a4b5b8bd22d5642587e496970e848a090d096931c343858c2d185e1a4c6134b458742450c8684a958e1a1c2c54a8a9118061a4c600484b90ce212a54ac70d0e162a545ff4b018346441a55ac7110e162ad45ce4aff97b619046154ac58dc62b1257ec6a32296116a57dc70d0e162d345a5869316912bc6060817701ed2bbe53587110e162fdc2ed8bfa95cf0e8487648339066116a565c02101211e563ca81c4958b35fc1cd8389072e0e448ae913522bd2aee37185ea90a71c3c3858852956b30bc2ed8c2890a7214c55a86410c7e2e3255ac70b0e1e214c5318643175d2a5e0bb8094909321f4424412b872e0e24162812b14c52a566248695189520de41b856e95271c345318bd50d262f5a548c69b0d2e01fa547ca85186a1a546194a858e1a1c2c5fa8bfb0d262fe253bc70d04362fcc3498bee94db2dac34a8b7694d717942ee8050906320c48794a6983424522530cc1d183616a45b74a5f8ade439c1d74a5d84361c443868c170bb22db42d48c18948b10242e44a41831e032416b81048c4b18942bb487f84ea02ea438c5310dfd215629b84ae90a72e4487f8bac8fab114413e80bc8f570cfc36e479d888e15aa2fac7090be91e1622780ba8ecf18c436d47538e1a0ba4316868882c7065c0b1475184ea08c23a7c32b0d9d1cae30591608e53156c2054461898214d4220856a884f155c6108174873b063c193803f02b1079e14882971e9104d616d84bd01b7155c5f581008137182c35c407f826a01a4386870b00a21c041ce85670ac60e6c1cb839100fe15e404d803500720584580818f07a602fc53681e70b46472442c88290ea205540208c2301b6042c54b80c910fd079e2b3839b072208c4205872881b704d404d80351922036c67e870d0e1600e41c8839d02c2)) (q (ReplayFast.packedGroup 6 0x29ac2f083a310a6326c69c802d0346367a429c3a30e1a1c442b885c9081235d43088a6b07e606842b790f907da00b4650412b872e0e241628a6b00a204ac53185d710a625fe6a28db7196606841d18dd890a71c3c385866b147628fc2b7882f21f220ac2c181c1193634ec01683ec8f4f35ec09d86050c0e35d4388870d0ae217242048ab500f9192e0d090e08c231c4438685710b96172409d870f0e1618440e684090f4e01fc5de807d0c9635ea3d3c7a70ae235d42ba8d7b2342181455a47a78c220734388870d0ae2172c2e4870f0c262f5c1d387a717762e1c30c8baa8f4f1e9c5c18ba88f4f185430d8b848c97184c30b8bd71711184609d86110c96214c3b1813b0e1615741de84f9176a47441de870f0e162ef4028839b072e1e9a429c70f0e1618445de805102760e6c1cb83bd02561e9e2bd8cf31699192e3858611133a192a308c39707121844307860b058a192c1d2897f1b81192e38687110ae21724204813b077a182c3038d7507e615d46bd839707120b143d38d39193635146a08d3b0346192a3d3c70f132a1e9c6c48db71b5a0ac43358b908f4f159c2ae8d7f013e10ac5d08bb708321e9a325c5990cd600b45db8d9e8c2335d409d83970712214c5ab8611058a1d8c1db864b0e1a15d42b3855d07220e2421584f9013e0c3c5b38b950d2a2eca325cd471b8a0ef41df83a51b72373c64585990c95214e6ba813b0e22214c5bd8a8490a704ec2ba870f0e16159c2ae839b072e0edc42986651bc635141df83bd190e08342158dcb03ba027c27f8afa96f735d4386813b0aba121425684a316f62e3c3718b8b1b6e13e42718bb2971f351c6f182b11b292e2e6ba8b7b074a1c442ae86e30d26364c0d184f908b62ec489685d2950b2e3c2ec83b51715196e5c987110e162a145cd46118cb6128c308404b8052012a5c1c61717052dee6e086e31b892ad66c386e31afd2a162ec8b968ba7174c2b74a5fa24a116242bc69510ad1e263c490d7038908064158582827704ec6ba41f796f6080209dc13b21aa35740fb8dd31aaa104c2cc8310948b1f8c3f743119a4a067c52f41f783ee357486a90d3156a35545b68ca10fd600b40024201973a44ea0fbc70f0e2204ec2c685670aba10940fb83110402440c5429145148a3552542c1f718f10c46388870d07360e5c8e5820483ef3574388813b0ace1574212870d073607dc20485c90b3e2e7c05e8d550ace15742128413150a0c423f9c7f31afd2a160d38ba510d90c462ae8391071213fc1888a851b0d2e961c8800700c203048d24b9f834e00d487781d101ce0252522c70f0e2216341cd8397037e44ec1029103175d04ee09d8d5c81bf1c443868573148a037a09dc13b1ae92e065f6889c827704ec55ac4131aa9037e388870d07360e440d2857301bd04ee2b385630aba1094388870d07360e4409d859f0b92172c204822b034a15dc307860b095e2dfc55a4b4783e6073209dcb470ace1574212859921aa35546c3870b0276280c52f413b97a61c441c883890bb61a4c4fd8bad027630c25a3c5670aba10946b58b471702361c3868ba50e162e9c4c3839107121a543498b93173e04ee1888b65027600325c0c5670aba10944c387110e1a167c2e485cb234235ec204916d17012ede53587110e1e1c2c5db85d9177929062cf8a4098f30e6c1cb83910712457263ac0a9039a31e463a8d1f03ba34a263ccdab18fe076c63c4dab83b207946a046e584d210f41958515031e224442c86cf0da217cc2fb866f0dca0dfa6d2c2e30d152cce13885fe95db2ccc0888aec9b370d940c44d9980460bac0854d8f86be363617082c49a6f0254048826f017d34ae24583b29a371b3468cd1d72335345e15581ce9a2b1d0438c4d1385620712686c35b0615342e13581b89a0713dc0628ca2988f08446234cff871a0e4c1514ca7866a09ac1cf4ca5994e32941cf4cfd8cd6160a67dc6070c621afa67cc2b1219d33de335861c99e70efc1064cf1895e03c2676c2770bfd33ae14481ba99cb0ac4648c1c503a632440dd4ce189160ec266fc1f5039933768bb86ee99af305444b41ff83fe0a6e14d81ba99a30fcc1d448718d7e1ae41b18870999b0b8c3444cb19962018265fc41516d932e6321858299630cec1164cad89a612146514cab89e215aa654c47f0751328e307846a815702ac02f4c978fd20eca64ac2bb039d324614490ce90630fb43f88830990b11242ff4c81888617fa638c5ef0b0131be23b845698cf0ea462fc46d08b11af618c87dc8d771af42b886ba98bb104c1d94c5b8f060dfa62cc7830f99314e1f9846d075131462618688989f1f2c8cd4c4d8522433a625c2c518930b84078464b83ba29a2323c64b0c8e1c0c1a78bf70ddd311e0e981b898870aac0e981ce836f07cc0db4c3f8cd6187a5dccbb90add30f61d48c3b88da30d61d88c33a246115a617c7bb219d0c261838308985b0a6c0f881ba9857433c065845698530a4c8674c27889602f2184c309073d1a96352857698470cfc0b14c2190de475c3664c1b83de073260cc41515cd305e1448284982b121420683b6885f00e40bb842f0122091405f4c0fa25a1e3a601c33d0dbd300623b829317f7115c5fcd125219d012e04c87190e82012a5fbc827113d2fae1d2800497d306946a14bb9a25a115a57ed0e5076129060d291a0912f) (q (ReplayFast.packedGroup 6 0x2b4c51f8995007206fc02885670aba0e6c1c484250496024c6b587110e1e0e6c1cb858d004208120fbca3f037e2ad46aa81f7198d2b4e51f8995158b069404f4a3f80a235ac1cd839707220e248ae8dd30623357451f83a31aaa35d42098310956b01446b54a95a34a0182549c039177d2a4625682c4951f30240888af894ef1d1403c421b8e1a086c60e869514ed2986388870d14c12a16272845894d700cc1f84a5fa1c60fa252ed189103d291688a8a3ba20a433a439c6e310e528c63498b2c8cb72bbc32d48578b5616a45f9480d8ace0fcc2ca855d08561c4401888570bde203242bc3f30b2a35ac1de83f71aa91c062ca88308cdf01f42b3839b072208c42058ca107f229746ba466d883235d21fbc415148a46e21fac3f9194101462b3855d084a215c6ae842f21aa28c46aa8d7507ee0fd42ca807d0e221c3c386870107360e442f7841300a227e461b8c390cde19b42d686170d8e2dcc5e490e1105e08b40da884b21ca2d648cc8c5d04b20d4c2918c650fb928c63888a311aaa447c6ba4a319aaa1c44387870d1aea17bc2098c37187218541d38c2490af35ec6aa870f0e1a2b4c6b18857147618cc5bf8c3a90af158c2ae83910712181430384af16fe361c27c830d15290eb631f83ac90a735bc69282151941211e1c8803500720582406c9f91061201e5698d7a8fe705c439885568f7f121422d442f80fa35ba141c1c90371026e0ed81c280ff07cc0dc407d80fe1c44386839b07220e2403e809b0b961724204822b1ba6092a04dc09b1ab9037e14b81b0813701f41de809b1aaa104c6ba409b8e1e1c2c2b8871100fa163403f839b077a0e2412581c90cc2214c2b3855d084a093c06f83d30fe61c3c38586610ace158c2ae84af018643bc217884680fb35ac6ae807d0f7e203452f809b050615e403f87110e1a29ac4038a851b0e117c86591211462172c8b68856950b297c04d82830e221c3c386870b0cc218342e58d8708be2f5c42bcd7b1ac61c3c38684e310ae301c30b8c08900f29ac03e87bf101a297c04d82830e221c3c386870b1af6201c330860d0b96361c5488a931ac60a0442b8bd708bd215e387870d0e162f2c5e68857179d201e406807d0f7e297c04d808b14d601fc1cd8389150a07244038248950b203403e87bf14be026c535845f1b0d29ae03e87bf101a297c04d855d224213e2531c1a70aed297e0d1870f0e1a1c2c1c8838905e60c34185860b0d6e197c33084d309ee121415591271ac520361cd839707220e248af47bf80fa01fc387870b0aba0e6c1c883890ae215cc2cf8661049e092c0e4830d1b0e117c27c91b510190a0e03f870f0e1a1c2c1cd8391071218145b8865f0c6611b43df859f049607241868a5f08be36541418ad31b89297e2ae845d09f11efe30287be94771c3c38686050c6611b46b182831a9d256652f828480fb35744ac807d147628fe2cc8d749477167c03f87110e1a0e6c1c485c907e6037c2048ca1005a353c0d1886909ca342404f824e80fb01f46c3495980fa361c6b1859f0c1e1c2c38686b907220e2435b84f7061521a61d1871a8f7f1efc2bb464983a633aa22fc45f0c911dee1cd8389034e092a324c77b15222d7a22fc7110e1e1c3422f8a910d263034608857b16a5117e3868b6308be15ec5ae869516a1117e387870d18aa1a54603407d8d1e01fc11b870b07360e246ae8d7f0746166c3248d7b049e092c6ba81a7156a0144434807d006a00345b2809d08be2a541db840d1576212c51d857b0c86438453181c912b128ee387870b18ae2a44609445f8d1e0274387870d1476182422f863294771a3c3858d63013e138c0458c0a90d31a3c2b385630aba35542128ad3082613e42578b8d169119266ae859b0c921b8c6ba46498cd635741d1807f0e1e1c2c51d9115105e21a441586490b060aac0e9839b0712073c1254a318e221c345a74a2d8fd22db24dbc23f038526be0178720933b254c4ad85db127d25fe4cd85d9132118460d285768277475c3ed412b97be136c0aa407f872e0e24308863d12fe267415582c5039a35d4371812b1af601fc09d87110e1e1c3431a807d1a5e06d46c8499d83a235d4308897f0c7a2b124bfc07f01be15dc429c59f1b0d04ae308863d0255184603f80df0aee167c3088d869067068c2b746119afe04ec03f80df0aee163c387870b07360e5c1c883890ec6197c242915f1aba358c0d186108f4f138c22d46118746138c419412b827601fc06f85770b3e163c1de870f0e1635ac3088db71b7219ac3718a3f0255184603f80df0aee167c2c78d87074635fc095c70f0e1619ac3718649147621a488a407f9aea1c3438885710b92172c095813b039a1e9c3098bd703a6074430891011a9e068c1de82ab0e2201fc2ed885312fe20b4411899d0afe35aa4cec7110e1a185c30c83a7188125fe388870f0e1a28b430b8a3090a7068c86789af221901fe0d182ab0e1601fc86789b7221901fe03f870f0e16185c30d83a7188904ae38687110ae217242048d750c2229ac1f9812b0c1625fc4298c9b1a7234ec01681a3106125fe2cc8a8f1b71214e4298d5c82571c3438885710b92102409d83bd0f4e35d43088a6b07e61c3c1cb8389058a04ac2ed85e112fe26746c48d3b1b5a0ac43358be6933b35d409d870d0e2215c42e483f30c221e9c1de84090256) (ReplayFast.packedGroup 6 0x25d44c2898f0bca27e24c2c5db0bb226124ccc5310d661bea4baca03146617744cc49158d761b0430386de919314b45a447c582761b322b8c1bd05ca06e2188c459062230fa15ac1a316be068480185e70ae210341c6903d056a40ec1128b67039e074c3e29035082640cc1db8b63119217442278409017d23262608485034640e45af8225207a0e34464883f0fd243e41d8903316c62cc400081a30ada172c2e8859f07e6111c81a9043062a0fbc24d84e3206d23265af82251662068c2c085830bda17642e88409080606f474283a7062a0a7419b88c90a6e40fc30a8a0e8f8b068c0d0900316be179c15a8b6f2075179e0f987ec856b168c0d181a1200640f42b8838b071a2d7c2b68e3f0fda074c0fa90390c0631c42f7883f107a27143f4873d225a20d44258017003210dc0e882370bce1b84293834f122a28541d884c120660ad414e81bd04220cec11185b31222010474242b5942a271416681a31a9a35240d0903f0d1a28a45ab84bd20820ad425087c5206e209c2398456922b1b840d184850c8a410433386650c0a2416266868c919325d448a803f119115c60d181a12006073c0d185712076068c5af81a12006074411b85eb20791fb60dc8335037515c60d181a12006073c0e98b6916ca2d7c11285710fda2dbc4824967895a03ca482c001034615b45b9457183462d7c11281a1200601fc71f838b0e6a005c5b785d1207a10240de8e85066e15c44b3803f12092dd65af82250002068c2b687e50fe22dbc5b9c5d116e30fcc1f6903496df2d7c112833903792da60d181a103a2400a5b2c1a316be06848018b6516cf07d40e74b65871a2d8e226860096bf067c0d18fca96bb198433384c30d192d6629d86fc8e87000403c80170e6a1d0a5abc9c5146619045144b53899e36625a7c58b041d2d36297853508d52d26260855c95d73694329857695770cc409991a48fdf0eec18a47df84e60cbc18945eb834615b40e981f5207246645758c708ae308dc14e83390fbe2d242068001034615b42e585d10ae2167c1f9903520860fb43f790e510922db455d85eb2066410437083b50cbd2d2658481f503711f7e26687df03712cc60d18d4a965b066c0cc81f300492c2e186813c9613110c1388600960f11243004aff889a17f21f8c59b09d20fc2577c3a321f9298601a80a915fe018451bc33b2349288e666865322c1265632c8ccc90af130c34545518a96153c2a886950692346a429c0c3094a1834233484785da1f7a40dc3430592466a406d1850431201e28a80450b5a055c3b986ce8f3b0b5430b86728ef7098c2f947638a6e0d8c32e86fa8e231344177810a8e1f130426780f28e1b468436f470b87a6042a336c4ad076d15ae268868c8acf01940308275017901460288ca68ac70144655430980a20c222aec0510f3911860288460885f01448c843f580a2206a1cfc05123450c56028856a862701441cf42a786260e0418a42a5854e0e2c152439b951e2d021cbc11315c90e46014872087132e645cd869317290c468968860825b1ef4142408b8b02311c2d9408983e6073a03ec1d303750146045842f1aba01f41cd83910e1e01440d28009132a08b4403806510a60fd44b240518e1e2bbc21780511aba01f42ae839b072e0e441c4800d0ace00d401c82310cda0fe409683bf011213ec65284e5062102260288563072e128c8db8089021603c2336c05115de00342b380390cda15dc1cd839100fa00d41188847085e1c3c38591b717a2022435a88571a111c2e577800d0ace00e41cd839100fa00d4118842f0e1e29846ae466d8e1a1c2c2ae8391071228da2b3c5671a8619b22b3c0510ace157421591b707121c34385839114451c3e028856700fa0ef42058aef085e1c44386839b072e20343b1870f006a06940d3877b132a081c403805f18ea2bee4ab89530b5224f2406ccc71aba10bc4068d7495df1c34385855d07220e2406180c114452bb61aa86ee95d7212c41e480d88322032574c52b06aa1f72569c82f105631c255fc2ab090a300255ad1750ddd2a6e5748b2f02222fba530c55d09f62984188466f818a13dc09f466d8ace15742158cc7085e3574336866e90af1c443868a9b156a215c5f84ab58e221c3457685a9166204445754a9b96d22afc0888b0894c3358c2728d08947f2a6c5858117160d28de3078a23861613ec35d49958e1a1c2c2b985750d6d201e386870b07220e242b985750d7204cc18547bf821a46923cac5730aea1adc09c86b88ec701f42b390ef0815022e0458d868e1f01f487781a517c118ee0ab81550e5a1dda045c051077a022a22fc19f21e90c46388870d06222dbc5bb85a716e90c4610887110e1a436c530421b97da21d204ec1a10f29022e03e8d6f013a201c045409d80a2022c3b18d6b1aba166c1d1870f0e1a1b146bf866b146e20bc88a882b1072160c67b81d3051206ec03e870f0e1a0e6c1c8822d1a4a06ac5be408b9ad601f46b7868f0aba13e46ae859b00a21c3c386870b1ac6138c04e845f16c6022c36285a70b5235ec10d83bf074e18ec6348a6d16f1022e0288d5d0e1a288c188846d19a20e8c87087f1222a44a404583e88cb705243aa80d686230e8c89541f787e2022e20687bf076d014651f81bf07360e2412580510aba07dc1888ac5147e46f42b38d75084a022c32d405183ee))))) (q (q (q (ReplayFast.packedGroup 6 0x29940ca8b2503160e641c3824b049e01a45c68bd503922d4400882d7014a2e3e3968724971b0b3462d8174971706540cb869b0d2a0e6a5c4c195032e1a4c1cbc39716552e1e2458c6e8d47166401982ff09d20fc437186a2970b2d7c3f58b6c9707131c18a4b7f831e064c0c6801f149d2df63b5812096f70b9c5bcc4cb02152dde5bb8c7d03b631da5bbc1d903ca34fa5bac05d02c52dce174862f0d192dc613a80be96df00bc0024b6989020c525afc1a1000928ce2cc803114652d6e22083b696af0cd414f4b49867a09ac1154b0b8c16167c3604ac58b3e181c36986be9523110c3004a5f822e0a12519c3a3083243f2514c22f12c927f629f86fa93f31d6c3c64911874a44aa45cc347060a31640b940038abe22e422984fb1222000c01381970336017c0308409071e0e64562822c93d30bcc4ac49c5842a06ba4c2c395032a0e1c0cc80ef152203c24bac975005200bc6494975991a00ac65d494985e60a12439c59710e524ce0ca819901820b0c07749119ab200c466148cd851e442245cc195032e0e3c1c3802711723584062866f1615230e1478284911306540cc80c3111122e66ac80331a0d212e33c86348007327c0168d5880030004001859b14bd21163eb812e907b14ac1aa81728fdf0cac366408b85ca022a3b3c22703791d0e273845a846700e40bb80c102c604f2117c22f071a08ca397c2dd037517b601284c1089e0c522b3c269087a17d2141c2db097a040c39780a484831304257422580d60d440ba422385be09b40e4820c843f0b6c339421d844a087c18941b7843a088c1894079930a01e40e68b5f1a160a0a03cc567130a01e459881a3207a06dc12081d1056a0edc4ba85eb86c614dc2d8c65d0dfd0ad621084230fdd09060db8241130906de0d18b5f130a07cc71f81ef1da606dc74280b701320ad20dbcb5f0ace06dc11384090b6206f42e883a90b3e15b619c8766856b068c769903d16be01e44c28567206a10640f98e3f03a6230c3a188b90772176c215853b119906de0d181b72069090612382b4836f074c4c2807903462d7c0f98e3f207a07d481c903b18e220fc39e8017012e159c2f783b9036e090474283f9081627a2120cb5f130a00d42f68241044606f419b805e836f074c4c2807903462d7c0f98e3f207a07d481c903b18e220fc39e8017107a212c2b385ef077215b47698419036e466421582370bd517b601a8247011e0d840e845b196be159c11384090b99159e4c28b5f0ace07bc0fa8b628acf26140e68271050726140e681cf06be2d7c0d187ed050606ea044c27116c501e65af89850b6201e40448247168d02260448b5f0b6226140f985e70ace073a044cb5f130a16c403c85ed011209145a3408996be26142d881f300f2022412381cc81132d7c4c285b103e601e40d1915f011208c40548a0f004917b65af89850bce16c64c2807916be2cc42d881f519be091c12285ed0b1a271449945ed930a2d7c2d88cdf046e068c81e90330ada17b481a841316b62db22d8c5b1122226145af8b63070a0e340f782710ace072a2d8c911034640f44c29033108a40d420989490b6207424a4cb7516d9211603c898516be2cc41238245056a2114499c7ed062521164c28079048e0ad40d19039108a40f48198b5f206a104c4fc89490af627f417481ba9223068c422903d206606dc2099034856b261412081c90569211620681a3207a26148198b5f0ada21142f6844316da1f9442585e9046e337c60d8600908b10340d1903316da1f943f88b5f081a261403c8b31108a0ea422084c707b207d466f858d0376091c4e280510371211600081a30ada2dc22d8c985057e159e5af81a3048206e40dd821f05070b748af4241930a2d7c0d181ef03e2457a11dc0c5206d02e639a801681170b740e74079834640cc4c28b5f050601e4227887f00fe02e203ccb3116be26142b3809703463b4c81e841b00022db43f087e50e6a208c422874700f208ec120808b044e01fc0dc8e3f03a6005a2b3c1f5145206e410e81e9889e02f2045c1a320762d7c81e8d4d1a92067c0d0856d207217bc638808b0afa074c1f982d90372084410e8057009e16c430189110656113c09785670f3e003c0f44283834626145af82831c7e01fc0d18ed3206640f420d8985050638fc5af8b4916da1f944258b31145240e42b68227043a40ec30181b70bde46644618441046e10b42f5c53d12650a0e5a481a320662d5c11b81a31da640f420d898516be00045b687e10fca1cd43a3807b0506089c10e903b049e17ac519428396be26141418985039e0ad40b281d3003203e4077800701822d968d2805e96af068c7699033207a106c4c28b5f16ae40e45b687e110462d940e981ef03e231c42c0903b0bda2dd48af8b67857e07425b2c1cd130906de0d19039207a40ec57f81b696af2d7c66f89849693068c7699033207a106c4c28b5f00023a145b687e50e8e2d2471f8099117201e4220842d046e156466f83d896932d7c4c281f3004a06ec03f82e7039a2cc45af898503e60144519c35f039d28a60f98cdf037601fc50ac1cf06be0b740284a0f85c2073a501ca03141e106420d908a941f424420a908c931f0da429f8188836f17bc4fc4089836e0b740444933931e01ac4994a039dda3b9c2098ee8938b07d417181ce930b068c0d0900292eb) (ReplayFast.packedGroup 6 0x65c0cd8a65032a2c941c48565176217c416b82cd05a62d445ea8bc517222edc60280e9087a14ac4238199151a065c56f8195164a062c309862f0c5a2ff4547850f09761f12386c29913aa06545928389032e0e3c381870518da03a454786a70e1917c614c8bb3176217c40cc8a8d032e2b7c0cd8a65032a2c941c48565072a062c1c7839906fe466c09783fd2232475c3cf8bad16a200444218bfd167e1b7c3468a8f0af2161428a874f03da30140d4843d0b52029c5b5803d04692eb614c8bb3176217c41c48bac97670654592819706aa0d340748bb717a92ec60cb829915be0654592838f06460cac5e28bbb151d2eb60cc8a8d032e2b7c0ca8b250aca062c1bf919b2232475c4238b3f17fa12ec0648100967f184c3158a8f0a2a1b322f8c19b14ca09941348b511722301214cc389033606540c581970d220a64088831d14b617c42a2854f0a9612ec25b84bd16722cec59f87a115f203a458d8b4f178209941348b0517622cf25a7c565032a0b5c1698b05162a18bc4234b1b8aca0e540ca88a111261bb431e86890c2618ac5d94af98abe0e1c408c6550dfd1e860ca819706860d2458c8bb701d117c60ca82990222066c52d831d0d220e540c58197071e2044582801104ca0b5c57c80e917522cf4384843d108a0d0c58c8bb7167e15ec3d087c7014e031c3a68b1523121e7c33b85f10c262c6a3d0c2d704ca00440ca8197071e0e6401e803f029628fc08282350eca06a43d085f0908b0b5c132801106fe21141fe8bac95f31a4416b819b032a044452d826500220c740c5856907321c0c1a4884506fe052c1fe80a7087a2be2408c195053204440cd8a5b0d220e240c58197071e2d3c408836d059a0b6c1698b19167e2c545c88b3d087a2edc07486e70c7a196459d85230dda227c4138a5d177718b436f46e7832a065c0888bb701d2066c52d843d063a15941ca818b0ea61a2c6668a5d16821aec2bc86131bc21b34447889117da209c3738566976f157c1c386570dfd204614c8111032a20441a28343161e2c645dac1c907320e1c1254af7973e1b7a408c2990222066c0ca8a5b0ad20e64408826915f1204614c8111169e065418e83890aca062c5e0889315ee2c544088b3f108e184c3168a5d17671b345a04811853204440ca8af7162a1a440c58b4f063a2ec459e8bc11022224c1c78bb30dbe184c3188b390a1e11ee064847a97670a6418e8111071206540cb838f073229745a0874f0d9a185c2d48b15151228fa5d8c569073216248ce4baf820a2eb60a580a6969f06543848707167a2e4459f4af7832a0a64088856907322bdc3848af98bfe2cf257bc2990d22031c18e818b025e1f063eb81008ebf0e9c59c42998d220e540cd81950316065c1c78399155a294c1a3875f15f21b7c3098af70c5a18ac5688af306320b4c06584bb18c6211455c8b9115ea09a409787d70f82041414c800f03522d3a422c01104ca21140824ba7807a029a57bc197073215a43af8af90d222bdc16d84bd174e467457a8bab9ae6359c2f78d6c974f065c57b8707071e1b7c3098195155a0d1c0cd8a53031615a41cc85790cee17fc43c8af504d22f0418d831915822b44544858c973f157c1c386a7059e1bfa3afc195032e2ab41a3819b14a61a442b4831f173e2bdc3af8579174e12f416d8705032e0e540c5838f178221e433b86130c2e0a8c568475f85b61c140cb819b14a6062c2b48399233a2bd41348bc106fe0ff488c8893032e0e240ca875f0d961b3c30a851115e62e961d38a9a8ebf065c1cc8569233a2bd4449819b14a610f425e82db0e0a243c0ca8aad07122cc40c585a70b4a2a6c5d286cd0aae185430b8169106e0554080875f22392e960cb850d17492ea62b483990bfd2e9e1308269158233b457a4ba5874e2bca5cfc31f0e0a1b0c0ca8197155a0d1c0cd8a530d220e242b28395031615a41cc8b9d0d7603a46eb8b9f233a1a2c3468dcd15ea18f430985ef04d21bac44c88a123ae2f0436682d30a1a2b445d0c62f15e52e7e1c481970336294c1e98c890022162c55c4b9d8abe0e1c37f81950332195c32a80f497371f4c8e082b69733207c5cbc81309192e562af83870df92e4e0cd819514ae09a45934ae3832a065c594811315c50e5e0ca8197072d29c60ca8197033229c40898a7e87131a3c2af83870dfa0e22541c15502960402536caf702222cfa52ec1110a2a2d02348c195032e0664541811114e90eb638382db097a297433a4389871e1a3c36e819b032a065c2b480e917162e245328389075a09841348a6d19da30121d6c19715be0e3c34786dd181214541958195164a14ac1aa8703031615a41cc8b9306fe2f0445088790de218f45ca8c05233a15e41d68585180d0eb60cb8adf071e1a3c36e8c090a2a1a440ca8b250a560664546819b14ca275c3818b31031618fc25e8bff104e19dc21b86c5075a2fd41da8d9c972b062c5e0885b03322a340cd8a650aca0e5421e85670fba15e425e868b180d2e4e0ca8b250a560d540cc8a8d033629943818565072a062c16b82cd05b60b4c5a88bd5180e2f145c88c05087a162c3458b730c7a19645fe86f117fe12cc5fb4b918ad20e642c3919c87130e3c34786dd032a065c0748b8b17122b7c604832b164a14ac1aa819b14ca1c0c2b483990bfe30142ed8269087a0e240cc8a8d0336)) (q (ReplayFast.packedGroup 6 0x6540cb8bd5162e044c56a472385221c8c22b470d904a1882372c48b18791a9e2cf86a48c4b1f3c44945a5881a2bba26fc60d094211aa23dc2690be50e26134843d11150a6633c858c800300044344235846a1a5c34a8b42846b28c459241eb832a065c0a08d0682d706540cb81411a0e08d40cb816b03d604740cd8195022e293c5d48aaf087a09a4384819914de0e241c782990dbe2acc283831f08f603a435d83491bae169c55284df097615461d38aa889bf06540cc819714de15940c587d90fba45d416682db0dda2a84558863d199911ee0cb816b03d604740ca811708f62a7c1c786df15660c7c28382350336293c5d48aaf087a09a4384819914de0e240c58569073213743ed882123ae1cb436785a70b522a9451f840b045a00f40da80a700222a6223dc1eb032a05ac08e8117032e0e3c36f8ab3063e141c11a819b149e2ea4557843d04d21c240cc8a6f0abe062c1c382d308f61bfc31e84dd103e1f748c483430f3a2a845db8ab089bb065c0ca819914de12dc25e8aab15f22ac223dc16b03d604740ca8199032e045c53782d3071e1b7c559831f0a0e08d40cd8a4f17522abc21e82690e1223d408f83891662062c07486bb0692375c6ed8ddf06fe1f742d285a70bb2186c3e884b7177220c42754299846a065c0b581eb023a066c0ca8117149e2ea4557843d04d21c240cc8a6f0712062c30982991566141c18f86cd1122209c25d84b7097a2aa45558ab10c5e2be454f80e905a6154214cc613046a065c0b581eb023a066c0ca8117149e2ea4557843d0e120664537818b053218b43188ab115520b6c25e8503103e462433b857917550a661c78235032e05ac0f5811d0336065408b8a4f17522abc1348709033229bc1c4818b0ad20e641c38a9f06320b4c14c80e906920dfc5e083fd11421bbc2ed8a9d049e01a40aa803d081608c45528043147d0a660cb8195071e1b7430388f30d4e15da11ac16b03d604740cb8195022e157c1c385190a3a137c26e851b155603a411a8aa683d7066c0ca856907320a6452b81eb087a17fc59341eb8ad20e642ff816b14e207ac57184bd031606540cb82991546142423d862501d214744138859022a066c52b892716622c9c39086e50ba6159a372c19503360a6452b816b14e2065c55181eb15c612f423d850903161894074851d164e209c08a892707122cc41c786e50dba24542c790f48dcb06540cb80e9072e1aec37285ef1bb518960b58a7103d62b8c25e82db08f606540cb829915460454284892707122cc42af818b071e15a41cc83870c4a209c43b88910bfe1bfc593863d0ce6184c36f83970e9e169487a46c78ed2299c5d7462582d6065414c851909be137428d8b23163e157c1c382358dfe157c2b48425094236a20f5c47b032a0a640b581970c4a07ac11a85190a3a2c8c57c80e888f7065414c89250712065c1c787030e0a31b40748af7165507ae0ca8299032e2a8c0b58a710aca0e5425d84b716422c8c57c80e908f62e4c36381eb0d161a345b986590c562c4458b8397064a031c169834f10b907ae23d8b93032a2c9c312819b14ae0e641c385790b162c0c00882d7014e1d341fe879f10b207ac2fa81bf0bb6092c58646c7832a066c52b8197154601041d38b1c88f715a41cc847a8c4b06540cd8a570ad20e6421e8624846b05ac0ca819705322a8c284818b0ad20e6441387db11221e8c8a89183046a1896593847b8b0a467211ac16b032a065c14c8aa30a12066c52b8a71071215941ca838f04d211ec30986df0d1a0e5c2bc874f0b4e16a458e8a3f046a0e9c5904235832a066c52b819715460e3c1cc80c90c3620a4588803d046a06a40da8b0300220b5c0f6447b832a065c551838f0fde2cac36f862b06df11ec590429982d629c40cd81950316065c1c781130a3e29441b780e90e062ea4570843d05321b7c309862515c618ac3168add159a140c25d80cb0fb633bc8c184e508f118960cb816b02262ea4570851f032a0dbc0748703071e0a6436f861314e20b6c25e8bab0336065c5288ae1087a062c2bc867710ee209c1d6c5050a062b6c1d38adc8533066c0cb816b022629445d48ae1087a09a40ca836f01d21c0c14c851f14e20e240c583970d76141c6eb8ddb0bde37341d68ae305b612f43ee88270d8e21dc33b43ad8336065c52883d3191200442c58ab686df065c0b581130ad20e641b785ff15c10dbe0b581130abe065c1c386ff0dfa18f45ce8ae3075a141c57286a706dd0eb60b58a71097a0b6c0cd81970226294421e82690e120a6428f818b071e0e641d687dd104e15ec43b8ab70ce6184c36f839715860c945448acc86df065c47f838f0a0e140c5728add0c4a1b7a14cc19b032e05ac0898a5114e206541b7835502ce0d441a680e9158e2b545d48bb715c22b8c21e828300222ed455b416b853215a41cc816b0bfe30122f8c52b15d905ae0cc8299151a17c460384bd05b61c340cb8adf033629940ca8b2503160e3c1cc8269087a052c54786dd0dbe05ac0a78323064e05340a88bc516d61f1c0088a8916a105ae4ea8195164a065c1aa8b9f01d1053e0b5843d04d21f741bf814f223204020b5c26902d5052e13484bd05b60cac0a5816b82d605a41bf83fd22322a0a0a5c32b0a2a10f413484bd05b61f742ab816714ce05540a581348be31c3414c8199151a) (q (ReplayFast.packedGroup 6 0x1a40a6437b8336065452d843d07320e1c2fb857b160a0de60e4824a846b10f401f82190f5a46141fe8851014e17dc00780110af2088c58241ad832a066c52d81970b82170c59780670082327a0acc19b032a07ac043811114b605ac0cb87090e0a222c5a085c10b862cbc033804118c1053e0cd819503d6021c0888a5b02d6157c0cb838704c209a451f888b0b72170c0a786fd0dfe054e30586be829f066c0ca81eb010e044452d8269111605ac0cb8261147e170c1cd86bb046a360a087c19503d6021c088831d0d22062c0cb838f021e15142a584b7097612f459d8b390f3e2be45a780e917822c6c3478b8b0c561b6a087c19503d6021c088869102d6168c0cb810f059a0b6c1698b190f3e2c545db80e902960e6c52e8b8b0e9e22444439175029e148c59d865910521b9c445414f833606540f580870222296c0c58827087a1bb4445863d1051052e0b58565071e1d4c3168b0b0db5043e0cd819503d6021c0888a5b063a1a440c581970e4a466c5f6810f108a052c0a787dd0a26143c3af8a9a829f07ac0438111032a2c140b585a30ad20e640a785f3111605462c48600829f01a40ca81eb010e04442af8569083a05362158b368297062c043831d2336043c5e088930e4a1cb40cd819503d6044452d816b0b46157c0cb838702a6028c2a1803f008228fc54d85c707361b3c34786fd0469043e0cd819503d6021c0888a5b063a05ac2d18197087610f454d888b0b8a28fc01f880c810f07ac0b5819b032a062c0cb8569073206645928a8d14ca043c0a6808702a21e7c38384bd02962b145ca80e906aa053c0ac8c0482a71c943ee872d02a6028a0a5c199151a05443cf84bd0e0e021c087819b14ca065459289d503d605ac0c58197071e06b4602814b029e30241aa86db06e71a9c07441ad832a2c944ea81eb02d6157c0cb8387035a0d5407482178dfa1cac37f41ad83322a340a8879f097a021c0a6810f033629940b5818b0ad20e640acc1590af218020acc7070b46217c33b8c0910f2170c5e0826116d50546043814d021e066c53281eb02d6168c2b2839503162ecc0a88c6b0d1a15e43d48585180905460f58bb3010e0534087819b14ca06645468195164a05ac2d1818b032e2b145ca80e90e061f446028269029e2f042a584bb11262ff4368862b1811021e0a6810f033629940cc8a8d032a2c940f5816b0b46062c0cb837b059a0b6c16987690f3e2f145db80e90a560544316862f07362ff428a84bb01921b440438891007e01044138b6b153610f42e28c0482a3066454682db0f3e0b343b482d716a20de44ea816b0aca0e541c7881d1446301436d8159073505360cc8a8d13aa05ac2b2838f0c26054460486db029a0b3416d876914461e7a0a6c16b071e184c0a88c090db6167c0cc8a8d13aa15940a680c917fa120c3078576829b066c532814d16d609840878199151a07ac0c581ad0a9e152c25e839d0f3e1ccc5d9837e835b07ac0ca8197035a144c2878a9b074e2ff20d6c19b14ca0664546814d16d60e743e0877482a306b43cf861517fa0e9c0a841ad8c26066c532814d16d609840ac8c050aca0e540d641518c26066c532814d16d609840ac8c050aca0e545f781510f3e06b62c2868c82a3066c532843b029a2dac01f82610c260e541c78617178a0aa40d49180829b184c0cd8a650aca0e541c7815107360534132826916a2301440e879f0c2e473c5e2414d82a20e6c0cd8a65032a2c940b5855f0ad2056460285c517de10ec02081ad0e5a028c034806d029906b60cd8a6502d605441cd8159180a17145f7804103322a341ca838f0eee085c5e282a9044e327a0acc705033629940cc8a8d032a2c940f5816b0b4615941ca818b029610f43cf868d176615e45ef885910b60ff442e884716a10546087819b14ca0664546816b0b86171c6028bef0082144c0a8877702b206b40638bc4835b0e541c782a282a3066c532843d04d205ac2d1855f0ad21cb43fd8bed02aa0ffc2f98069083205362158bf4821f07ac0ca8b25021e066c5328199151a05ac1b98375064e0544191814d06562dac5e28c090b8630143138011035a2d443098bd68c4f066c532843d03322a340b585a30aca029c3e383fd097612f442c8bfd0f3e17dc2bc8b72835b2dac0b585bd178a066c5328199151a27544eb8b3100222d4439081b50f1e06b42bb86271a5904ee368843b02751ea6134843d0f512a3e2e08b8890fb10f443e8bde951310ec02087db0ff20ffa365c19503d605ac56286cb1506044c538862b164203245444a8383d61b2c538816b158a184c2d18195032e2e540748a830c5618b456e8acd01962a2668084e919dd2a0e0ca819715460d5428f819b14a215941ca83971712141c3648887111e45d45f686ed0c7a1a2c2bc8bdf1463161457046cb82d62b1430981eb0b4615941ca819b032a065c08b811d149e2e54074869b0a3a0d245188ab3063e1b2c443888f22ea2fb4376863d0d1615e45ef8a6d8b0a2aba518c1950332065c537862b0c5a2aa454f891581963402445c195032e2bd40888b3c8fa31f44414485d80220b5c0538151178120a62b283950b0a1a2a3e8c569073219e4300479f83d61e7c603439b83d606540cb839a8f9f0d2437647c58aca0e541c780c9018e0a8c2418bc28f47446c0e2479f832a065c536476983d6) (ReplayFast.packedGroup 6 0x5ac0cd8195032e295c55180ff01d207b40b4843b087a2c7459385c50b8228fc35d803f081232d207fc195020a2c0c0cd8a57009a021c0f5816b0abe0e1c07f843b087a2c7459386ff0dfa16dc2e0815281ff29c40ca819b14ae004413281971546142449282db097a1c1c2d1818b071e1b1c449855709c203fa082c195124a066c52b81eb02d6065c08c8b9304c228fc2e28b1d087604140f64119810e06540cb8aa30a12066c52b804d03d629c416d84bd0e0e05ac2d1818b029e03a428e811902d207b421d843d086e2c745938b1f0b8a17045848a3f072e2c3419386cf06a634620f6c1eb010e06540cb80e902d214745518509009a29c425e870702d6168c0c5838f104e22443a783970db6167c360860f0f8a04d20b4c38f0d1e1b6c5c44119832a066c52b818b0af2162408c41598d8e155a0a7c195124a04140b5411990fa2c9a082c55f070e085a07fc74f072e1a9c36d404d810e07ac2b28195009a044c08b8b2901fe211c07f808703d601340898195022e2ca42b48399020a2e4c2c38600820b184c02681eb010e045c089819516521b2c1cb832b0a1205ac2d186d1111e2fb44439175032e2b145ca80e91712147407f819b14ae15941ca811906da1bb431e868b0af2161c08285f7164d0466309804d03d6021c08b8113032a2ca43658397065614240b585a30da2224c0cb8ac5172a03a438180ff03162f0408c834f0ed10466381819503160e641c38bc106a60de458640ff810e07ac0268113032a045c594819914fe066c52b850902d6168c0cb8b03002203fc3098ac5172a1b2c074839717120cac368888d0fae210c590862f1622031c68040ff83d6021c0268117033206540898a7f0336295c0088265165224940b585a30aca0e540cb86890d1a041407f80a7007e010451f8b1d0b7e15dc329865101e903fe0ca819b14ae0e542b2868d020a15e413283fd10b217dc07f4105887a03fe2c28b26809b021c0f5816b0b4615941ca819b032e053c541868d02d201345388a5101fe041421e8a30820b066c0cb8a51156e00441328105014903fe0cd819714a22adc008826505ae065455183950aca1a342bc85a303160e3c0b3858515c21c245ef87a910b2216c88c8ad901fe07b40d4829505522b32082c19b032e294455b8265072a1594346857907fa21642fb8a30809b0e542b2808715061a342bc81190c7a07ac0ca8197023a056454c8a6d032a06640cb81eb010e0474537819b149e004413282d711ea047c0b585a31662062c384843d17be213c42c885b22ea0ff456c80a703da44e438c875b0e82013426e80e90d361f3a026d11905ae209c08285050a0644740d5804c82d307ac043814f0aca2a0c4234159810e07ac0ca81970a3a14640748af91555053e0ca819715c604745584119810e15941ca8a830d11021e043811903d6065c56f819b14a609a40a7888a82a305a460f8102829f065c0cd8a5304ca2ae40a6c5690732054208cc195032e021c08c8069155a066c529806b15920e641c3824e829707241284119832e021c56f81eb032a2ab408c890f1662052c3478b9501d21a6487a414b832e021c56f81eb032a2ab408c819914ea066c529890f1662052c0088ab90e421e3c0a6831b06322b040d78ad1036a348a0a6c199032e021c53a814d0336294c0a580111572053c3cf82db0e0e2b7c0f58195155a2cc408c890f0e420d1c486816b03160dfc3e9812f0f0645d48c481590b3e1a940cb808715be0654556834703d603a40d6c52b02e905660cc8197010e29d455c814f0f3e0b6c25e883f15be06545568347121e07ac598838f0db6184c5ca867701d214ac37785d30b01053e0cc8197010e29d40b58565108e2b14316862b15a22454579414b829a053c0cb808715be065455683470336294c0b58565072a062c05283fd029606b43cf868902b21d4c5628ad118da0c641bf41ad832e066c0438a53029e06641418a748297065c0cd808714a6053c05283fd033229d40a582830f3d052e0a68197010e2b7c0ca8aad068e24340b5818b02b208d41bf831b06322b0456885bd035a052a11ac197010e24340f5816b032a1c0c1b98c6c82b306640cb808714ea0b341698ad715a22edc0a5414d832e021c1cd814d0a1a2bcc0ca81eb0a222e920a6c39b02b21a3c2af8387032a065c0f5839b010e053456f41ad8c9e15da0acc197010e2b7c18f8705029e06545568347033229d40f5816b0b4615941ca818b0d9e221c448889322ea2f0416682db05a62b5c3cf8ad1176e03a429586ed104e18f425d8ba10d11053e0cb808715be06545568347033229d40cd8a53121a07ac0b585a30aca062c2a9854d087610f454d888b0b8a16dc2e0839b1586053c367889317820b5c16682db15722b5c3cf858715d5053e0f5855f032a065c1c3868f029b1a54087c6fd01d1021e0f5816b0b46065404386910222053c0ac810f06da0bf43d0879f097a05341cd8a5d0e9e22343eb810303d6021c08881950336296c348814f02b2043c0b585a305fa053452e839b0e9e223c5f68345161e0d0c58c800f00222c1411185790b122f7c445414d83d6021c3488111029e056408787a10f3e12f40ca8197068a2c3c1a18b190336296c18e816b0b46157c0c58569035a222c21e8235147e171c59780410a260dec42c83fd0ffa209c05183ff082e)))) (q (q (ReplayFast.packedGroup 6 0x3b5a35ac337066a1ad41c68337066a02f402f470b865a0a82373ced70d97165476e43fd831a0ff2364c8350f151b1e89284568d771fac1d846b580ca112c02f46a786ae0c4a352c33123491a7e2488699898e119a107c1d104da083a348ced70ca7166476f4651a2b60c2c1ac81d08c9f3adc75c84131d6918a676b8ed50c4f104c76f45f79dda0a4478545b98b723ac41478eee8bbf28ec3c645c586ce1bf2114c22904420c4a2dfc8390c3d16f63c887bd0aa116e614882971d5116de14885508ad713941f745538f1e1eec2a8c1b103a6345c867454f89160eb22a6c78f0361152e334861e8a8b00cc002447b88f630fa28ec29119f1142639a87e1076113ae27280330e35138614881b089bb0bf441b44d98b363b9223dc8390f1910ae271859b122110761388248882f084403243fd8e062ba21f8c19117190ed60d18a44875b0e945dc439b83261ea21cbc1a30e390e260188c1886f7067c887437589961c2a1b9c59115a50dbe0d18b6e86db0c6440d434f833e2d82193c19f0e4104d63838134823f09a408f40ff84ba03fa17ec3a116bd0ace16f872e8553069451442518652201a11ac7050ef1088e219869e80cf12f4033421f887a11ea105c5150fdd082610583930411085e25e821e83db030c86e41eb80660fc20b5c5150e9d05a619d8b7482cf0da44fe4159899a211a0a9c2ef0ad505462618994829f0d744cc414d99c2122c619414b85220a3c758413b883608fc5a5411f887a028c26d847a823311dc488411585860742087c26b0491041611381b881ff17742fa40e984da0d7c0a540a187260e3414f40878d6a0c32033c2db0ce901362af8195032e0e1c0b581eb009a03a403386fd0dfe167c0a94067832a065c0f5804d01d2021c033811d022e05ac47986a71729013602681eb010e019c08b81950332065c08e8a6f05b612f40cd8a4f0e0e05ac2d1818b0d3614741a480a11566141c18f86cf1122224c4138bc1087610f41308aa5155e171451f40a180ce021c0f58117032a065c08e80a10a0a140c2a88aa4814305ac0f5808700ce045c08e80a10692147434d804d032a06640cb8a6f097a23d408f87071662062c3ec9175102a1bbc376863d0c7e2aac07f845309d6166487a40ff832a065c47a8b310aca157c25783b5154e177c87a40a1832e066c0ca8a4f087610f455285c1155d019e0438195032e07ac0b580ff158a02840898925172a03a428e819b14ae1424309804d14e212f438385a3031604141f9843b00822a2441384e909ca224465a8dc30d92019c30483970b7a15da082c08703d602840898195032e05ac07f8ac5124a2e54074851d0336295c08a85090c26013453882db097a1c1c2d18b1d020a043c2e285b7147e0c9c01f8bc7018e2c443d285770c522c82087c1950336295c0c58b27172610f40ac4105832a2c74493819b14ae12f459880110e42043c43783a723060dba050c087032e0eb404381eb032a065c5518b3103362944538810502362404390801102d603fc5628b9501d20d5428f8613009a0b6c25e87070b46062c050810f10ee21e44138bc1087610f456d8ae10b8a1704561410f907e0b6c25e87071662062c33b85810ba60e22050c197033629440f5808714e204140088ab7032a2a8c0b580ff158a2e5407483550a3e013425e87070b46062c134826104b602845708abd158e1f6441385890b86470444883971076059a082c195032e07ac0b580ff158a2e5407480871546147c0cd8a510c26013453882db097a1c1c2d1818b021e0534570810506ea098455e85c50b862b6c09d8396820b065c0c58a71033629440ca8aa30a3e05345708355023210ec0828a8f15b50536134843d0231043e0f5816b01fe2b1404384d91b0503fe02681eb010e29c416d84bd0e0e05ac0cd818b032e03fc28f811314a2043c5708269087a053c55e814d0232141c28283970b8e2b6a0a6c197010e07ac07f8113029e2af40cd8a51021e2b8421e89010a3e046c0268a71097a1c1c0b585a31662062c0a683970b8e2b6c28288210ff60fec1f090f4829b021c0f580ff0226065c538819b14a2004455b800f029e2af40878ae1087a09a428f804d05b612f4383816b0b460e540c583990a0e21f42ab814d0af22f041078325036a2b320a7c1eb010e053c07f8113032e0eb20a7c19b032e021c0f580ff022629440878ae1087a09a4480851f0236013453882db097a1c1c0b585a31662062c0a7838910fa1f642ab8827156e15e48e08a67029a0dfc190815102ce2b1c2eb90f482a305440524167832e021c0f581131202046c0268a7105b62cc41ca8399001e08341118721037e1da43dd82850565053602681eb010e29c425e819b032e03fc0898a51021e2b8421e87070a3e062c2ab8a6702d6168c43e857905b6053c55b826902ce0d441a680a5158e1da40078222821f021c0f580ff0226065c087814d156d043e0b581eb010e044c0b4819b032e294428f804d14e20b6c25e87070abe06540c58387029e10ec56d85c1072e07b43478693021d07b60898197033629440c58a710a3e05a40a7843b15b617041cb85c5158600442d186cf111a1f5c0814169832e141c28283970b822b6a0a7c01104ca04660a8855714ce0292082c19b032e29442d1818b0a9a10ec56d85c50b822b0c1cb8bc111261b3a07fc1eb010e) (ReplayFast.packedGroup 6 0x20240a382f30d411c7e0d39003001215cc6998461200e0e8c22384c1062a14e429b848507e61c8c0d28fbf0aea002c0ce86d30d82403420582f30b2a2e2c7b7813f00b23cbc048828f1d920a14018871e9717225c8ac856a8e47069c8088b8b20121c8c23b8f2e971314dc360478785e615d40d385730d862e32391c1a71a661e1c5c483a91192400c5c59009090a40440d28fbf0aea15cc22b8723140e202c36187bd17ca0bcc5c6c6970d7e40525c4c1a7171640243c3848508da0e9c22b8b8910012e2e0d38787200606947df9011052234cc2ba800b170a0e9c22e8461054a2e2a5c2c3a9119211a23c3c1a7200606947df9011052215d4005878708ce40241528f2f08ee269a3c3c4c708da1e1c0d381a51f7e404480182911a6615d40ce8315171a0f4c1df900b200a0e845c982ab170a1ed48828825222a187c61f86692026197c3798ade9727069c6998787098e0c542ba800b01ee14cc2358142972314c42354b8d874e069c80181a51f7e40441488b890f6a2e14155800b034e03dc079853d0a662dec5c5c9a51356268c1ed9006971311b40d381a51f7e404480182910ae6444441281b30c42084436185cf201a16b415289a2970b069c80181a5189a3efa1f3c3e507cd2dd6209900e882f06cc20b8e808f0f069c80181a51f7e40441488009088e113c80383a316ea40342ca8787042208540318e8096eb069c2b98447200e113480885cd04220e8c0d381a51f7e400c148878716e716648074b6f827a14cc0a24b6b834e00325b0c2150365266611f903c833f067c4cc43f1869a0fc2536c3a314d928a61d18a2896ab0e843904545874615121cbc3a5072d0e6e384839a969f0e845c24b4b834e45a251dca5d14752d1e46483a8834306845f54a318b2a28c23afc0310ebd03fe21a80fe968708fc49f4b4185ce0a8259fc28f1e792bde0de8af703712cf6303859f14c52cee197830a96731b4c35b4b37889a33b2425c60510952cd63699170966303047cf4b2fa3322d545b64b2b81f203d23f3c7e70fd64414393c72719c92ca67a085911e7d2c9e80e859920352c963e4830480fb01f41434b23831e2c8a03ec289050201f2591c19101a11b1e24586c7222d2c860608f7c963f06ec0de81f1036d2c7613d85fe963703047894b19806613941cb4b1797b205d2550c6050cf218ca440d10511020a1455086a0962b13948304b11a0a6166c8224b0f8da61722569cad30b363ee2586c5990b36428a535c4e514d52c260168e70960b14dc37c4b0389ca202c3fa8cd714d52be62cc903c95ef0a240e98b3495eb16648334aed81823e2a575c2df058904d61b486fe803304d400c4ae98b3e4682554c6d315522b12572c6d30c71071e15881c695c703047c148738b323d02351c6a3182a21ca2d2c56f225a1692570c4fb0099169644b84e50066169256fd0150b2e403a0d1c1a31035210e42190ce95bb00cc0178efa95b741542cd906c8347068c3904ad9a0c2165c82d4ad795ae166c2cc90c895af42ec2cb90b895ab0bfc83e4ad38b32165c7d34ac383462b0a2d2c4850b4a0eda395c00b0e552b360608a529593139481145b38b6606ba563c5370df9177e2ef87fc958716f441b4ac1a0c2181c82e49af935e197a55ec63315730ce414f4ab781823c6a559c0c11edd022e596808a956303047b54aab8c0a2aaa557c0c11f0d2ab6378817511431cc44504aab8cf218da50ac6790cbd022e2f38b4703e601fc0e781bb04d60d7c045831283eb337c0fa81bb142a06e203ec07d03890146045805095531adc553c35d0dfd2a260188ed894a72a2408a8a530cda14f46cd4aa58b2a4182550c6c315412a8e17f8fdc95430a2431c4a9d85263fba529c66d1512023408a4879833e076c52947718ee221e254dc36716b117a620685e89533030c8314a8f8186419a544c2c3095a2a22546c2f3050d2a260e78b5301e92a0e19682a294ff0a4c1da4407880e0c5251dca3b1f4529b62cc883694cf00cc81a4a659462416252ec03320b121f62ca887c94af067c39087ce94a743a44db44218846108418a4a51894e108c1db4a4581be3c3a51fc385045928ee0198f849463166483b4a298b3215ba511c4fb0d7d27f63cd81c493af0bfc82949af8cc60d8c5ac4999842a012a2b5c0330ad5265627d86c0924f11dc22c49158186425a487c2e30d1921660618858920303047c943e787ce43d247ac0c31e7522360608f7e9117030c834457f8e121c1c2bf488787ca116a43ec59120b5187638287070c39217e0c78191019d21768968552901f18941824479901e11e242dc28f1e7121660608f9090a33cd414b903e908f0a5c84f484581823dea421c7550f69152e412854a9077444c1424839851e39ba414c2910aa52086148828f1e85207623b911c8e8b403410a8e8080ef1d1403b481b8f760a123c4c7890ff920362c890f4900f106c7c347fd851e06c23fdc1d90fdf1e240d847d985ba0a7a3e8c3a1135d1f3e14785528f8f030478747c583a6344a3e0c4d317451eb607c80d48f533f8c0ee8fc08d93076c06f45b38d9216ca3d2c2c3039d1e8614783b48f3f07942a6c3270a991de613783128eef412c2c8904c8eeb09d411647698a5e13fa3afc0331d651d4e0ed81d91be51d3e13b827d00c51cce02f8c2700c91cbe19a822c8e3b0ba4346471b89b2)) (q (ReplayFast.packedGroup 6 0x35407c83e9801603ca1f3c19d08da233409684d30e46069c699800b03660f9c299847f1e5e402422c88010eaa035407c80f087cf067439181a71a662da20d9c4bf0a5a0c520cec12d034e34cc0ce83e90a5a0c541e581b283c7100403041b3834e002c2ba8d3307d206cc5c290088367069c0d28fbf201604b41f4852d090a233426987231a6615d422d8801222206cc31b8633067206c40e981e51c5a2e742f641b3919a069c801812d09a60fa4242845b10161ef486782850686200488881a51f7e402c0ce8723082e18b41f382ef0d1618f40d981b10636078a20bc34305e6069c0d28fbf20160fa40ce88cd0e46400c2ba85730c720ba4345863d0caa1ae480a82f70362078e0d38d311a6a06947df81e103c61f4c8e082b887d30fa40d3819d1a66105a1f4c1a72006002c2ba84672012233409684d30a5e14cc1db900507d2404c245865b01ed0fa60d3812d0a5e0edc29985310ab60fa4801800b0aea119c80483a5033a233439180090cbe199c33486790556402c86787b7076a20ac1ec857d003e0244807824d0baa175c4c3465b88b60aac5fc44c393de0aa42d489ea87d3069c0ce8d3307d2105e2ae83a887d304b4005853301e10f9e0ce88cd025a1c8c0d38d330aea18e44d388db1e5e032447e83a9067e058c2ae91a5081213d436e419d8e4615d400581a5033a18cc31b8339053e0b7417384c101e50c8e2608466833b1c8c00581a7098619ec1f4412d834e3cbc0d39003034a3efc2ba8573051e067480a83230eba1eec09689490d8104b6191875b0f1a069c0ce9015034a3efc801828f0cb60f9c2b9812d200e1c8c699841705e633ec56289a3201a0f6c4d281b30a7616ac5b4844d1359105e191875d0f76069c0d28fbf1186400a191c1a7034a3efc801828f07ce11b406b869d10761c8c1f381a7034a3efc801828f029204b419186310366069c0d28fbf001215cc10880650b9e1d12191c1a7033a40540d28fbf20060a3c1918009025a401c39185750c6a268c369900d07f2105a34ec1490cb6002c0d3800905e6045c5c6419d834e06947df9003051e0f9c236819d0eb6441406b86e1050906760d390070b360e8c0ce91148cb70f9c2368723034e400c0d28fbf1e5e0a3c34e901508fe402422c89591002196c5c946e182922e4a34ec72307ce069c0d28fbf20063cbc14789ab08da15cc67d82f312b211fc80443e7825a0ea2191c12d0752069c0968723200606947df862f06461c7c4d143238e4618bc31581a71e5e11b40d390071a66400c0d28fbf0aea002c14789ab13660f6c3c389a50646402427184e5050a1eec3da875d2222035c12881b286471184235412d834e34cc2ba800b033a04b42359009074a0c8c80990070d3a20243708315087e2d6c802848b14260f9c4fa4809834e401c0968575001611ac8048323200600242b980f701e20b84162836306ae051c3608f6f202a139417f89d48dc3069c29e8183076e3b248028415091627d234ec7230016069c1f4800b0e1e1c8c2ba81a50d3a18cc31b82dd15711a76240872287d31a0c26880f301e20d3e1b082c48647069c80381a70e4615d4096834f0cce0aac801800b08d640241d2857306461b0435b86d305e640342ca8b0086471c8c2ba812d069e197c19181a7001611ac8049003034a3efc80a84e3144a18b438f89aa869f0c8c0d38575001604b4235900907e61b841a790071012405434e84e30b36220c87c83e9081a0edc5ba90049013069c69986f30ab91a76271859b0d390d3e2ac812d0aea1c8c33d866306c6069c005846b20120e948018809055623348679105069e1bf2466c1a72006069438f8fbe869f1c8c0d381a51f7e1b4c806834f201d202619181a70aea04b43918d33034a20244ee88cd202a1bcc22383150cf618d433187d9865a1f62404c323144a069c2ba800b025a11ac804857305e61afc5cf4323825a1c8c0d38d33200615d400580090ae60694361832305e61e1c35f901517260bfc34a8f6f144e051c0b3853f10122e8631a8663066e1f62191c6c3034e15d4005812d08d640242b983230d7e27545cfd01509c6401a404c67b0ab90c8e36181a7119a40542ba85730d6e0d7409687230646202416282dd05c618d2404c7230aea002c0d280f701e614fc4048635065a2e76173829e9013069c69984d10ab90c8e36181a7119a40545ce85750ae61adc801800b025a11ac80483f30e4634cc0ce86f3201e2024331867b062a1124225843f16b6401c802859914da28a420987bd21f227dc41889fb120e22ec1428a6b2372141c01683230c75202639181a50aea0af432b88090c692e762ba85730d6e0d7409687230016069c0d283310616049c07880f705c20e7c1628657014218d2466c00b025a002434782a7119a04fc1988b95861a0d5c07b48cd8d1e0a9c0d385750e4634cc2b9835b061a0cb419786390c6a1324466900d0b9611240bd8314919b069c8018575001604b42359009074a06947df819d0b2623347974b93834e400c005800905e60bfc5c6c1451edd2026196829e8e3f0a3c797412d874e069c2b98d33200e111c26083150a6e121439190030aea002c23490090e3e18e435b8289202a138c22d8a27144a202c34a812c8e3f069c0048d33200e111c26083150a7212141f9800b0d861c7c80a84e30b36116c5c588051ede) (q (ReplayFast.packedGroup 6 0x18142b487c1001200dc2bb859f081630f208dcac9023515962b2855f032a0664678411b8236354a356c59f059d046e08d89850d5a29ba3e0c195032e1f02537c1a701a621b453747c1827a04fc17987c094df15a457383a9167a102a356c199032a03c424280ef055626145be81a7023635842b2839508da29bc22b828910161ef414382f3009a2b9c30391a10d5a18d41de868a94df06540cc80ef01e20aac2428bfa823733a46b081950332046c0608a6f051e0a4c6968da717d2261465780ef01e22cb41558485190629c422b880b0f7a0a1c179804d09a6000c1cb4a71834a066c0cb8199019603345238099013e3362537c0c11ac20e940ca8197033203bc07882ab090a433c3dd912d08b6134c09f80270e4119460ca819901de2afc078411b9a0e15942418d61032a0e3c1c3819902360a4c6d38651018e0334540811106162a2a328c293051e34b42b28483071e0e1c3288a6f09a627d2537c197074a2bcc22c8003119b00144054651871e0e54151855f032e0e640cc80cb0376233432884fb14e919460cc8197032a29bc1c7811d0ca229c208dc38f072a0a8c2b28483074a06540cb8acf14fa2a7c543811d0236068a543c55f032e13ec5684a7d8abe06540cc80c914fa044c27d8a86959f06540cb8acf1626044c08889588d77001435d4b7f8c1618425bec19503322b3425680f096eb030c0064ab996ea365c55c8da296eb105420d8db096ab04fc1854b018c1e1842577c48307512b9e2af838f070e0c3427c804c95c300e404740d38abe0e3c1c380d28c23167c3084ac98abe0e3c1c380c101a52ae62098419199529ee22e804c94f308b4204822a81a70c2c570407980f2034a391c0790e450ebe03c83ae8a9f01e42a744dd80f213722d2c0790b4910ae03c842a94db01e4536480d80f22032514c079145129ce03c90f08fa301e43e84a5f80f22d52275c07909d5151603c8544823301e408c4a5b80f243d21c4c079071128ce03c8a32922301e44884a5980f22bba380c0790e010dce03c8372875b01e41d6486980f221a22e9c0790ba520c603c88308e2b01e438a471380f21c4a38cc0790e31293e03c9138906f01e441b4a4d80f24452416c0791059292603c90e08adf01e42b7482f80f220ba002c079000927f603c8ae6809701e4025472180f21c824fac30b009907de89690f903ed000603c859b00012526139820c919b0efc1de820c8e3b133438e4883910607441b28312918707bc0dc48958022391a441c1cf04da074243fc4c50996119a421c279017d20267668ed108263b2a3edc4bf06291f0e1c18381053d1de61b080f28e83149c38182690bb245e22aac5230d2a1bb444a86cc86fb0f6c28287db102e13ba1b8c55506fa0dc42a485d90bea2e0437743e791be00321c8c33b04550aee1af8778831709d41154131924a0032090c05710fd01566938cf5051e362a029c4e50241013e22883e6808f0cdc14f401d8326063400e8d5f008e11b4027805301ca03841d4801f16fe22a452c800d08aa015452d813102b9014e00e8d5f008e11b40278191031e062c1d483cd07a20aec1b080ed00a629cc22a8a750a661572029c1910316064c18a817b02ba01644528052857706440c78193031a29bc524805902d200843da81b914f629e453e81ab1a41013e0c8818f0326063406080e701ba29bc52483a900b20572023c191031e063402780470182039c06e815d14dd034e1c889fc808f011c69082ab0f863522023c191031e0aac6a480470512433c0698ce6808f013c0d28c9d031e064c0de8211001a009c6738b23008e1d043ac404f809e3522029c191032606345248d4321de34140c48d570a661394526404f83160aac02782bb057e014c69087c39012339a029c1f3036e06e2027c18f032606341558d310f8603740708ce7101234840d2800d15ee013c0298a4e8f87210c6988191031e0634155888319ce202469081a515ee015c02787c314dd220e0c88193031a2924012836115d5210e15582c31a9234c467388091a422c8c3ab875d21ae1eec6484809851e210c591480596fa2012069c7bb0eba034a00ec8091106352403c818f0326030c673828f1a42069400681bd004e084400e8a55193a355c02383a31a2900764048d4919ce0a3c69080c3034a003444182931aee06f40dd8191031e064c0c688c3119a293c00e8a6e919b0cec02981609187030c076812c90130aac4048d489107352415582891013339c0c8818f1086033a3dac33702c51e1e3aa8b228e8b0d440b946a785ba1a9a391c3a50e410866369859f158a1ae429884fa82d711dc06f8bdd223a035c310825f065208648bd816a8e3f439467046e194be116234ed0311eee13a4810465b8cb6409c7ba84e9203d196e32d84e709c63dca32dcac91ef10c063e583008afb0c642be45d588a218022bec2d10fa5105e1c691a4880311d4238882687cf09f405d42cd8c1211a215cc35f04e20c4a0cec4cd0d0904b6304847f08cd03561f385610ab60674391847f08020ee4257819d0e4611fc1f3846d034e400c466812d09a640244ac8f2f08b2202c3de90cf068606947df88010eaa035c18e80d5059a44446988d350c7a0ae48e087d303c20f2c80541e183c206c2200c8cd034e400c0ce872308fe4024797812d09a611b422c880b0f7a433c15588010eaa) (ReplayFast.packedGroup 6 0x14942958a1c89d7186416a867288bf069414f438f86ae3632120c00b00120a9c1ac8aa48347069c06a82410346117c82884eb071e3b8c20a9081049a08fc4c3438f89d603540d181a51fb62ec41d18009071e393c1e9907303b629a411b818301290e3e03484eb01aa09040d1845f20a20e3c7c58033169e104c0c18baa871f06947ed80d503b200240be8bb70122025c1c744eb8482068c22f905117620e8c206819516d9117e0d28fdb01aa069c1db83bf077a108c72782092102093477181d91685068e22f905109d60c54223844101aa068c83581a51fb62ec40d383a907960f3423690730412076c4a5894707b62442275c4c7099e09040d1906b17620e8c00583a907e60fdc2758ee315723e2a22fc24116b60ec61dd83148483068c0d28fdb01aa2ec41d181a7098211841d883150482111c1e183c11c9e08240ec894712960f7c22f43b1890a068c8358bb9112e200c87283b0977312141d18bb91dc600c400287eb07630ec425490509773002c00485390a5a3e2c0a384610d3f069c048809504de078e1ac824a83471a7c8288323034612140cb803100663b8c7c581e3093e0c520f1c4610012113c5df41a38aea002c004846b03461104223844f177200b401880331d2a3b8c0f18f8a97731a7c82880d5169e104c84041a3864606947ed8f4520820a3c1d183150ac613cc8448f8b05fe00cc0d143238aea002c191469f8aea002c24d8bb90d3e0c525dcc4a316b52ede1558af0976b02840d381a50f86092a5d9c2e106c60b125d8c59921012ebe15289a48647131c1914bad88120ea25d5c009175202547864ba98016069c0788d8f01ed2e961d18a5a973f15d400584670a5a11a224dc5750016126c1db852f08d51d2e2c58208887710ec28880a30d9e475c3a54b9d819a032c4684b7196e2257a5c9ca39141a18644d94abd8aea069415282e71579044e005800913aa044c0984b8d84e646523bcc77903112e16005800902fa04fc04a813d09ea0d64199830c97073f947fe82931e512e064ef85e513012df625281668eeb00240d2822f065e1dd25bbc5a3042a0fe41544b7192d6033447c47758eea01825a3c1a504e62d1a5b4c1a5168f0cbc1154b2f965e0a3c14b909c965f3d8c1488f4c8b870cf40d285c304ee08b2423cb2f051e211a597cf4f05223d92596c1a704d6092a58ccb191ed52c5658a906c963f3dfc2718f808ee71dcc1054047834a011a4e8c9dd13b618544e84b199ce208547c2402380464652589c03f00822592579c573034a2bcc11744798a3211542598479103d2bce2e4827704552b9e28d843306f92b860228e8e814306940504ad7922e16b44814ad1834a069c104893d11ae25cc4b5857512be18dc30c80cb150e3cb40f28f62959f38d473182b11ca52b262bc81a7034a00745bb8d1d03ba31ca55fc26901492a7e54f83b6885f11f4210842e8e2f03c407b84cb0e2d2ae60bb80f0954b04fc198830c953f14bc54bcb5b06292a363db880318552a2e19f91a4950f2a1c7108e29052637ea543ca871caa0a5c7004a8785220a3c7034a818ed211aa53ec60908fe000a53dc60f22c129d62718a5894e32a5c5528ad694df26f400640038006119a3dcc7b90765000e0018b8480a3000c02842bb80060aea3edc0030fb50ae600182b88367000c0d946a780061a9a535c0031705220e001888294cb000c58f44078006101a0fac00303e9108600184208453000c11449f580062da215ac003056906de00181b6843b000c10e45ed800617b2464c003119126160018b468fbf000c3ef45638006158a184c00306111576001855c88c3000c230442f800610ba4bac00323610fd600183f4862b000c18a431380060c4a499c0310009222613b8b6280b7016c5b8487d89ca21a23e0c0f10e2f0b8408546bb8b322962328c59f1695177e43e8a6487db28c41f645698b2215ba2b2c791106d157e305866288c716445974399881a27f21cbc02b0e410e560ec838fa27e07121c3c1d903610c3e20c82878b3229aa119c07313f9066e390879a82770e9409d4199a25229320cad0e5105d000e0018d4a8277233422d40d3a2661dac38c400381a622240018d52810f1c84617404d851e177a001c0d3018606540cc828700061174078400381a622240438003018606541c7838703320134179830b061a340c07782ab157204ea0cbc3a10d75021e06980c30abe0e540ca838f0ad20e1c0cc80f101de129416281a721de065c0cd846314c6021c11983a909fe45842054087871e0e1c043419b871e0e1c02691bb08d1065e0ca839501a6066406180f1094a0e1c07782c5034e0e3c22e809f13e9000e06980c30742066c0ca8197196e0a1c23f83a719b20c3c3dd8721004e000c030813f12e90c3e14980d3032a0664614828505560bcc53d80f4850f0e8406980c3032a066414380050fd60ec424280f0850f06540cb838f070e009c001804d027e11a4307830e8277121414387170f6d034e0698d60823707642a640d39592046c0698651032a066409d80f1090a0e846718b1919dd04ee0ca819901de0aac07884850f82009c1d083970e42134c3dd8a8d0099034e6bc811b0756034c060856515ce034c499811b130a34f40cc8195018203c424280ef0556066c1cc83871b7e092c09d8ae1199d26160ca8199018203bc07884850556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18022a1c26704be25c2257c98713f6176c50244a793ee2a34501414f829e12ba176c4a7076d053e2a382ef05d20bb4340814f05c6267c2a181a707260e0c227824b116226940d3800912f6024c0e0806f1bd51a0e1c1824a8d03113c012467d91b2004445745f7a05207947e2454785de0bb42a183930706069c12582e30a92151c06a454991ba004422788b28a8f2ef40e08011089e22ba0a7c14f034a2a1a2a1c2ed05de23540c882e912820b8c4a1814f058e0e2c1c98383095e11044a585430c7a113c223844d1156251c4a982690e12151c32a894f096e15244a2828106860c645cd454986160c34359810d0d1e2b9c4a8454792a622ac4a581a7001206944ad85d9049624fc049806f0bee3b1a2a1c2ed095e11044a5855b099a0b8c4a1814f034e0e4c1c1868504961bfc49f895b0bca24fc4a581a70012113c1e088ab012601bc5018ed105623c32257c2ef05c6002c07984cd05de0b8c18a800b16850e6e5e584a707b1077e2208314829f053c34182e305de110400583150a7a03ba0a7c67d0d0615d417682e907060e6c28b8315029e252c29385210a36256c4a789510df61aa431c845d077212ba0a7c6830736145c18a85490a8e150c33e861305d20b8c163838303be267c4d285270a3626d44d586fb029e1aa434789a113660d0c18f86cd11262f0422782651161077e3408bb905c60bb433e839b0d06145c18a8383058e0bbc174861303be1b4422789be8da3069c0d2801107fa1af4293851b089e22cc46788c10502053c45a46bd889e22ea25dc1dd05623fea1fec7a903b2079480b41df8a92151c2a185170016069c00481a511ba236c46a88e30a4e146c47888e90df6053c354868f07ce23bc140834306322f3c36687a91126077c5e0439b834a0bbc1c58393178e12ec45288e3086e0e6c47083fd14f2235a1fec2ef09762f1c47188a5086e0e6c47082e90aea0ff4238c3a70c710ff617682ef0976235417488db035608445e388e3114a10dc1cd88e105c623745dc867d0d021a0c00482c707160e4c1c1862b11ca1af402f8b650da20ff45eb8bce87fb239419081ab04ca238c21b88dd0016069c00481a50f520a0422383e7062a2f2c18681330d56049c5cf8bc511d223c4469850307fa01b42388ec28da3069c0d28dfb1e3e077479346bd834a058c4688b9d007e39aa1cdc2ef114a0bb446a82e911b60b8c46e8bb90d02184c00481a5058e0e2c1c9838307e61af431588e5177e0e6c46b80630356058c5ce8e6a8737002c0d38009034a08b42e185a30da623ac18683e705020d0c18c8bcf073607943d446bd914a09940c981a5058e0e2c1c988ef0e0a0c9428886bd11ae08b411585a3007a1b4444788930e5a2f04051834b00d2433446c46bd87e600242b981a5042206ac02185ad00c6173c73e44bb978e2ee433e86810d06184c0d381a505da0ba417182c707160e4c56789431282252c45584370d7a08ac49e832104c22f0c4a38043097618ac4ab8ba70b5a3a0c74c82b11d4512ee4a0894d02c612ec065850b11ee323c4334bc3888e0c541ec83a7076e253446485390a6e12ec4a8891b12b6140c1fe46bd85da2b3c4a58bc7115610dc174894105c6250c5dc86810d0606941c5839307061af44a38447062a0f6420483b70c0608b45e2853912a624f4866891b0e12098c1908bdf127d1af601e82ed11560ba44a082e3128606443098009034a0b1c1c5839307060fcc031822d174e18ac36985c3129a0c344a984bb0a16251438482690d792e9e2d18bc312ad2b3e5678bc717721a0434186130012069417482e3058e0e2c1c98383002222cc45888bb174e00f45f088b700c610cc11685a317ce18ac4658bc3864a14445e14be7916206442ba8639117a1b4c2e184bb0a160c3446288b50e12099c35ec3430d792f8645d88b3034a0e2c1c98383088e0c541ec8409076e180c1168bc50a72231445690cd11521c241338321115e2f7e03983f0974f22c42ba81a7034a08ac45681ab0f520a0445a830d174e22dc22383a715ca102a5d3c8ad034e06941f98b350c0623142d58ff503ba3f0a567cbc7137d2a364e189ab050227524dfcbb90cfa1a0434182ed05d20b8c163838b151a18ac4df8943128225345eb80cb1c0126fe0d28bcf159e2f5c5ef89bf019638140ed8dfa959f2f3c0d388b1134a2b3c4d3843704ca37f425d80c9020623f43b281630e5a2e9a546c5750c7211fc5468943128238fc5ebc1a517be0ac45eb8e2a97bf069c0d28e1d051e37f2546c1a7034a2f3c5ef83d9151a156c71d8e311c3a37f471984af051e122c4d44bdf876e0ee45eec4a906292f3e0d28bce951b06945678a8d17ae0a3c4a181db1c092a366fd8e231c563894158848b0e3e2a32567c1a5133e250456782b103b638aa5ebc28f05623822567c1a7159d2f560ed8dfc979f2f3c7104bd385fe39425e8c5370d6d2f3e0d38e2f03b6394a5e6c93f035625725e2c315034e00245e24bcb876e0f625e4c539095d242606580c712112f1e5dc86810d06069c00483930706113c18a80bd07b20edc5e2c539049602525e1d1c70da12efe0d2803d0456058c46b804511a12ee634182ef05da0b8c5dc4bbd91aa070446c4bbb838203525dcc025089e2ede18a8bab801603cc5a1c53901dd2bae0d38aea914305c445086ec954b1c2413387d294d3) (ReplayFast.packedGroup 6 0x19c25e916b020128ce2728a328d0f1a1c14982911cd52ad6306846a955b0fcc43ec03310f90ebe20983ae86f309b41af837894c31b4c20548898da62cd444485c894970e8452d4a47800e29f24fcc1d903ca3cc2482cff305263f8244bc1e5165d08d630d80cd0469151e37985470d1518b619c862c844b22643be86e91276266c11288ce90bf26d44d289210fc225ea41ccbcd035624744bc89690fc30d44556419d833a13340a78bbf0fc1201606380c9134d1f960a7857517562d7433d83148fc317f42e083a88f2f38145ea8dfa8f271c0c66e42ef89a20bbc345478b83b2076c72347599f8e38e40f2902a8c4716d42fb8e368b6b07640ed8e60833b06743ac860b0c020e3431185b50dbd1d660ce87590c0a1b6c1c589048f0f3c947af82911e951dce0d58a871cf6077473b46879cfe20e474d45b58b6a15da0cec19d0d0e188e31187598aee16d42fe419d872646742da85770c4606723abc70306922ad42be45bb8b761b72316c2e90c5a0a8239dc3550dd9055e3b981568e73439462e450988920c52217c3a3005a20321fbc60715c90e56297853301290b361d2882c8387181c2cf8b38832f19b43068853085e07b20b4c47f0599048e1d0856e81b32fac61f40d38056034a067c441089e024202dc01d112e354200ec01d00b6033c00d8d5f079a0f446ab8315006200cc5cf8cc1236a3412067c0d1019e355a068c3a1075d033e2098d70803b007469081a519ce11b41d080cf00b6006c6af80271856003464e80c51a0a0e9c0178a611981033e3c38712803b006c6af847f1aee339c236805b0322063c14b80d90eb61e3406f801d07a6359200ec1d3003a076c0e78d3080b731ec0c8818f0326016c2368ce70fc2034202dc01b1abe030c067848508ce183c6c08123193a0ea46ab83f30b360fdc02d8cc082470e840c88193002a1cdc38a802d1aad033e0c881930a11016e87785750005006e00d88971aa2352402d81a51a42339c0c8818f051e033c57e875680b7006c02d80c11a0a20146ab405b801a009c44b8d510036065a029c59b14e9006e44b8d51091635f400d87a503a6339c029878b1a41014e00d88971aa2122c6be87a519ce074c1618191032607cc63d8d490026309c39c873b05120a4c3b5875b037a35dc591860516a611b409183a900b6292a00dcd3100360aac00e839518f5006e44b8d511a62006c1e987590ed605a43c9875721ca014a0b4cce70f1634840e18191031e064c42f80d1051211b40dd81bd07522d4c0108169148d070e0d288971aa20e943ab875b21ca435c5b681c3193a30ac527478b8322063c3c581b113f2033a3c5c28f1a911d6667388971aa21f943ac878b16da1e4c3cb8d210ffa35223cbc797074a06940e18c9d0e3230ae013802b001a030468241c3838608dc2069103198226dc6b8479399ce35940c8818f03a6076c69081bb0512033a00dcc7b0322064c00d873900290e560c983951a421e4c0e98c2a8f2706440c987930389006e3b58d31003631ec0e981d91a4230ae0dd828919ce309e0c8819310be1f8600a87370ead006e63d88971aa206440c9801b0e6a1f84029cb6d1aae225c6a88485031e063420a8cc115e2341401980528247121444b8d51091635f46a4873b0eb606440c7818d0cc6339c38880d110be03cc22a82810182048c6824c1f8e22198a44bc3bf1a92339c0c8818f032631ec44b873b0eb6217c5918289051e11b469081bb075206f45a98169183d225e0c88193077a006c6b281d303ba079469888431a411e4e3c9801a900b00cc0c7818d09ca201444b4701881a0fe43804c258b36105453a45098a12005260fc05b148d30762ca8e4896cf091c5b34c1b8a5a13fa60cc41b08c5112e3ea80bd08961732055c0350155304e27384e920a930462c7856e981b15848bf4c098062297a03bc029013201dc38a4c0780560e840694b9b82ca121407b44a1894211ac23383b716b62e6a1b6c5970add0c0e18c828106da1f2c1814c0584be0c841bf46a7865a1a9a466c52f087e0c5222bc8cd08ad2ffe272845900660e944664bfd87720c52100c66b040220ba5fcc2dd058a0e041504be797ce070a5fbc14f057a198a5fac0f900290b8e04782e301292fce2cd908697e30e341c982a097df104c5168a288c3f187c5f5c82510592f9e037801696cb148c5b24be184f60b7c18946118462184411540db8322143c06480da955b14ac03985e515591456175820482af1454195815697bf0d34294817497af467c1358381049d2f3e2e48b490b992f2e019802b1d112f1e15887888fbf0d5c3ef4bc586660c4a5e1c53109f12f062b384db1125162613d8588977f18ac3464bbd8c562ee61e5868c8b1316245b14bb7874e01925d3c34702e52e6e2978a6a973317042ff4b658c7e1bb25a1c62b0d1113ae2998188897312e42754a79831a10dc0368a78959f115428c8b98957f042c18a82e10a6a03da53cc529084d016e225805a937f1344177868891bb19546284893887a2afa447cfcd20960854743449d8c1a12742354867847e3b922d9c599042a0fe42f785b2908707340e781bb03720d7c02847a988fa0c520cac3a1032a3382171c4451085053e17182ef1756053a37dc6451315053e0a781df899a077a368c4cd176d1a1634281db218a0a4484d4685a05e0a4480c45478726)) (q (ReplayFast.packedGroup 6 0x6720b7ca6902b2463c0a785750cce18f400580090d1e05bc13386af06ae0c2c189810d027e0954301899b12b60d445f0827902e228d4467878100d610f439680a3007a308a133d18f014a15d42b9819d97061b020b7d18f02b202940d2862d029e15d4333863d001215cc347848f04ce01a404784450b0e285433d819d062a05bc29786c08b0f0294004848f231e0564133808f088a01a40d2862d029e15d4333863d0d1e1b7c2c3816f161614bc212416f94d206341ab830b0626043413a860302de26d44cd8a3512f21e0c16883510e1230122c3c445033a09f433f8313062a0d5c2978b0a891f29a40528159231e15d4333863d0ae61a3c1d584cd03be126c29786c106ae0c2c0868603143a266c1a881710efe204c24784b306e32844315848284cf094c052405d8b8e017411740e98b0a0672052c1a5231e0564316814f0aea199c31e800b001215cc34783b701d21b042a0833306ae0c2c08680f109a20c541338095014a217c0c68a690c0628144cd8a0306a201cc0b88bd90f060dc44ad82d10b0e170c4bc8839197a30122c3c2d1140a266c0398351034a12bc3a5828d1d8d0dc61ab831304aa06943ef8be112f212bc1908cd506e23b1a052c009012a0d5c18983b7034a24c4497893b1256248428c891f014a280c1a985e512361f7c5f08279123a24d44548321032601bc3a0828b1d8d099e0d380090576024412640a5925624ec2188255034e00240d28095123e0d4c2f286ed113a1cb422788a900de0294763817583b23b42074c3b7034a463c0ac862d0aea199c31e800b00121a3c35780e906820e141af809502ea04c4497893b1256248448f85230dda179444e8bed04ce246c12c8757003a3682133c14f034e069410385790b0e03fc49a4175829e069c0d2817504cb162c103417594d206340d2862d02ea277c50289b512b6266c12c8073198a15f45ec8ba7021a0444545891882eb0634381873b22ea05d4132826686e30a2c3e9426792f624fc3e5826704be26442e1895c84cb01cc2f28ede82eb273c4d2894b130e09642be40e982b21abc0d2918f0c5a053c2ba86670c7a069c347826506e2063453480e90eea1c0c1aa873b113e45d43c1817500d20934520885f067e0c4c12a87cb0fc2273c2be894a8f9726042be893e8eeb18f400481a513be28144da891912b60d1c18c833f05a21d2c2e182b91336025441c80731d791d2e502818d034e28d45528bd902ea01a4039824d133503a61b88159231e053c2ba866700121a3c0748a0512320cfc1898be104da12bc4cd809509eb01cc76f40e994d215d4333863d0c060d5439d810d113e1e0c0ba806901d22a2c5204371834a463c0ac862d029e15d4333863d001600243478131125e24ec479892b12420d24291833f0dda0c4c8ba837112362f841368279012a12bc48f88a9081701bc76f437184aa1c0c1a4857d03262b241b888a904fa24d218ec1a7034a1d2a132c00b231e03c40ac86af0c7a0024347831d0816148c27a82650c7a069c34783550e76044444f89cf0f061f840ba898100d2093227ac68f0c7a102c291800b01e2463c004860304cb04c41a486ed113a1cb449581a700121c445a9800f003e246c4548091086e099412680a500de247a18ec15912761abc4ef8111068e1a3c18e8a1d0a4a11c60b8877d0f960c12205c92f13a604443014159a31e15d4333800b0ae61ae435b835701e213440ac840b026704cc613440b919a053c2ba855d09ea0c2c59d838d065a102c238868c8817111c0d380090ae616142e5824b081602541e9873282b315d4333918f029e15cc35c83570d6e18f4347877502b20e34185810d02662284617860312f224641288a42914324a44f8860394d20d54450415982b215cc8c7814f0aea1ae435b866706ae1dd42e781a70496180c61584af170714bc0ef48998b5616b45174847834a211c5c146038aea199c2b986b906ae05640d3824b231e053c35b87750b9e002c07884d10ac622643018abb888212be257897f92fe17942ee8a349133214c00580f1029e0dd20acd18f029e002c07884d102b2214c38583750d191c2e23f8852844b06943854159a31e002c07884d10752120c347918f0ae615d435c866706ae053c35b877502b2173c00580f109a218f40d380090c26285457f871115760f3400f8beb062a145c29784f501220c2c1268317044a475c366891712ee28bc4658a01132e01142d5806f023d05660a781a5125225944f78a690652226430981590e162f52617c91d127209444794c2b861217fc2ad84fa8eeb2cec197813315e608a43ba489993e227bc1aa85f11132227c8eb8783041605c4481810d184f0cc41854beb8a22144c48b4bd5925227c44a389a312ca0634534835505a2097c3c941138226045c088893096bb1c243838a2a96732af431b4b2f8a660d6c09c8188954f14dc5534b23838217747684ae58d7e14c435c4aa986ae0b121fbc36901290cd617483f7066a2b92520c91911f61f84483479784ee18022fcc52d0629151e3cb89f91e410ba659a859f0da6172c22486070c660fdc1748a4103862b141ae832d062617e42a383150cf62aa22a3c5590a8d2906303859f0da618cc1fb82e91482181c2cf8b350da6172c22486330a622bf6266831494831ae41968a4095cb181c369863305d22906520829e80cf) (q (ReplayFast.packedGroup 6 0xe644c08983023a0df21ccc18d06a201cc213864f09ae135477d43778ac210c42ba85730d7e289451c80a50e0e12d431a8447127206344f78505159e120c506417180e2002c07b81a706c603c417082c50cae0e3c105855b02da002434786a90d660e64238837702e20524246c13d09f50dde2b0855b0ab905c6288800b01ee03c4170843102e224e45068917147227bc0c685250a16011c383881f1366462425c41718a2205c4220836a82e3002c07b80f105c2156c2188171021a13ea0b8c5750c66002c0048573034a05c40239165027a173c0328b1911f105c62468171031a0ddc49b892d12421e7430a8c208a2312d42598a0a86d71494290892a82e31c142468557103e209c3989189112205c449b879d124105c60b8836b068e2744366448d8a1a14444f144718ac2156c2ba800b0012069427d813d1742120a1ccc071001603dc0d3836301e20b84162820b10a6002c33f438f80e2002c0d3863d01ee2ecc07843418ae610fc22185c884df069c004824b049a09bc048420b84160d22191c00b19460c8c2b1420b8016312403883630016069c16280f10de605be267831482db01c400581a701ee03c41b182e1058a1bcc0b68399062905b6038800b01ee069c1b180f105c20b1432b816d02de0d0416a820b23290d0606a81a7034a08244a7878b1c3e07747e942d5889a163215cc1a7034a0ae40ee81e51d750ae60d381a51d8a0764767420b871a262c49780090ae62f8413c8273142e22fc047896d088e01ac4f285cd00c616ac0218e6682db05bc4c5816d041608e615c80d4841700241a0416d80e2002c07b8363034e03c417082c502de262c32b8a19125e15d40d2868f08e2274c0b6810d0222242c5458a1b008e2e841c7416d81aa0d440d2816d13520a7c19b82a5062e0ce44858613060a286c312820a82db0d44383818d05aa0c6418287cd0f921e0c3e9823902d911c650c8575034a1aac3ec8a1b0c6a0e3e4d4861710423f621a0c0b1011d0ae64cc8ed282df069c00480cf04990296196845e80e305bc15c8a1d06aa0e3c0388a69014a002c0d3868f01aa0ac44e080f105c20aec16289d307020d044d4831908e2043408891a512150d060d382e1058a0e0422f42b9871e01c40b78a69014a15d400581a70ae606943478349175203c417082bb058a1ae4360834107020e1424686af0eae26fc31686d3045a1dd43c382b9130225ec18c8471021a04448d288fa85730ae44d0895f063611c408681110f7f469447e42b981aa0ae4146896308e2043408891a511f10ae61458703031a0c8412b82b90fa608fc58b4787834a3f342458fd08eeb29a44ef8979136a0c84238810d0222469448c4757801603c42468a690e961d5c22f873b06321efc23847578e96002c004813d0e82044448c863f12251d2e4ef863f13b51d067be848b1f0119ee59287d28c07180c14782911ea9180e54e8f2287c706943c38905034a0a3c3c34071871e029400581a7034a01c41f1848b01ee03c417082bb0c0619ec5fc86af1fc242647a582970e7726d431f89b08d5f002c05280f701e20b842b9857505761b0443f85630aea002c233867f879a1c5a33dc38f00e20f8c005848b025a40da301c5730aea1ae4245800b09a22d0c23390368b0f18fc32189ca89db28f432289c887c702942ba800b0ae60f8a038c0a50aea002c2b9807107c703dc07882e105761b0424690328733002c1cc4071801601c41ccc4cf01e108ce018903480e313b41cc816f13163b4c038816f0466262a1ccc399014a299c5d4816f143a0d54534868f00d220f43c1889f0dde1df440b8575001215cc04a808f131611142ed8315142e14bc13e8c810d6e284c2e089e50a0a0f8c2774399801213b41cc809489db02945d44455943a284422a8a26891f0e943918832891b133c54f438f814a0dd60d1905e86e3158c65142b985160a343c9416f82de24b449d892f0a4602942ba800b0ae61a3c5d480f701e2247c15582e109960d4c15d86b90d822d0c26989370c7e12d45b2889b2312204c2469041034a116440587bd219e0b5433982911fb505be0528575001615cc15c816f04ce1b021a4c00b01ed0ae605285750ae60ae435c42bb834e2aa215cc00b04cf069c0ce838f01ed067600580f082df002c497893b00121a3c3578131069205bc49b863f16ca226c8c484b9124203c42368abc82df002c05280f105de0f4c3884159851e3cea052c5750c7a199c8c78159014a05bc497819d125a2e0c259893b0a4615d42b9868f0d8224c419983570616140c22a810d09da2e5c40c419d814a05648c7800b0c5613245c18ab5090505be0528159231e053c2ba86670c7a002c347816f01e21344133819d057214bc15d8a1108ca043430142bb801603c4268814f06ea2efa15cc63d0aea199c8c7814f02b202940b7800b06be03c42688267033a15cc34786c1156a0ccc185810d0c060dc2133c35f0aea15cc3478431062a14bc360833306160aec15c810d0c0628d421e88ce833b15d4333918f029e05bc1af818d02b218f42b9868f033a1b04199830b057204343018a1d144e28d425985030e122b3a0cec00b0aea11b4233918f01e21344534818d014a056431e868f0d5e14bc4668315088613ec0868603114228744ef8a350a1612cc1a387090fe505be052918f02b215d42b9816f0666) (ReplayFast.packedGroup 6 0xd8457540ab834e0d94105405d8aea015432f8b5b08621a3c3408441088e02ac02e895b1156254c4a7894b128e148c134863f0bb21ba485890bf113a105410f405d80aa1a0422080ab0b1a15d432f81a7034a017451a8a17118a23ac31f8011112a38ac0ed8e3a80bb01543408441015616342ba865f0af602d444a88f100ba02b447140b5919e22fc35e863f015b176486340ab8b1a28f451588c711da25544ff80110bb2025a02ec8e711e218fc476405580e2069c0048369015a01544c7805d081a113c292406785b6019a04bc1a7034a389c2da8e3680bb017404b81a7082d025e004836a80ab01c40bb805480bb025c22286bc80ab02b40388471067e04a40938d03021a113409a80ab0cae18f41b48b5b0ac210c40d3824d01c2094c25a8313016a09d402e82730752120c1d4858d0ae606943478613111233ec117803d00aa238c45d8217129501562c68b5d034a0cac10d88c7116e22fc46288c11162229425e85210af601541be421b842e239c47688eb11b20b642ee821a842f0b5c008825b0e9a46243eb8217020612dc50c432b92aa22ac46a894712a212f42b340b5815a01c4238833f06d204d425a8313065602d420291a8865702b403880b1984611c2056c1350156195c2268b5b00e200242b9868f089e02b4058844705aa0f5416f837908822e3404985cd131e1354141c00b00120a0a058c0ad089e11340388369001600242b981a501622cb411784030b921aa43558441028a024c4c740b1815a113c055844d026a01c45ad844701610a0e35486ab028902c632b83690862002c0d380090ae61a3c2e68441079a0af4058824b0126263c18481450d521352058c0e1034e069410485730b9a0ea43478255071a09fc126806901621aa436f8631031e27b445b894711c20044141418f834e069410485730b9a0114747818f0a8e0cac288c8f912be031c46b432b883e3a242d583db13f5063e4a985ab127902c62b985cd0552109c022832b075e22aa022c4d7008a23e2056c44f0012101403040ab826a01c42b0857500160024331814f015a1aa43558511028a263c07980b100e20da40058009015a1aa43558511028a263c2ba846b034a04d4331862d089a1a3c055818f165a0dae2208092831f0c0c174843f120e22ec4fd89cf137a27dc4d2818f04c21c2408b836a860725c44b088f912c622b44af896f0e1209a41a1818f022e0c0a174c5730b9a002402f800b028a069458c84d705d1107e4f38a1f0b563a3a174ce891d0a3a2c2728a8c815701c41b4800b001202b435486ab0a220514079898f0aea069409a86630c5a053c2268b5b0ac210c40d3840d0126092c59680ab04a2042c1ea84470d1a0ba4309841f111e189426bc64f007e135a327c8a70086240a312ce8908263a4220fc96d11f22dc40c7841e8b5b22cc14088b48acf064c573405d834a01721c7c8bb03260e3a2abc25313f6271c4ec89ad0502280a288c575026a198c056833f04a2058c20283a884a3053c2b08bbc815b01c41b4825108e2263c2888557015a05722abc0090aae018c0ae4557834e002421f85258126105e20b824a8a2301c451b84718aea15cc094847084a3113400481a50a22111c128822f0a33113c03042518882094226bc045116d109e44c8426875f069c0d28e831cfa07646f342518d1e01c42268447001201942888b5b034a113c1548251114e23e44838917111e010c1948e89082a135a128c009055201940d280450a320024154804500ca06943478525111e3a2412885ad074229741d78ea08a4b002415480650d1e0cac45640459626011445640b18162042a288c573088e172226ac2a909aa0cae2b985c9034a08bc19588f9120e223c44c80430a210cae2b985c9034a08bc589832b0a3325dc500888f11321442195c5730b92069411781a7065601a4126898f021a09444b4806f12b90aa62b985c9034a0024030822f116e27ac4f089ef12060aa42d48b13111e144674484131d410cae0d2822f16260cac26b89710b4e3a3a26bc261113210ea26ac1a5045e231446588a7115a169c570425b814e09a412d8990896b15d45fb4479834e09c4125413580e2156c09a4471824e1afa213c9710b4e25da10dc4b50af619dc10d856686ef26ec4f589cd06ee268a20fc97112de25944b587090a0a11e21ccc9b31346257c12888fc871f26f44fd89cf134a0dde384836b86860c0a10fc72d0ffe2fb4051841f07f2087a1b1c1d91781082e136824a80db01b448f806f115101b6039806d115d05c60ed8ec682db069c12640a58012023c222809480e30e3c1058b5b0ac210c40b680710aea002c0d385730d1e03dc078836305c20b1432b817108d60dac35f8377014a1c1431a8399126228844d5818d0a4a12d43ce8877104e14342418a06873315842188507073211c425a84b3084d11c60c685070a321c1440f8acf2312109c3ce8483134d109e2418a0a873324dc49084b5064a1e7430b8c2086d70d8c34786ab0882111c137844d06d6002400581470862113c1cc84b5144224dc4ed899313fe27b4515811d07b617747d2439996ba002404a800b028e0e6449889d513ee287c460898d13ce0d1c2ee806d14f23c04348850b12210e660048095073224a449589351152247c1ed85dd00de3bfa1ccc18d0732273c4f0811d068e14143f94399831a)))) (q (q (ReplayFast.packedGroup 6 0x40e195894a820323bc0ab88d081b7069c1b2824a810703b402a40679296462c195405580aa04e418a857500161a6403340718c06423c0f38fde80cf01c426a80db0aea042409c8055062a12d400584d10cc603844c7863d0b52019c476828900d215d426388e50c6e12e430c88750a4a1cb408083790b12236447585dd11c6020c452889302aa003c01e8b8d02ba1482080c8ed098e239430c82890aea18dc0d381a511aa0f3c1e88a870eb2225c0ee8ff880cf04e402a831507a2042402a8139062a036c03884b50c7a263c034800b09a215d433180e114d6019c2b981010b6a13b2080c2d30962069c0d28101223221dc08184b90cea25342bc85468207069c0d28955079e151a033c2d30962069c0d28589020646541048b8d071a09e42bc91a509da0404033876122a20e72081c2d30962069c0d2800f00420f5c08182070ec21d9488c838d04e645443968877234a13b41ce84b91412224c45e439d9416244c46389730a1e0e722d4c07109aa042409c8055062a12d400584d10c4a131c2d489a68c4b01c426a80db0aea042409c8055062a12d400584d10cc6038431e81a7034a11b42d489b111b6189431883d1041118c60d381a50af20f5c0338205100a0e343df46258212002c038813900aa0c5425a84d509a216a42ba866301c2236c4a083d1079e036c09c8575034e15cc0d28547100a23f42dad1a515160cc451144d189a2195c079442d937a25f42f289ca81b704e4038817700aa036c216805502720ec22d4c575034a0a9414f86d50c65148646888d7007e22920c9c19303222292281c00904ea09ac04940db80e205dc02a8139062a133c06d44b79472055c4894235847e035206dc0db034a0a94005807109aa03cc0d3810906d20b1432b80db00aa04e42ba81a513ea18cc141833f053d036e0d384d5021201c41b4800b01e60b1432b8055027215d425b81a709aa04240388369001603cc162824d0cae18f41db8d03021a015409c831509620694263823501b60f8c4f989891412280c2ee852505220a4c79543e387c627fc471861901963d0a1f1c1a514060f8c30185030a4a11dc1488f2a8a07069420d84130b723b0206dcb5d135226c446d89a7134a26b416d81910a4210d406d88fd025226ac2818ace846b162411a802507ae09f42ea4235898e1f541e78589034e06945b18aff07520e3413b85a3081217040b18ad1046a161c2d4456792822bec42344d580aa04e418a84d5099a463a291c4ed100a236a26ac07100aa04e418a8109096b0d3c1f4c00b0e1d0d3e0d3834e827301c42ba85730a6614fc29186b706b60ccc0bd830a8213015403881390212133c191c17b0629068e0d190be821304e41c5805500e234342918109062904e609c838b00e2002c686852301e60b7402a8315029e0fa426b82df0646131c1d485c70b690c8e0388139071634342918055064615d42b98a2282730fa402a807109aa1b4c19a84b5027113560d282a509aa0fa402a807102f60c542b385b5898e053c1c58393034e06941e783a907a22b4420480bf02c6161c46d85a9928223f440285468b0f069c0d284ed0a8e25544a688ab11ee186401f8e6e8acf0154038817b062a131c1f4838b072615d45d686108a4b06947b390a1051e3ffa11ac8db11ca234411a88ee89af15d43698634896b14fc53543e987d20b741c5814f00aa01c42ba84d71a1a12d431b89f50a4715d42b985330a7e1b0225ac0710716135c68683e90aea15cc36f84b510e113b65ce890911c90ebe004805f12be23f44a089ad136622c401f85a9075d135e1f482bd00e205ec1c186ff00aa01c40a783e902f60c5416e838b0aea04e436f84c70c6d135600582df01e512de4fa863680ab113402a413987160e0c2ba85730d721adc09c830a88e306945a0437d8aea15cc35c835b06f901562278054826b06947eb405d8c46025c7e281dd1fed0156038805500ba053c2b08575026a15e4345866706c211c4220837c88e3111c2b0805d029e04d42bc8bbf0751105e10b8a8a86fb15d40d380090ae61ae435b8139165e3434049838d049504d62238134863b06941c08a3e841712bc748413580e2015402e814f0ac215d40d2820b0cce1a24128831d045e0dac0228e91034a2d6c1178045026a223c55d80b5834e093405a80691d12104c45d89fb13c216ac09541358aea199c4bc896d12e225843228ea5026a176405a8968808b135c022896486d715d42b9821702c21b5419886b8863b156c00481a500c6018419d8217045a0e14135836b0311082e220820a84a315cc587420b80e2015402e836104162cb42ad80090ae606940498189042e018411785c904a20ea210bc5750ae604a409386c084170174038836100aa156c2ba800b034e00242b985cd0882082c049817704960e348ad86b90d821b7c3158464841715cc00484410b9a018c02a81a7034a0934257820b07aa42dc8618ff716ee3a72105c07106c2156c0c48055034e0174126814f0ac215d42b9831d04fe0c4c18486b90daa2ee205ac1a70415017602a80710aea197c02e80b5015a069c8408441095e0d941258393079a085a10dc9ff0af627ea10bc5610215082e046824c826b25e44b885db12b902d60d383611b1902b605a84ed14310176227857500aa197c038800b00ba02b407940b58b0e287432089c0815b) (ReplayFast.packedGroup 6 0x9a4041891b0d1e24fc03580a30e9245d45ec820b0d561aa44a289510a3e04743a2420b933a17c44ad41e780c2170c041891b008200f402a81a70012168c0f3893f049a118404841e792a622ac035811f0bba11844a54061831e0c54226806082a7069c0048091049a01740a982b91bd901860b08041031e079c18e8315086200f40418055001206943478061067608b412a839304e609ac0998811008e082a099c5750ae61adc09986b88417085c004808f0aea163431a821f0442097410589ed134615ec111425d96ba24d451588c5135a28bc0c6835105b2028c1928b8e841715d431a820b136626c42d3857b1e05082e111857b118e082c51c4223834a3bac76282911e0d08864bd8991132e22bc1058982843f15d431a806d02ba11840a9415d8b1a11840ae4217923622ac49f8957128e254c4a0806b04170c942d3843a83cf15cc20385c8808301040d2822f0b8e058602a84c102c1063e02a85750ae614b45e8418b8726042a0b0c0550aea15cc22388c917a20c52020c1a50082170c13b8af316d20e441c085730aea1ae435f8ae501060024005813d00aa13ec37f849302af113418a4041834a08bc04180550aea002c00485730b920cf43088385008214b429b86c10616308c09f413980da24ac45d806b130d010602a8041022f130418a4041834a08bc12885750ae6172419e861117e209cc12a838501062f3c0048117011e168c02a843102722cec0b083cd0082055c0c4818f115222bc46288b1031a0d1c11a87090315063e041806d00aa063c0358461130d063e041805508c224aa0c5c2d1063245342f94189924a22d4035898082af06941178573179e3af41398393034e37b415c81d905aa3b4446e8461095d010648d88ab127e251c4a98941128a23dc03583190222144c020863a82a701b411a8986827310c40d2822f04a215d42b985c9067a18445f8827304aa020c5e78009022e023c02a81a70d1e04a423084af0272055c2f683d502a605740bac06d1e0a05c4768415d834e06944d2821b0d0a3fda0abc3cb00b905560ba8df4827312bc48d88ab129624fc4ad894712a614ac2f88073043e227202ec1a7034a0172094c0830016002435586a9028d049e2608054810701542608082822f069419e818a8107020c02a8539021f113c18a410382123d0205ac8b1025626b2058c575034a18cc15240a18b0e250204bc0550ae61b4c19a8b350b9612fc28440838106015429c85750016069c0048573034a1a3c23084c1062a113422380e3016a2d7408781270162045c0868145014217242e68bcf0d562d1c33084af0bda0b5408180970c4617dc2a484bb07f9028608b817702f20434050805501c602c408780b508c214e42608315088e11342ba81a50d1e08bc02281291d2212bc14186ff0c6a0e6425284ad07c61a1c2418a0313e504a608b817702d9045e0588127021e015429c84c1062a113405a80a101c615cc0048461088e020c2ba81a50d1e045c68686bf0d82263c0498bcf16921b7c181863708fe0ba208bc53909820c54223844d08c215d40d380090ae606941c0838d071606240aa8093232a2f3c16a822f008a39b42888117066618d41d787730acd045e0d28b19045e01140c7841f1206045c4e640b1821e02c40ae4127821e02d4050805501c615cc29c84c1062a111c2268575024e1aa42e48635027204a40ae4139834a08bc0228139028711740a14127821e02d405080550a72130418a8447089a118404185750ae619841be81270b9a055c1c686df0c6e11741dc8bc8824f0154230853909820c541be810f016a02842238575034a08bc19e861109ae0e14281818909ee2bba087c0550ae6002429c84c1062a111c2268061024e172420b800900aa14e42608315088e018c0938221089a15cc2e485a300c20cec01e80b50142038c218846101061a3c1b486ab0d520c4c178810f031202ac049410f86d2038c0c98539034e04340bb810f0dfe12b4253855704160ddc1c783db03cd082e12e8269115d079e1bb838f0a0a146c0f383fe824f002402a853909820c54223806300c20cec01e80a101c6064c226846101060694347831d045a09542818189021a085c09481270dfe0ddc1c784ad094e146c1ed85050446079e27788150fed02d6004805508c214e42608315088e11340d280b500c2018c19d81e7063a08b428181891022085a0f3c14f00aa14e42ba857304a208a462888dd06b605e42528994816b053c02a853909820c54223844d016a09445dc40b5829e01542b984610a72130418a8447089a15d40d381a5045e082c1c681e706fa1b7c1b580451d2212bc12681771a1a1b0427d84a5236e1a2c2bc82a9016a223a154c96912e217644bc41e7829e015429c84c103ce0c52105c14f00aa14e4260831502ae079e32a83cb0d15055e0d2822f00aa14e42608315088e113423080db06fa12bc7488045042e0cfc0b040a180aa14e42608315088e069405082a50c5e0ea20aac4c1062a17b4080c3d5040d02860508055001211840808bb50125040602a8539034a1f0c0c440a182ee05e4086805501c60024230853909820c54223844d0862069c0d2868f054a0284309825104921cbc03187b5008a05543ca84b702021bfc16d84bd0c7a12b433982a910de109c5f591c282ab0a0c10541399cda0426276852311f9)) (q (ReplayFast.packedGroup 6 0x3cec5d18f3483cf15cc2fd84470b9906460d3803f00aa17ac0a18385058a12ac24c8315071a01042ba85730d721b0436f88c9031b11342e64143831a15cc2ba803f06260d5c3608055028626120c6c03f00aa020c2ba800b034e00242b98381058a12ac252818d06660cfc24686c0831b069c01f8381058a015425584a50aea15cc35b86b9060e13ea0b0c0550aea069c2b981a517e20b745fc86a70542197419c86b8807f0154230803e829708d4732412f834e06941368683040904ae10a9076809f247403588ac807f020c02a81a7001200fc126826f01220d640f3403f8082020c00481a5012a013c086812f02c2052c4ae891f130e25f4457818d069a14a421b826102e61e045ec872d014600fc47d812b03d225ec19082c90fa6336c66482911979052e0b0812f009e04340048083012a0104347823902ea052c0c88307025611c44d28921133e257c458818d069a14a412b84370e8a1e045ec872d0146084c06a8cc5055a1f4a0c8c009012a05d40a5810d001604f40c881e901dd06464d089a5124206444af41e9866e11c20b0c05502c2079e030810e832314a418d88b882c3020c027812f021a002c1838161058e053c0f3819108e203ba0f3c0090106025409781a51d7a05840a7812f009e002404180950082052c4ae891f130e25f40f38993179a0c84294870705d60fc446c414b829608e20c8c083008225ec4d28921133e257c4d8818d069a14a412b87070e8a1e045ec87b30fa60ca44d982430d5617944da4161825e013c08680090106025402081a7044a0c2413c827d02ba05847708175052226b44d2899f164625020bac1a51d7905864ae891f130e25f44bd893f132206341a6852905920c845528bd902e505760d28ebf04722f344bd412f809e002404180950082015409c8129025e08e405a891f130e0d34087853700c20bb40f3817502ba0894184810304fa0b244bf816082bb002404180950472015409c810f0a6e266c48f834d130e0b1c0a78161132610643209092825f020c09481a5025e0a040ae412f810604a409c804f00120254020812f123e261c4c0834d0322079c0ba8161058e0b24112810283cf01044ae825504be098c184893f13221f5410185d48323020c4c389810272015420d8191031e043a0c8c0830272002404a81a50d5612bc3ea827d0baa0f241528603020505d64ae81a5064205720b0c083123e14a40c680550d1e1e4c4cd8537021d04be0418129009e010411a834b02c205d448e8257025e2eec48d412f8082020c48e813900aa1a3c13c8309058e053c17582e5126e234c0818707032212f419087d3025e45d48c4820b12762a9c355863d0f3a24e20bac235010604a409c804f00120254020807312d205d40f38309029e086c01081e88437069c4a5858d0382086c81441e7846a04e40d381a504f22fc44a58103038206ac7e241758106002c3ea801f01dd05860f38924809f020c02a804f00c205840ba41e780e6273a0bac00901060254769804f0012020c04a8edf02ea079c48f897d050225ec7598111234e23ea0f3c1a51dc23af4148822103ce178c5d7422187463b5a0f3c0d5034a3af41da882d038244443fe8ea682eb06944518981139e178c770837b1d7905c62578ede82c3043c09c415d854a040a087c4c1021d018602a85750ae614b45c4404f8012020c04a804100c2057402784af06ba0c2c1c6833100ca1e140048065012a0582027c009012a1a94032804f02c304e40228e6482bb018402a815d0a6e063c25783330b821b7a0aec055088e045a081c97b134a01cc49040618082020c081838d06660cc40b0806082070154041804106160e0c1c282250982002404a8485234a01841f98447074e0c545cf815d027202f400f810282bb3ae43488eff17163c02030c009012a01943c28139008a39a2020c08300aa15d400580090ae60104030827500ae1184260844f062a14b429b818f0d8204fc19e830b22b60d6404a80bd003e04ae00580ee8253248c4de807312f902d65018239130d01b64a580731235018602a84c100aa1184036857900c20cf42e18083034e00240d28091049a04e409484af1d8e3b4477680b5063a08b4601839304e60a641628f0d056222cc4e38363128502d604181a700120244126813900c2170c09484af1dda0694763806d0af2010401e85a30da63c2c14882a5016904a6004805500c214dc18a86ab0106069c048824d027201b419e85c3008200f41ea844702560e0c2d881288257015429b8b8d0b1a23744088251063904a61e083d50af2069c0d28393029e08b416a85a317b6155c095821e80db020c00581a7034a01b4139820705be0bac077406d80c20cf42e1804100aa06940f3806d07060c74369868d22ca11840418055034e00240d28091049a04a4257817502b901b659680610b86079c10b8041067a020c0a98025025212bc01e80550aea15cc1e683150a2e14b43608b3b021a03941df8153001e0884111874917b201b44c3892b00d61d12036c009011e069c0d2806d101205c478242218012023c0d388af044222ea111c25b086e10f44fd4221916607040368808843f22c435e85ad140504a602a80090a6e04a418a84471529085e2308054841717c437589370c82248a0f3c061067a170c020803d034a22ac105826b03ce08b2105c953087a) (q (ReplayFast.packedGroup 6 0x3f2a1b9c77901e10dae2368bfe86cb00fc8214363a0762b547c2435b85e2296a185c37305e30e8c178830a86a3197c487866685e30bc41a6c3bf0776128c1a691b70a7a2a5a1a6c4a301860c821a3c2ff05090cf676b823f200d0cae047853d08490ca62288092864b156424143218f8203da040c0811b350c6618c9032863b06f42b88a828633275c7be430b87424112184c03f23410c1e0ed8bc6860700fc53d42f187460e9482a42e98a6a0c52027c3b907760c5421084a90306013c07842e588fe0cd216dc60f062a158c24f846a85b316545d242d196b60b4216ac1dd0b010b4e1db84a90ab90b461e283148593001c18986b514c90b1e0f781f106250ae60f781f114ca0aa614e83128507163c32f854b105906661d1819884f300c420a80d084ef166c7444275890a2bc2135c48b024644b43a14061891611dc030426386b22f12130c93f0019097601c809482c30b7c0b0425b82ce2f0c0a3425581be303c637425385d6283a128c93314d9092e1d1803114ad07a615881e8842f076c10b422f851e20ec3fe4217842e1ff2116c7b7219d089e2b287fc844716541fc887c84430e942cc85a4843711dc1d64217864e1e3a109c033174907de0fb8a2884170e8c3908a28840b139449342038562076c0f4c7a31899079e15887fa83930e8c2ca883681af1b8406b41ad8a8a2c0a0ccc0310e41054e2718152832307744db418f8522055a0c6c53d0ef105ce34b880f0d9d03a622680e882c309b40e4820482bb0b0c07b415783ca06c2099c31f0aa902d612980b4816f11b405b412b874215a2093c3550359045e2248b98820b181450a40e589922d0a067c0c11571007600e8d5081430e8426e40978cf2181431983391555022606080f080cf102411381050ece162464c8066810708bc1398cb080db02240e6406783720ea42b685890ba101861d2845680ab31747c3404f800e033c69b4041851e3b1a01fc127009e113401f804100aa2cd4027821700ce01a4041831500c201b409c827d0bfd01b60d380a080ab013c10b806700d200fc0418055034e11242fc83150a6e01840e185fd07a61f540508138809f085c0338069009e0394020808300aa069c347806d062a14dc126893f123e261c4c88139095e266c2a184350be222745f685f50af215ec02e8993003e053c42b86590fc901b610b855b00d9019e02a846101060154004806700da14dc030869f012d028e1ac826e812f069c126817080db013c01f804101060c5404b84470012033c0d3824d12ba261c4c189910b560ee4099406782ae013c01f808300aa00242ad85170a5a14dc0c7806100ce070c59985ff123e02544c3899b070a095413e8355061622bc086843702e61e0439680a3007a298403640a186b21072027c009010608dc10b8095009e015408b83150a5a14dc033812b02e2015429b803f0a5a070c03380090bfe0e143a78163014104ae01f81c30012020c11b80950aea06941d38edf095e32142fe83930b0a04a614f8636822f00240418237042e0254027803f0082156c04b8447001201b4227806280db069475e8ed71dba2ddc732404f829608d4072803f0082020c004806d062a025c08b8445087e018c027812b1d21045e11b844f027101b606a814b046a08dc01f80410106015429a852d0a6e01840e1806d038207640948e4b022e24740398968822f04e40958e910356040c05986a681cb00fc04180550012039411b81170ab614d42968537012a070c58e84af1dbe04e413c80210179054e0cc845a829708d409a411780aa118408b808301ca08dc18a80a5007e010404b80550012043c223813900c605d40a9814b0bba25a435e804313c1054e7848eff16ee3a4208bc08301ca0c5402a8589046e029449a8461034e06944fd80730c520f041e1820881cb020c072891f0082257401f80550d1e045c2ad85170a6a14b429b89870386266c1aa8b1d132212bc13184350dde22743968bed0bea15e40a9877b0b56260a0a9c1a7034a08240078067031e156c01f8a61007a029c457827900b2081c1c180a0822f045c18a41338c5204cc8578419214d04ce20d84152171045e0d381a5079a0f2c10440e58106069c004824d04da092c1ac8061019e0c5205bc0b7172618544d840b78c362e4a050c08300aa002c004852d016d019e0c7833300c100fe02a80a1007e063c08b403f814203941c981a70706092c01f82e105be0e2c02a8041010600242b986df00ce04cc2e6860108c202541e9844a828726942f2897a8267069c12580410106015400580090ae6118404a844b017617b402c88c9016f2d54030406781ca0e2c36f8393034e0e0c125803f05c20b7c02a85eb02c205440208083004a019c2e0858d08c2002404781a5027212bc0a9815d1d8e3c2c148894080cf020c0728393034e0e0c1258009011e00fc16f82e1004a02841c580550bd605443478461098204e418a852d00c20c2c08680671bda05d40ec80d4814303941c580410ae6028436f84470319028604180e50726069c1c1824b014a015401f815105be0b5417086810ac20e2c2f58161008215d40048573034a04cc35c8733061602dc337848302122b442a380a081cb015401f85eb02c20aac02084850aea069c2b98143070a0e3416284ab01ca1264252831503220bcc0f386df02661adc26984830212) (ReplayFast.packedGroup 6 0x113c57e4131807e002437e85c507ed049e29d86f8822f00fc15380e50aea002c08b411d8016069c625411781922a0415b40fb801202541af826e81cb035401f82a7023a14dc4ef806b00d2002c00485390262049c3c1889f0efa1fe429a80fb130209bc1c2855b139e03942ec89d90bfe168c1af89b906aa14b44ea851700e20ac4376869313ba045c4e6843307b614141fd40e5807e0a9c07d8981023a14d429c826f06be26e41c1853713be002c004813106aa14b428b806b00d2039444f8783024d04762608315089e00fc1538461139e03ec4c085c513be01ac034800b0012024445a81810156038c23c85ed128a0f9c4ec80110bb22f042bc805c81f703ec0358237001203b4230809481f708dc035803f054e03ec46f84c501c602960048095014a0ba207dc03f054e26e40358071001603e40778bab03022b1c260831501f613fc15889d506ea129411c40fb807e0a9c4ef8237034e13fc4ea869d1702176c4e7844313b101ce038803f1f020bfc836406b80d601cc00580fb08c201ca089c7b9038903ee0c680f0818f25d41dd8c0c80d701ac4c7857500e614f407180e10cce366c07d807101aa3acc7c582b106ca25f2035c03f054e01cc064806b13aa05b407d8eb304720624063844502dd01ae0b68073019203ec206803f0aea002c089816f088a01ac54084851efe3e342cd81ed0632325c091406b80e6032475982391262263403588c08227035403980c9018e0cec7598239047e2632088c239131903ee0388073007e0a9c07d80c9022206ac4ea82ff088205bc29e8113121a469c19e811c81f701cc01f80c709fe01cc2ba800b10fe031c18a843f007e0a9c0d28469046a044c08880fb023a15b48d382e716ae0d0447f88f915ae0d8a08ec9a1124204744d5411180e200fc15381a515463f747e784e913a903ee038803f054e0a3c07d82ff13aa13a479c40fb807e3d1a063c57500162d32039c071007e06940398377018e2a8c17f80fb072a24ac0888907234e269419ec28f1e8d031e1bb833d007e031c280823913ed031e01f8f8d034a3dac03882a70aea002c5cf837d134a15b4063849f17210df61478f0e86ef01cc01f8377063201c41be88071d650df601f82ff20c210547724377867a12a41db433d80e601c401f833d06fa0bfc83083771dc90df619e80731d663dfc1bbc41906750cf601f84ff13ee08e401f84ff01f627dc03980710aea002c234846b1f1a00fc00580090d361a5c5028a010ec615b45378281134903ee4fb807301f6047411c8235125501ce0b68073007e13fc298800b00120a9c1c88377026101ce0058009007e0a9c1c88131139e03ec4ea8399098a0df429b831502da2604039833d07b6111c4e6433d834e0cf477f437d807e0a9c0058009072204c40d3824d06f9039601f82a713aa01c42ba800b034e1bbc37886930c7a0ac432089dd0cb6276c0728468873300fc153800b0aea11ac15b4391807e0a9c1ca89d501f608e411ac5750016038c23540fb807e0a9c005800901f60e440b68235139e04c45c0839513aa420c82d84e91f0d0e5601f853309fd08d611a833a872300fc005898f01e20e3e3b180ee846b01c401f80d5046a0bfc8308ee510ce0e3a07dc071007e002c0b280f101de03ec3b1816d06fa0cec1c882ff046b3dfc7598235071d0e4606a803f1f1a219c08e898c871f10644c3437d807e0a9c1bbc9cf13022e0427a4365846a3e1a19dc071007e3e1c17f9082856f275411cc03f03562c7c7c641ab982600fc58a40fd80120e5207dc03f0aea002c29684fd01971174001407186ca00fc1538575001601c41be80c901962a048198575001611a425f803f034e137c2108b05047209344cd898d0d362602065c071206a0d941d0846106fa00fc15380710192275418c80cb01aa0ddc0d381a516b60b4418a9039078e076c1048950819701c4064903506fa0d9401f82a70aea002c0d3853508d60e844ea8319084608e4126898c819300fc3b440c7939e281434a8a0080e340d40388e3f06ca00fc153838f0a020e841bb89d513ee031c1db8319082a03241e583cf062a032c49881831da5032e0058165064103260d381a504120ff44a840c786ca0e841cc8f35019226ac06580c7121a46941c6838b067646544b781ab12a1031e01f82a7034e031c47480e316f2044c1758f7103b22542065c9ab0aea281c31b8639019603343888a8b11a1032601f82a713aa0d940d280fb0752281c2608447062a14dc5138695144a2a2c316890d157a032447440fb8c2600fc2408b7b0c5e15b44748a21144a03f407d8695144e1d8c29b89c3062a0d0c1dc88550c7a19cc3b882b6871f01c41b2803f0aea002c0d2800308fa11fc152839106ee11ac79a8851071e26ac4d2869b0d2e0f6c4da89b3134614dc36c84030fb50e4601f800b09fe14cc296832080e30d9401f82a706ee01c481a839107420e744ea43a189c613a47c8439da06a0d942cd8f7b14ce069c801803f077e028418c439986ca069415288511356138c2748f8087230d942ba800b034a000c0b4846b1e6a0a941c7885113561a6c4da8537079a1ea21c7c365007e0a9c4ea89a109d20a5c7ca4071807e002c28084ff0a5a126c096807106fb0df481a4071834a0a9401f82a7063201c44d0437d86ca166c0d38f7b2006299c0504377834a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa418a40578162025402b802101b602fc0bd8a6a81b715d40d382c501da197a05fc03f0aea0e2c16e86370db502c604a8057017e0c542608575016102fe04a80ab00ae15d429680b18cbe047405683748157008401f800b001204fc0a3833f0619025604a80ab01620c54010800b00122eac1ab81470a5a022205bc99b132619044be40b1898e00fc1c086db0706015c2ba81a5025102ae01f83810db60e0c02b80210aea06940bf8315098e04a204ac03f07021b6c02b8021012a05fc0588314812b00fc1c086db070a015c03580210016002405580b1062a02dc0a3852d0a6203dc1af83d3012a007c5b180f0816f0e0c05b846d070a01ac005800904c60d5c1ae809501ee121424f84a907a6007c5b18139095e3c0461a8ef6816f00fc1c086db0aea2ce2058c575016102ae2ba80ab062a02c62658b3881570e0c2ac810a80af133418a803f01561b74058862b0042002c00480570a6605fc1868145075210240b14057816218ac055803f0dba036c074814f00d600840058009016e0c34189813d02c609bc114805704fd02de07e80e5099a0c54058862b173e03a403581a7034a0e1405b80bf00b2093409c84af1da23b1c0d18eed1d5e0ac40aa8788817f03f4266831501d200fc05586dd00d6008405e80bf00ae2e1207ec14f01ca0f4c5f140e5816218ac055803f0dba036c266831501d2053c0358021034e0bb433c83d90752171c20480e5003e0164126827f062605fc37b80f1827205c2072c06b004200fc0058009004a058c5c28785070a0c345b740db899a0c540a78021007e002c0d38009034a162c103838507521024186816316dd033e76f80c980d6040c09a828f1e8102de010803f001600241ae825a80830104757405980d60084004817d0121015e2b9805900ae1732055c0210016002405540b1804200fc00580090db602ae19f8333027a0514039c53315f901ae035846100e6077a053c4db014d01ce03980ab066202c2021c8b112be010c4d140b18042002c004817b0a5e04fa055c021007e002c0bd8b9500e5024e05b8093134d023e1c2838d061901ae010857500161184220806b12ea0c5432f817b04ce01ca035c00b0e1e131c0d2808f05ba01aa052c03f065a0c32047c46100161c3c01084cf019e02240bc80a5007e15d4047802305762d6432f40a5807e15d40d38a9b219a197c162408f898e15d431b802108c2133c044817900161c3c01f8b590cbe0d3c1c586db010302040478093816e2e4c30b8a0a811f15d431b808d834a3d0c81f828f1fb102064d489a1134e25ec39d89b5136602dc1a2850d026501ce010800b001214bc29e814680e315cc2e68427098501ae058829e804700fc1c1838b06190086039806b00420234206823701aa020401f800b08c203dc07882ab099e2d1421083188043024c06a802103b6076404783d301550086010807300d600240d28071004605840c18aca804701c4039826d00462eac010402385d6008a038c071004201cc040833b04de11e429f80a480e3252c010807301aa0204035806900e206941c08383070a0d7c0c383670676250c48d80a505020ac41568bdf16c625043bf85790b0a0a848c489550c2619c2055c08100e200fc072402180e601ac004802104e211e406d835f0122043c1a4402180e601ac00480ab01220324010812e819301ac098808101920cea055c06b0262020419d80730156032605280d5010201c401f809303b60764047858d099a0c541ea80e4814b254c4ad85d91295023e0408071007e3e0c17f907480e702040358009011e01cc04a816f067604c42574073807e029403980c909fa0442064c073014a01ac07e811080e702040528073022e00fc2ba833b0bb6175c064814309fa11040ef8315135e131c093845481270204038803f034a024a0a1c0a500d603f429d8239144d032624282f1010201cc2b7912d0472116a052c2f1081a045c040806b007e15d40058189063203245408469090a12fc1d980a521ca2df419d81430bae20ba0a1c2f107661fa408b85d31335045e1788081007e050c08b818906321034047899100d615d400580c9150211a424284bf076602948728b7d067628d42f0882e831301ac01f8575001610842488a80822f050c04780c9022d050e047808100d6002404a89fb02de0cec098897e822f08e450f409395463daa047c08f001201ac049827d022e062418a83cf0ba902c619c80b081f7050c4da408f811e01ac08b818901f6118418a84cf007e15d44d78315001603cc1a78393079e2a42047c06b022e06240048095011e118413e85d505a210920c4c06b022e002c004855902de025404780a501e2007c55f416f830601aa07dc06b01f6060c0358afd022f0024221832881f701ac004808f04fa16142ea40e597a6382a040c06b0016039408b808101f603da040c03f054e02040b786f913be03944e981890e9619140a7834f13710626040803f02de1be408b82a7139e01ac0c0908113be2e042ec847913b105be035818301ca045c0b783488103045c072806b0aea0024040816f0cce14fc37b826f012905be035818301f5020601f82a7022e273c072806b00d215d400581a70012069409889df0cce197c07d836101c20f9c0b7808106f211e445a8945004a276400885d91c6e389c0ed8bc082df01ac08b80090126) (ReplayFast.packedGroup 6 0x3c72055c2b10f423c52053c2f10e410296178837a81470bc441b87bd1ef60ac47c48f7b18523c3a04ec5951f09024e2298607066a086423682f30d8d01c60388334811f024c7c440218562023c010409585220ac41da40939ef6080c7c1408fa20a3132046c1d901130ac402e408383b20172040c409187901ce0048ae880e311b42a7406f8fce3382035c477052e037c12a87ef0f1a190c2df406385e20ac4043872105121e6c3e281ba80bb0bc404e4059801215da02bc5310d6213fa023c2f11585011617881d9044d010e17883b4807f0bc430f403d85e23042011c23f1831008617885951499007e00486ac8023305409d400b97de3b7a004c01f089a007c22780470086007c218806b004200fc0d38193152609342578045001615e41e083d5016a002476f8139002205e445d88ab115e233c45288c501fe0964293835305ae213c8a79175062e1bbc18682f7116900460358011130e24fc33e8e59082a397a008c06b00de238c4a580111c95002603580211526007c02181a7049a011c257804500160f040048447016a0f542ba81a5171a015c1fa82730106162c1c5802305be168c11585570cc2087c01e9081023e035405b82b100de26f2005c1a7049a01ac0058009034a0164104805d1156252c205826080b30024035801f088e10c40d381a5001e1a041e1805707ea09cc04182070b460e2c01182df0456155c10f803d04d2029c2f9404580d6069c0108a93049a011c257801f007e15cc22391a90b9a3a4402287ab00e241da02bc01f034e06941c1838502024652023c01f0ab600fc37e83690086008401f800b071e0222021c043079a007a021c043003e1584010800b0012011c0a380230215011e00f80470ab600fc2ba800b019613e2023c043003e158400583208087007c2b080430316010c07180e10aea307c010817701c2038c02181a7034a14540bc8249007e059c06a804700ae420402c899902960ac472581d9128501664cd86fb12f9015e0358057003d011e03583b7008e10b405a82b11dc5011e0d28df51e1a3b1c77681d90562250a021c0e3004205e407081770086011a02bc44d095d011e2ba8667003e01ac0d3844d049a12bc02382ef015a4202023c3d5003d010e00f855b007e1bf200fc021001601cc040808d003e03dc0838322803f01ac049805902da023400f8385008612bc1e98600808701cc070801f05c206941c0829f00d601640b68081076e02d40648062803f024c040808d00e6041c01080e105c2015c2ba800b034e0024162801f027a010c023863907a60d42031c0591dbd010e004800b00e60384010801f027a02042ba8093034e0b84162865f00d601640b6808d020e0c542a084f3064a19e402181210f2e03c2021c08d00e6008407080090016007c09e8043071a058c05983a700c5010e04085750126069c03982e1058a197c010808d020e0c5403580e10a8213cc192862f0cf20024005801f027a01640b683b7016a15cc02b81a506262d8c0ad84af0b9602ec748872901920104021401f810215d404981a700e60b84162865f00d601640b683b7011a041c18a80b5004203842a084f309a60694179808f0d4e007c23683250cf22d8c25780c900822564780401f810215d4049865f011a01cc08380570c720d440358059012605b4046807301c2161400f80f0812701cc170808d0042002c004810701c20c542988147027e023c1cf408d8102002c0398021099e0c540bd8320810301cc26283150a5a14e401f800b004200240a38241011e0164035808110f604e2040c073098a0c5429685390016008400481470046042c02c8073098a0c54296853900160084004814702ea127c0408023027e0cc422f80570aea0234241863507a60bba046c00b004201cc26283150a7200242968147004604fc198845f00d614dc01f824100b2015c2ba8639137e16e404980fb1e15020603984c509560c5202cc07300d6008401f800b0012016426283150a7214b412e8241028d016603980210016133c18a817d00b2007c1904073834a069c040814f011a01cc132808f807e023a046c07301620204035803f034e133418a8095014a161405180ab0cf202fc126808d06620c341c2835d017a12bc09c8f0a811b02040a78073044a02c47a1808d0211028e035802102fa028c12e40ab8102133418a8073029e0aec5d540a5899a0c540a7806b07361a2a04ac081099a0c54039814f00ae01ac0d2802507a61a2c34682ed017e02540528381070a0d741ac80b50c0212bc14f80ce814b00fc2ba8009061a02941c68331065e18e45db8784812b02042668315017e01cc0358021034e097405781e280e7002c010800900e6051c055808080e702040398094817f05ec01040b181621b4404040b18c2602040108151011202ae0bd8afc811b053c00584c9011a0c54241849d0d11023601084c9062a13cc2414081811a02ac0768575007e0d84010817b01021bf432f4081804202ac0bd8315011a03b40bb8057007e059c1a7816d00460b742638080811b02ac02b80210aea002c0d2817b02ee03cc18a84bf0932125c31982a502da024c05a808d210902ae010803f0016002404a813f028e0cc4186835701dd02560ce81b31309023606a81a5054a0ac4046899e80af00fc04a80570dfa14fc29880aa80af015c058802102f6)) (q (ReplayFast.packedGroup 6 0xec0064175814e1eec0ba4145a11e42cc0a28e5a834b181c10c40d7851e035a05cc0b90179068e0ee830a833f0304006419d82ca03d20cdc2e5207d064e147818f8562021a0c6c18d03b604444e2903a831b40e4837828f0239062e0049040831338140aa8f60830f1fa467041839db60444753417f82223d020bec59d0e49034620d80d082ef1fac6704175a06e41ac28e906882e340dc83581c720cd05be015802f1cc905b679e8f4102c23a9a0b4c29100d5059e30580ba825304a422c416387a639020b0c02f01f5044e08981c482b70ef4823415583b2044c4db4153805a29620a8c31b0cf5050e2cc8142829f030c044414b81860b6a0a3c1e50b6505160ec8d128287104c08f413987e632a209ac48b0711008601081431efe3dac09c8f6b0c1602ec09a4143828600847bf8f6b02732b4c09c414380423dfc0a181451f163dac0a38135826a3dea0a3cf6b00e6114c3a08f7b1e1e3e246008c4304a905167c58f7f028a3dac7bd8021026b027409a4145877e008459e81431ed63dec7878f891042382c23b83bd1f0611ec0c7414380423dfc7c0860f017605147bd809d02863daa0a2c0c314f9050e08c8f88827f00c4008c01114b104f62cd805282770a4405bc0d50aa5014e02980a3081a44b405b83b682733dec09ac0bf1e1d047e4fe8cad14b104660588791015e44142db40bf851e011a04bc03106b5015e604812280433dbc04b80571efe047c0108f6b15a602fc0ed80ad22223dec08484e11e3102fe7d78fb30b36138c08c8f16804300847bf81351ed6182c05d809d017d04d602b8f828267009c1ad411f8042015c7c18f6b0c0a01642c780bf83b63dec0848f0e812f3e0402b8021017e047c061860d10a6129423e846b012e13fa08fc0bf0042015c061860d10a6129423e846b06a21ac402c40bf8e16008204bc53106a1015e7b580571efe008404b811f15a63dec7c48291015a02fc8888386823f025c1de811f1ef904c6053881a823f19e43028f8d1ef63e1c78784e308260a3c89e84850cc60aac3f1822c812f182c05d809d077a3df404a811f1f0d015e0108f811ed604c404b860d00b23e247878853094a030c14b8056812f183402c847f012e2a842dd83a882633e0442984a5018611f41e58370825f00c4612412da252317c4404129a25202ca090c28f219d044e053879a80af11b423580570225047e20987e2823b0854074411b8fc6025208bc5991f0d036617880d882270bc4141411185e2085a087c2f10a9904261788226820f0bc43cf410385e20942069c2f101a50406178836c80ef0bc403b40ff85e20802043c2f1010d03f6178839680f30bc403c4009801245a207dc2f110f103de178819e81e30bc440640ed85e229fa074c2f114e50396178836e81c70bc432540e18012295206dc009236903561788326819f0bc45af40cb801221b204fc009013d03261788714817b0bc438940b585e21c62059c2f1149d02c61788836815f0bc452640ad85e220b2055c2f11491028e178856e812b0bc4417400585e20012025c2f10095023e00482ce811b00246a14089801243ba006c00900190156144884a80433dbc1788f7f004201547de8f6d0b363e5c04480b31f6102267bf80891f2e3ef417881d90b3602c2044c3d31c3101560108f6b00aa3dfc0478089011a166c04a84e303b6075c0ea8d0f1a223e4c78b8f9b05622134147842909160bdc17d8bfb081e1044200837e811b0bc47cc8fa11f660ac4245871f03b6044c4018887105d02267bf83bf011a384470d80891c1902361788f7f03b202342cd80a3059a29340418823225232e43d340a39f262f1c78b408f877a023c055848b014502ae178859b02a5028e05183d31c1d028e2cd81d9012b06547c78bc71e25023e04683d31c3501567b58021011e01547bf80af05e220bc41b90d70f221ef404a82b1038a076c78b8c291f5d02567c98f950d923c4202ac0211ed6023c7bf80551f5a3ea47c880898b36076c04440558042030c02a408f811e3dfc04a859b014502561788f991f760ac478e8ad314fd023e1788f7f011e3eb47c8859b0155023e00482f10c12291c2bb83d30b1e023c7068df905621e82047c00901060ac442c800c811b07640564081891604ea02ac12d183605a2010cf8b1efe3dac010808d011e002417884532342163c41790e501020efc02a40818102382a046c0211ed63dfc046809501760bc404e8f891f0620dc0ed8791148902563078fa91f56080c7c8408d80123e045238b7481030bc405a882e804300847c5406b85e2046a010cf6b1efe02f404083d3004101563a080551ef90086010808d05e2027404a8f7a8043002401091a10b1e0bc4229882f0e823df439c8f8680430f24064808d00d6384c0108e0c811b3edc70b8f950b2a0232064c00905e246842c7882f1c1602d686b80b4810301cc1e982f10102033c70b4081877a076406481e91f3a032c2458080819303247ca40cf9c1a0ac414883b50b323852035c1d900d607a478840c99c1603247bd40cb85e23e5470b8e7503b200b40cd8d12817b02f47c040c98522079a05ec0bd1efd02fe1e98e0a817b00241788a7b146220bc86b83d3016a382a05dc00922c102de24287a6816b07646898f7a8167076c058c8370f221ff478d40ad815a3e62057c59b1f663e640ed80ad978e) (q (ReplayFast.packedGroup 6 0x90c3d782008433003401381111e71085e004816320ae0034013848f042b1664838420781123a320f1c87d18a62ffa0e3c09f004105b6004903882c700ec81a80891d0a00b457c81a1016102ee0049056807b139407d4009817605b401e800902b600cc17e87eb03ce2a3a004c0bb038e05b401e815b00662ffc272808105fa11b43fa83d30752058c1f9887d0b1e3d04004828f00d6393a05dc03d0176056e0608020817705b405d8033060605162ef835a817705b40e3815b077a02ec0a241c783c605b401e81c7040e2be40198a4a840f08ec01041e788262db205dcbff08da0cd41d480bb1559078e0e3803d02da072442280050fea058c81e41c9806621120e3c3bd206505b681a83d302d9070e52f87ba83672cdc14c416d9e72390c147804503ce05b201ec03d007606ae01c800c832712b4578418789a6070a01ec021007a064c01d81870066050c17e8303039241da0c3d0351e720a3c1e98e43030e01aa0c9c3bd00424114019820b209900f601e802120aa00cc1059066817716642ca90ae807b00f4010819303561394019814505fa02043fa81c902c602ea0a2c033000a1c8c3cd87bb07a60ef4103863d0a3a05120d5c021032600cc5ff800508da1fd419a84e50066177c66883ee832700f4010803b030e0d6c2c780090325061e015818683170224742418781123a220b8c0891cd905b62c781e2807b00ec010903509ca00cc0448e85077a40cc04082230316167c81d403b80760084060803c82ab00a4744403d807a1a441ad8151804e003208dc027033d00f601d8021042a00f408d815104f200ec010905f20aa129468141518c7a05440cc83890f361214681817082a306ac0e3905a8237054413c811a8177420430580bb20ed046e82f80090b1e416c20d811a82a3122c0c382b10d1e1e6c3dd886b1a26434467c91170c9a075411e828d0e060c1402d81b2807b05540b68215007600c40cc879b0f76085c002868f00b608640b3803d043e0a4462680e9021e0ab40ea81db1ad2054210fc1c920f100f601e83088433040c84042178d1e0ac40c78d13222e434414681d503b608f4182805b1ad206ce3e4857c82ab05b410a803103321e6c0d982170792055401e800882ab393c0aa9080842f00c40028207a0a2182c05d81c9209506ce68981c703b206ca0b6c215007600840b6802901963a220d5c799220a216c67c416d8356416c0b683bf040d06ae053879b000a085c14880b10b1e00240d58309218106ae68981d9035505468678285055e054210bc0a70f761a3c074810f219e0a140eb81d5055e0c6c1828d571ab6313a10ad0351da607a6018818395f20d6a049c5df012d00ee01d80c3012505fe272803301f7104c35d4093812607a407d8ed30066060a07dc03b012607a401980fb02fe418c08888f482ff00cc00287f5061e05fc01980050fea0c3c83840fb8076024c07d81e8840315fc3e940fba07a00cc00287f5061e03ec48a41e9a06a07a477e81db1d5a1a44084419788262d3a0b0c7eb197d024e01d80c30125047e068905a812700ec08f816101263b6401980050fea139404081c902c63c343958f0882c7104c14341619dae024e01780050fd632fc0499054823f047c0b0816303b20ef401980a70f363bcc7738bff1a2611b477c83a904022ab20b1c3bd07a637c20b0c11f02c20ef401980c90e6e00143fa80d50f36076482384e517fe11b41d483f317ce0faa0b0c3bd02c5047e08f83bd1de1047e01781ab001e0ef410b403b8076047c0b08ed70066050c76f41898c1e0f34001847d0295058608f803b02c23b54007810d0c1e07b425184f108ce0dcc38b8b79070613aa0b0c11f007605846f88de91bde0ef43a98197178e37da0b0c11f02c206241df8ee71d563bd40ed87fd0f2229b477b418980660ef41058ef682c33b5c08fc219023e0584017803b000a1fac10f8cbf005e085411281d902aa06240888f69032e3d4a0c4c0a70f1e1ff40c44225805e085472381111c06065c704421f843e00bc0aa903c843f058471f416d82aa03ec72e411f82da00ec10c8415005e183c0ba811e843305840178e4302aa416a10bce5702aa42a20b6c3bd02c200bc82681551c8105860b0803b07a605b210ac0c921ae0ac40e38d13010e076c1478f6082db00bc059875b0c1e043410a8217094a214c235846d02da13c414787ad06e5085e83981111e89085601780c921ae0ac4689808703b62cfa103d0a901f642920c9cf390326417a0b0c3d32072058481e42038b3220c20efc3f318cd06ce82683c91c9506ae82283c91c8500ee0d58ed9007606ac13c9054835700ec0d58ed70366077c100c60b02e9077e01980a083673b5c01984e501023b8a0d5c03b035609e40f441ab807609e404940d1805e0342049c0930fa24164095905a81271f443dd810d0b3e40d404980090355024e049860704321b4c82f82f3182e212a0bac58f00b101860308f38807700ec56e817520aa0b6483241758076167c56e8309001205d201dc1b300763b5c0d3c6e7042500ee01d81a71dae06ce0d981df005e00143fa81e9061e0b6483b41e9a0ae058482d41df877a077a0f1c00920bd077e01780050fea4114187904c836700ec20483a908da2ffc0b3802f0e461eec03981aa834f10240d341aba06a417c28e905c834f0dac1d4403b821a) (ReplayFast.packedGroup 6 0x138c02680211f963f6c1048fd6809b01347eb417f82d20ef40bf81bb0056410a0ddc091037505fe107900082d30764048823b03b207340bf81d9002208f40488169155d05fe829801102fe056a035d03700d641520c5c1071fd503f658690348123058c56c40558bd20242008c1c3002206ac81b805520a900460c581c31e723d1c0b184e301fa00420c5c1c3048240d48218b0d09c60044016818a8483070c11f824104870ef4015424195b202fa11fc20f1fad070e0e190470386414c82284e31e6e3f3481981ab00420c640cd87bb0ede44cc0448e86838706ac010823f1fa2415479d906d206e00cc0e1819a847f06ac0108107039b05fc273823d0066073407d8f40839b07343dd819b145240f20bfd06102fe420a0ddc1bb212908f656c8f39017e40d211dcf37017e40ca113cadb044d08ae05f8f36844f3cec05f9036844308742e6420f820e089c1078fcf02063af2036c06d04f62d8a107cfcb03b2027c010820f04423f3a026cfcb03b20134107810d1f9e2ac4790859901120ef47e9822b1faa059c59e8fdb01b23f62115c42f1cf10136083804d044f0d347e6420f80d63fc2026cfd1009a3f740ec802104563f3a023c3bb008d01360ec8fcf009a027c1078fe11fce04fc75f420f80d63f7409f8ebc83b3041c7e641cf97ea03ba0b4c4130003138c0008c531221054e271815282af171433240d38052034a09ec41b13f9041e7eb8bef1f9d034e04c8a770191010e17f8042810711f41b8404d9fba165c7eb404389ce034a015c019077e00ac021404794a22ff2021cacd0586259a015c2530586083c3d24019877a0064004802b0b3642242cd80090562010c0ec804d1e8d010e00483bf1ca100ae0158019077e0d6c0138033008607640848ab70019010e73181db02123822015c0190562020c00c83bf1c8e0c1c6ff40198032404c00c8bb1017e3d1400cc3bd039e011c0b4806b077e0064147810700560a3c05180b1044e0424021912d0f2200840f282ab02ae3b3c13a87a6820f00c4083813d205900660e7804702d200ac03580a3012a1cf4896882b1e661e9c24489f91e621e9c242842b09c60edc20685830b02000428584390031073e02381cf02c602fa0e7c04702c601ac0d6802106b608e43e380ca808f073c0238169077a2dcc08481e52015073e7978047839e0a3c03580470b7a163c2cc8863061241fc23b8c3f077a41c20e7c3bd039d08e60168e6c839f3cf40b481e5039e0a442de884119f9073e0b481e51e862cf479f830b1e8105a60e7823900d60a3c1df8e2d02d216f423b8863187e0ef472341cf877e37fc14781090086074c15581cf1c5908e61df8dfe8453166c728420985fe1a8a09fc4e3027d07360198722832700b46f241698b3630747268b3d1ca1056617181cc80d70d347e8834d00aa08e4804834d077e39140ec806b15123cec5e3804d20d60aac0c9406b82b201aa02ac34d1fa20084114834d077e00cc8048e4502d200240ec90690a0241b41538adb000a02cc27482ff110a44143508b51222e0d1c361820900aa41aa114c22900420d340198f3b016f0a3c05b4239869a3f441a68af5046b02fc79d40d988ee0a4c06c407980f2192404342038832080a04dc33501360692116c7bd0e4d08ae2cd81ac84530d347e8416d806605b2113c0ad015e4444882834702af3f2481681571c79089615a83b6844709dc74b4127960a049c1db421f97e641720fcc1f90371085e1098020842b074c1854207819e02c200dd043003640f2100c0291ce107b679c829320b90716053878f0f76216c2a841bb817e3d720d7c5df035302fc79c419b851e0d1a0c7d105015d063605f88f483130a3c01782ff02610176158805d0c92010a0b9c1bb129206f20b8c18f0c92344a0b6c35b02c716642cd908282bf166c8444125805a00c47324101839a074c07f40cd8a0e05ca02dc0c3031100ee0198b08801306a4004402b8b361664818401b814e0402004c0090036415c015801b001200ec02d8125018a03340a19070824b049401040f3894a214c079846d0f590496015801b00120492015c01b0012016c307802b09ee07b482440cd805a081a015c05b0c1e006c01580090076008401980bd0eaa3cf4147818f018641240f684a3094213c4232846d223a033202dc1630037016c00d8f3882231214155815e80b700ac01d806900b6087a00dc01b00560544088401b803623d400d816d018641520b6c15b005600cc08840fd805a05c2015c02b035e03140108a6701bf060c81a402b81be06bc0b6803b01b600ac01040df831600ea015c02b03b6002479a80fd0f1e063406f819a835f006c81b41638036002483140cd81123a7a05dc4410655026e23689e8803702ec0b1803b00d2026c066815b0066006c100412580660bf43f581e720e1033605d816300120854571409b807600240b180bb042e01a43478f3503b6072405380b3021e1e3c3cd8a290eda0a540d7809b038a211412b834b09ca2ffc12180cd0f620c0409242199222314c4344217920208565ff846d0752085455640bba06a058c05d81db1e7204243fe878f0f1a1d748969105111a035c23684770bbe0cd482e416382c6086410b803b00d2006c10fc2010066071a10cc0bb0432058a100c1db021e029c145828d0f1e1e6c41f8a29035e026c0e28257055e)))) (q (q (ReplayFast.packedGroup 6 0xb94010835b0fa21eec3c785a3012642f46d98daf216e0a445f28c4d03c20d1c0d882f905ea0b2c0be409381a20082026c019008201340628b6b004e0512026c04d014602c40728807145901360268101165101060498ed90032018404b809307a6010404d8653012a439476f841300023b943288d2b1dc5026e08d86270d96025487280ab0fe20fb41f983a9079a0ecc6958485013627d477180c102f6057204dc6cb02323b82020c021034e0084272803301f608646698f050b3613643288f0d0916116c40190e510ca34ac208840f017e3c2c020809a817f0a44335831108e611bc32340938032025c0498af500ad024e0498031000a10543f58d2b0062082c1ad81630ca2420204bc0971dad02de0b78eb2812f025c0468097003202dc01080d1216a01ac05e8755000a202c52f87bb08120ea4236802101a2035c7ab40b7804200bc0a24097803241540aa800506b605dc56c858f1696417a035c02f004101860308ed300c207a481a806180d6018404b865306b6023409240979dae018600c827900d6018456c80b680c301840358097016f0d6c0148e89021a223406540978b1e1a3c30981c280c3025c0308ee11dae04642cd8ee506061b9a04bc019012e01ac03080b7052200c408683ab00ae0664074810f010e166c3dd801d04be0b2c1c48be5090a0c6c1a18d0301f902de00c809700d6018401880c5016e066410f8122816f050c83f409780c2006482e80b700523a24070806a80c301ac0308ee11dae04ec016808d1cc90186035808d017e00640358061052204341d580f700620664074810f010e1eec12f82cb17ca0d0c18d801d012e166c07ecd850cf503de7448029016f297c41440618d1e0a4408683ab01ee02dc328859f0d1e3a2482a905f0052018205bc68f052204341d580b701ef00c40cc80e9021e021c3dd886104be0b2c5f2831b0686007418287c90c3a1f4a05bc2911d1202dc82c40bf817e006407b905d006210548349087043e29d207bc0f70812194483486e5210903de82e9079033204ac83f40bf803202fc834905d210e3a4c10f841502a502fe72680bf0ca241a482e8135210902fe83c8e9301ee0fe482e40b780520472035c06b1ef601ac769806b0032034481e406b80d600640058ed680d7006401080bf016e03943fa802f00d603943fa802f023e1054172813907d902de00c802101ca1fd401780fd00d704fc03580b71e8d04fe83081891e7103f607e80e502c103f607e905a817f006405f8020820702441ad41018fa21f3a07ec68f005e0d6c2c7859920aa2d2c030905e817f1f443dd878f10421542035c41503d500ae2749132803308fc0158ed5003200ac5888097208900ae0158ed3069a01ac00c802b017e03f409f903481ab40f4078903a817f00ac00c9042805700ac1de80d4817300a405c402b877a00ac0e28027005e223400640b9813202e200cc019206602fc00c8ed3206a211401880050fea0d3481b830f207902fe00c9033003240d41a68ed3206e40f4519802101960ef47428af9207a00c41df8e3f1f9640e403681e50b6640ec59e859f02ce40fc820810104060fcc5e7401980323af47e781031fad006605f8147077a035400c858f005606a200cc68f1696298c00c8ac1027600bc44640bf847e02fc0a3ced51e6e092c82240bf817e090c79c40d580563b5a05fc151016d020620c80d280e32fbc81a403d802201c4181803d010200442ef80c5042d020600880710c1e00f40d5802102ea084a038c011018600f40d5816d004100f6008803d060640d4008834d037601c201ec03d01860042038c1071fd100f67e790350bbe02c43c890591e7202241478b611d110046040801100e2059c05f823f007a006457c81ad038d02fe008807102ce08fc008803d00e22cf482f903520ba0a442de88631e7211dc61f83bd20ad01c6038808180d600f2038c03d077201c452883b080e300f4038823f0bbe020400c81ad108902060d7903480e300f411f808901020efc0389035207240f4742903b028e38fa040c03d047e01c401581ae80e30ef401ec03d206e00f406a818b20aa2bd40c6403d81aa01c481e9033206a2114533803c80e3076406a8071209a05a48224071802202fc0ad865100e202044398f388103004405f815b0ca20a3c0b5859900661394040416b8b461a3c82f848b034a31bc4008755222220940b541a58b3e1a3c0e14071821a02ac05187f1225a029482f8f3900e22e1c17981a520b9070e5608a62817f177c05580a30fe244b405f80a5035102fe05f87c6814b15ac27281de80e302c405287bd050a0a3c7ad80711eb1049e2cf8607066a1b4c57289f481ab035481b80d50316419c82a85990469035606a81270112060e0c1802d1d09049e81a80d581aa4114093904d02d3166411540d5802203540b481ab02ce008401984e501f60206040908082d30354008816701aa041c82f8169002105fe23b8f3880c3298c0308ac082d3167c3478f39051e298c560885d170d035608381af0bbe02fc051808904720352093c20f1fd901367c385911f0900460268011044d01367e8801182fe00440b48091009a049c27183bd005640f40e481f6824f05fc0088169159a049a0ddc0910351049e09380c10a020084153903520b6139c17f8c0b0dc6417a026c01102d22b340bf81691f9e) (ReplayFast.packedGroup 6 0xd3460e8be900b5000e001800b81aa009c0e4800c800b004c0338023001600142ef80f2800b002c822801b0026001403781d300a6181402c85a10cf2181437a805702221982011c00b2069001600590450026177c005801b20ae416c82c85ef0046068c76b8e43012a00d40548031000a21240c0823700a9001601581b7000a0a740de406f836606e202bc6f50209014e0ff81b701d206f40fd82a880930b040db8af6807f104c2314031815200d405d91028027004c00190348027000c81980310026000c81e403180063a12015c1fd0535006e0268067003640d40f68f39006241542ef905d08ee00ac076821b007e0aac15884850cd2157c82f40318062013403385de806301341a6801b206a417479c81ed029e3b5c033905901da0ac482f885308da11f4015814b079602fa00dc04d00ce177c00d804d01622fa43af80ce803701340058067069a00c4594801b1e7500c602680670bbe013400583bf00ce0ef4044834d016202b4411809f0092033c51d80331f0e2b8c2f782d48017014c026806700161ddc76a8031040d002e02680670bbe014c02b800a80a7014c037804d00ce177c070406f809a019c2ef809f0162028c3f480cf0066079c7c3405b9c8a078c705404980923912029c14f0099013e1c98cff02e50136001818320690126051912d1c9a0814705402d9efe00b47394043899e042a020c0fb1d4d00ae82e906120b21b142c9870d0159001618981b703f1000e00183bf0009006e0f180fa802f139c0964005800a000c015801b0082177c01d80b30eb60bf4431880b00c6168c1e6804300923ce47448f7f01ae415400b808103da2072024c2fd1016065c7c38af5150a11b419a808108ee3d02021c0b30eb6029c3dd8adb011e03e4111821f052611dc4938621185204c488e82af016d00ae002803b014200aa00bc127066a0bcc4fa8017180d00ae0018e87208a010c7be8f3700b60c6482980e30ed600aa021cf7d208a078c823401f9762417a002c0050bbe0014001801f0083016c048401f821a006c04f80c500c6030400f806f20bd007e00d80c5016a1d1c053879b003e3a2476b80790556034482d81c1027a106c5cd807a803f006c06282fd10c6202c2d1819700c202443488af51e82007c03c907f0526249c23b8621055e02dc098401ba08a166482640058162027c0628004802f1bcc0c340158076036c0624003800638fc0018015002e0d347208e430326065c72540179c86379400b8e450326392c2cc801b1c9e0ac403c8ded013e06b4705401b82ce19b43808e48802f390472580131c8500560018015002e37fc05e80a70eaa1e6c3dd80c302e229f47278e4d052630a4155804e802b000c00a80178326390a00ac0031bca00547228e510082014c72140159c8a37fc72880431c1639147208e51013e37b40978e42802700b40cb40038026000c1a6801b206a3cd4742903f206e11dc0168bff000a02f400b8f7b0e7e134c04f8ed3013202c41f283e100ee012c02481650422052418e81408027000c00d834d002a031400280a710161e6c0b8804d012e3b8c835905f1d2a3d148428079002e31bc242835b07ca004a026c015018a029c3cd81710136031405387bb06b6088c07c821f0e3619b425680f7185100561a680fd000a029c081880b0f3605c404b906b20be3d1484282050195000e00190351d0a40cc01681972079000e00180c5014e1e6c3dd801500fa021a00ac0c5009a41147448ed7002a024a026c20b1dbe41340388e908007006c0268101000a1fac04f808100063cdc79c81e71e81000e053879b02e21eec05e8755052630a415580031efe3a2482f911d009e11dc82a4003814e1eec61482ab05261e6c0b880bd0eaa0014405800304160292001cf8b1d2a081488e906b08da183c0618002814b3e1c102804f20cd020600287eb209e41740f3907e80e300541c4404d8202040a00dc071003640f41a690371d0a40d402680cd013e3b4c4cc8080803701c400d8101014e1e6c00287f51016018c1a6809720d6420482f83bd0b32039405280cb813e3e2a04bc1670289006e04b8e85020e006a038c07102020512039ca710196419482c809f03c63e12038c073207a01c48194107805a40d2039c073012f04041ad8063011f163c04780968203031407ec09f007503ee04f8f0e81f33d1c2cd8f38804b06e43f68751004901d603a835a81ef103400940f380ba417a074c1b7037103968398e4f1dc6064484040e1a08e41140f1809f1ef9037e2ca819480df2bd42cc806f2101035e82a806f20bd034e0198fce81a3416c4db8ed6819b40d40f18f7a8197412c83e906520b204bc76e403b979600ec7bf40c5824a055476b40bfa0ae4114011905a816f0c7c0664075816e00be0178200807b00f400c401180220062027c0c301e500a61df804e802f06844058926802b121415580bd0e6a02d43a38099002e00540e080f9033a01d2009c2ab005202f439a809901a601dc0e081651656004a04dc35b012f057c82f4093827a416a020c2291c85006600c8041020d018674485991d21010603080411da50186020806080d700140bb40618466037a026caf92069010602680190082002a026ced70083006413c801900c2010402680c516d6009c52f80a300b62b62026c01900c20f4c020804d00d6008407280b115b2)) (q (ReplayFast.packedGroup 6 0x82005d03500020ef41df801500060304010801b0066034c79c80130f1608ba000c001000f001c002804e8003001c0008049206900060118009000e000479c801920c10006000800a800f030400380031ef63c3c5588047008a076c70583d315c5001e5598005800a001c0619047000a001c005c01f1641001e00380c30022210c5a9800b001e005c014400f804a00c400740258186004442181ef03e22d4c1dd83b9077e00b2007c0c300223b7442181d3077e392405c8e8e8017030c00881f520c6030452980c320d6030c00580111086074c01e888a8017030c008884316a6001c007800b20c9001e00380c3002207d454c8055151d003e5b380410051001e0028007001e413200fc0492089003e0618011077e210c1dc83bb16a607c40f7800f005a005e5b3803b006d003e061801110862d4c01480c1004d001e2d180c3002207d40038017001e00940158381070a08c40dc801f048e0604171402b8056005c00785a3004a030c00881f5000e07440738159003d00ae06180110b46003c017802b10862d4c014402f849e2f5c461402b818600442d1800f00a6091418980c300221fb40e980c3002207d4002830b2091003e00b80c3002207d4003802b005e2d9c0208a650e3a00dc01d800f05861e94163833700960f642ac84990abe055a01dc0c300222994003884300a20eec163833700ca017c04282d2806f030c0088041022a003c0e880eb0449003e00280c3002207d401b8049215a42948458f51001e42aa01bc005018600440fa80c116363e6c7c78b31001e3e72017c0c3002207d400fc0551db5005e06180110116005c03480c30022007c42183b9077607c40f78b53005b0b2415f804d17ba03d200fc01f00d203043af80f0803f00148224017818200bc0784005803e015c002801720c10016061802d20aa015c0218057005a139c01b817f006a417c81a905d0c0a0012016c01700ad007e01f802d20be007c0619055005b030c01680c1002e3e02016cbef007e00b40248aec805b122c0168059007500b6060806b0dca037c01684091f690166629814c804b030c00881f300fe179c012919f01ba072a01fc7a503a6045411b80c3002219440fa803f00ae012482d90590616415a02bc0c11efe2fbc7c3403f818600440fa80c315324194547803f20a900ae061802a80ab0854421405387260e2c1188570803300640cd404f8092401a026c38106c2220a025c4050a31003e00780d8800b003c0024049801e078a022c00f0089011e00781088087003c135403d801e03fa01dc00f171500e600781ac806f003c4884035801e02ba00cc00f031d002e00c884300160ee41dd8b53062a061425482bf01e900c600a801900ce0312013c00f00e9007e0078194803b003c0994017801e084a00ac00f06b5004e17f9060801f003c00e80130122177c5bf80310806005400b84090076007c822806b20a9007600980910bbe2dfc0188403002a005c204800f0076166400f904d00d62bd2009c5df0062100c04880150022004a00ac0c30296125400a4013806a004a00bc091003a06fc0018016803b177c0188403069a10241f9801d074e0eec19a83150952004c0088843076e0ad401381bd042201840258690804f06d40134017802e004a018c3a9012200c401a8037007200448034039a00e07d42ef806700c200742c7884300da074c0f880b904422d9c76b4037806200d4236800f0bbe00e4033811715ea00ec01b40398b32003c008802117fe409201bc4e5025100c618185de804f177c2c78571037a07d467f82a30dae0122007c00f047e009c0048090804f003c01e8012801f067c0188037003a003c01c83bd02e60a24001803120060074013813105e6021c1558adf006e177c060800f008603bc09b8179158a0874027820d037100e6001803115be009c2ef8b270072007c03580468073000c0188adf16fe177a018c5df0b1e07d442181ef00720afc018804c8073210c0f781f5006e177c060858f007203bc0bc821d009b0b1c0de83390093173c58385ca807300dc00e800f008500de01b81f1192900de0cf80c1006e0acc2b882110072009c0018ec9200e3a0400e80990192012c39b83dd00ee05940e7404796024022020cc2d057203a200ec01d006b006c048401d802600742cc8e4b011600f2018c2b3057e087200ec01d002500ae0458010803b00f40458e42802b183c04184668027403c2cc9006801730b410e81b9037a0a741634001802a0004005801500060d6c019808d004100060118015015a44440008f3b008a1ff472281db07a6418a000c015000204041ad4001802a078c00d8001011a3e32000c12f0082005400d80af220a008c09082af06b604240ea81d703b610ac23a91290f4e121c259846d002602ac41a83ab003a00041d48413081e0f7c20487dd229e01cc38285ae8047000c11f401b8006005e004823e802b000c2cc816300123f5a009c2f7051a0a12005c01506b5001617f80168007013403380030016177c02e40038006002c82f800500360132005d035000700141de800300ce0132001c0130066000c005800517d20274058801b045a3e2a009c00300160014009806320e6006e00d802305560af402440138006002c00283bf0036004c0ee806302260aac16c907b0047181433684ad0882199c02380c68027) (q (ReplayFast.packedGroup 1 0x3e0400080c31e7600040619037000a000c00080c31fa2001401a91050002030c004819b20d900160618001000a4022000c00700060004060800b0072) (ReplayFast.packedGroup 0 0x3a003400080c10186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36367 : (runProg 6 (evenMask 217) (s36367,get4 s36367 0) p36367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h101 h110 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36367 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3697,(R Z7563 u119 119),(R u1 Z13 1)⟩,⟨Z1031,Z4642,Z1031,Z1031⟩,⟨(R Z1950 u34 34),Z5741,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2891 u119 119),(R (R Z6753 u74 74) u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z334,Z3870,(R (R (R Z7683 u21 21) u85 85) u119 119),Z334⟩,⟨Z1255,Z4930,Z1255,Z1255⟩,⟨(R u98 Z2176 98),Z6012,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3093,(R (R Z6959 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z588 u11 11),Z4147,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R Z1488 u21 21),Z5192,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6230 u74 74),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3264,(R Z7154 u119 119),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z767 75),Z4378,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1643 96),Z5513,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z6489 u21 21) u85 85),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3464,(R (R Z7427 u21 21) u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3759,(R (R Z7608 u101 101) u119 119),(R u100 Z186 100)⟩,⟨Z1137,Z4698,Z1137,Z1137⟩,⟨Z2010,Z5815,Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6795 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z3886,(R (R Z7727 u89 89) u119 119),Z372⟩,⟨(R Z1355 u89 89),Z5061,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2229,(R (R Z6056 u21 21) u85 85),Z2229,Z2229⟩,⟨(R Z3130 u57 57),(R Z7027 u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4202,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1530 32),Z5261,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2406 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3325,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5562,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u119 119),(R Z6585 u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119)⟩,⟨Z3512,Z7460,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z262,Z3800,(R (R (R Z7641 u21 21) u85 85) u89 89),Z262⟩,⟨Z1168,Z4729,Z1168,Z1168⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5848,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3006,(R (R Z6820 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4030,(R Z7815 u101 101),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u75 Z1405 75),Z5097,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6121 u21 21) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3157,(R Z7087 u101 101),Z3157,Z3157⟩⟩,⟨⟨Z667,Z4262,Z667,Z667⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨Z2453,Z6428,Z2453,Z2453⟩,⟨Z3375,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z941,Z4490,Z941,Z941⟩,⟨(R u100 Z1850 100),Z5597,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2774,Z6648,Z2774,Z2774⟩,⟨Z3566,(R Z7490 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3848,(R (R (R Z7666 u21 21) u85 85) u101 101),(R Z295 u66 66)⟩,⟨(R u32 Z1215 32),Z4825,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,Z5879,Z2116,Z2116⟩,⟨(R Z3047 u115 115),(R Z6870 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z4086,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1445 96),Z5144,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,Z6168,Z2311,Z2311⟩,⟨Z3211,(R (R Z7115 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z721 u110 110),Z4322,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1604 96),Z5414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,(R (R Z7279 u74 74) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1002,Z4590,Z1002,Z1002⟩,⟨Z1879,Z5692,Z1879,Z1879⟩,⟨Z2802,Z6710,Z2802,Z2802⟩,⟨Z3642,(R Z7515 u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R (R Z7571 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1038,Z4658,Z1038,Z1038⟩,⟨(R u98 Z1969 98),Z5745,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2927 113),(R Z6762 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z341,Z3874,(R (R Z7687 u21 21) u85 85),Z341⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨Z2201,Z6026,Z2201,Z2201⟩,⟨Z3101,(R (R (R Z6974 u21 21) u85 85) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z601 75),Z4162,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1508,Z5213,Z1508,Z1508⟩,⟨(R u48 Z2352 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7163 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z4394,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5520,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u100 Z2673 100),(R (R Z6504 u89 89) u101 101),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3489,(R (R Z7431 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,(R Z7619 u119 119),(R u1 Z195 1)⟩,⟨Z1141,Z4709,Z1141,Z1141⟩,⟨(R (R Z2026 u101 101) u119 119),Z5824,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2982,Z6803,Z2982,Z2982⟩⟩,⟨⟨Z380,Z3982,(R (R Z7772 u101 101) u119 119),Z380⟩,⟨(R Z1359 u74 74),Z5066,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2233 75),Z6080,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3134,(R (R Z7042 u74 74) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z648,Z4218,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z6380,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3331,(R Z7210 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5569,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2749,(R Z6602 u101 101),Z2749,Z2749⟩,⟨Z3528,Z7468,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3820,(R (R Z7654 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R Z1195 u85 85),Z4734,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z5855,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6824 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4041,(R Z7845 u119 119),Z472⟩,⟨(R u32 Z1414 32),Z5110,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R Z6127 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3179,(R (R Z7095 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z671,Z4281,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5335,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2460 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3392,(R (R Z7239 u74 74) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z967,Z4502,Z967,Z967⟩,⟨(R u100 Z1854 100),Z5628,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2781 u114 114),Z6664,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3589,Z7500,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z300,Z3855,(R (R Z7670 u21 21) u85 85),Z300⟩,⟨(R u32 Z1221 32),Z4900,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),Z5934,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3052,(R Z6897 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z551 75),Z4102,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1452 96),Z5160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2315,Z2315⟩,⟨Z3232,(R (R Z7120 u89 89) u101 101),Z3232,Z3232⟩⟩,⟨⟨Z739,Z4338,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5455,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2485 112),(R (R Z6471 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,(R (R Z7288 u74 74) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z1010,Z4605,Z1010,Z1010⟩,⟨Z1892,Z5704,Z1892,Z1892⟩,⟨(R Z2810 u51 51),(R Z6731 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3649,(R Z7531 u101 101),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3715,(R (R Z7575 u21 21) u85 85),Z158⟩,⟨Z1095,Z4670,Z1095,Z1095⟩,⟨Z1988,Z5750,Z1988,Z1988⟩,⟨(R Z2942 u89 89),Z6787,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z348 u67 67),Z3878,(R (R (R Z7708 u89 89) u101 101) u119 119),(R Z348 u67 67)⟩,⟨Z1316,Z5041,Z1316,Z1316⟩,⟨Z2217,(R Z6036 u74 74),Z2217,Z2217⟩,⟨Z3107,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z621,Z4173,Z621,Z621⟩,⟨(R Z1516 u85 85),Z5236,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2362 48),Z6327,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7191 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4406,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5529,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2682 49),(R Z6524 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3496,(R Z7437 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3769,(R Z7629 u119 119),(R u1 Z207 1)⟩,⟨(R Z1145 u85 85),Z4715,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨Z2991,Z6809,Z2991,Z2991⟩⟩,⟨⟨Z386,Z3998,(R Z7792 u119 119),Z386⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3145,(R Z7050 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z653,Z4234,Z653,Z653⟩,⟨(R u96 Z1548 96),Z5281,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,(R Z7221 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4458,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5577,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R Z2756 u50 50),(R (R Z6614 u101 101) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3538,Z7477,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z277,Z3827,(R (R Z7658 u21 21) u85 85),Z277⟩,⟨(R Z1199 u119 119),Z4757,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2076 112),Z5864,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,(R (R Z6828 u21 21) u85 85),Z3028,Z3028⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4050,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5122,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),Z6148,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,(R Z7103 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z679,Z4294,Z679,Z679⟩,⟨(R u32 Z1580 32),Z5368,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2467 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3397,(R (R Z7257 u74 74) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4526,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5649,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R Z2786 u114 114),(R Z6676 u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3613,(R (R Z7505 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z314,Z3860,(R (R (R Z7674 u21 21) u85 85) u119 119),Z314⟩,⟨(R u96 Z1236 96),Z4910,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2140,(R Z5964 u74 74),Z2140,Z2140⟩,⟨Z3074,(R (R Z6934 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4118,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1463,Z5171,Z1463,Z1463⟩,⟨Z2333,(R (R Z6204 u74 74) u101 101),Z2333,Z2333⟩,⟨Z3236,(R Z7137 u101 101),Z3236,Z3236⟩⟩,⟨⟨(R Z747 u11 11),Z4354,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1630 32),Z5480,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2515 113),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z7412 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1017,Z4618,Z1017,Z1017⟩,⟨Z1897,Z5721,Z1897,Z1897⟩,⟨Z2853,Z6739,Z2853,Z2853⟩,⟨Z3665,(R Z7539 u101 101),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3737,(R (R Z7584 u89 89) u119 119),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R Z1119 u21 21),Z4682,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1993,Z5794,Z1993,Z1993⟩,⟨Z2962,Z6791,Z2962,Z2962⟩⟩,⟨⟨Z354,Z3882,(R Z7715 u89 89),Z354⟩,⟨Z1333,Z5057,Z1333,Z1333⟩,⟨(R u75 Z2225 75),Z6048,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3120,(R Z6987 u89 89),Z3120,Z3120⟩⟩,⟨⟨Z632,Z4186,Z632,Z632⟩,⟨(R u32 Z1520 32),Z5253,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),Z6344,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3321,(R Z7199 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4417,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2693 49),(R Z6572 u101 101),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3503,(R Z7443 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3793,(R (R (R Z7637 u21 21) u85 85) u89 89),(R u65 Z231 65)⟩,⟨Z1154,Z4722,Z1154,Z1154⟩,⟨(R u48 Z2044 48),Z5833,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2997 u114 114),Z6815,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z401,Z4017,(R (R Z7808 u101 101) u119 119),Z401⟩,⟨(R Z1385 u11 11),Z5083,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2254 48),(R Z6104 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,(R Z7078 u119 119),Z3153,Z3153⟩⟩,⟨⟨Z660,Z4246,Z660,Z660⟩,⟨(R u96 Z1558 96),Z5293,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R Z6408 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3353,(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),Z3353,Z3353⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4470,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5583,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2764,(R Z6628 u101 101),Z2764,Z2764⟩,⟨Z3559,(R Z7485 u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3831,(R (R (R Z7662 u21 21) u85 85) u101 101),Z288⟩,⟨(R u32 Z1206 32),Z4778,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5868,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3035,(R Z6852 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z485 u2 2),Z4066,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u32 Z1431 32),Z5137,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,Z6158,Z2305,Z2305⟩,⟨(R Z3205 u110 110),(R (R Z7111 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z697,Z4309,Z697,Z697⟩,⟨(R u96 Z1600 96),Z5393,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6462 u21 21) u85 85) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3415,(R (R Z7269 u74 74) u101 101),Z3415,Z3415⟩⟩,⟨⟨Z992,Z4538,Z992,Z992⟩,⟨(R u100 Z1869 100),Z5679,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2795,(R Z6692 u119 119),Z2795,Z2795⟩,⟨Z3617,(R (R Z7509 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3864,(R (R Z7679 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R u96 Z1244 96),Z4921,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨Z3080,(R (R Z6947 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨Z1478,Z5185,Z1478,Z1478⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6216 u74 74),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R Z3258 u119 119),Z7143,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u75 Z762 75),Z4366,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1636 32),Z5502,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2628,(R (R Z6482 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3456,Z7422,Z3456,Z3456⟩⟩,⟨⟨Z1027,Z4633,Z1027,Z1027⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨Z2879,(R Z6749 u74 74),Z2879,Z2879⟩,⟨Z3672,Z7554,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3699,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u1 Z14 1)⟩,⟨Z1035,Z4645,Z1035,Z1035⟩,⟨(R u98 Z1962 98),Z5742,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2892,(R Z6755 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z335,Z3871,(R (R (R Z7684 u21 21) u85 85) u119 119),Z335⟩,⟨(R (R Z1278 u9 9) u57 57),Z4932,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6018,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3094,Z6966,Z3094,Z3094⟩⟩,⟨⟨(R Z590 u11 11),Z4154,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1489,Z5197,Z1489,Z1489⟩,⟨(R u48 Z2349 48),(R Z6232 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7158,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4386,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1644 96),Z5514,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R Z6490 u21 21) u85 85),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3465,(R (R Z7428 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3760,(R Z7611 u101 101),(R u100 Z187 100)⟩,⟨Z1138,Z4701,Z1138,Z1138⟩,⟨Z2021,Z5816,Z2021,Z2021⟩,⟨Z2973,Z6797,Z2973,Z2973⟩⟩,⟨⟨Z377,Z3931,(R (R Z7729 u89 89) u119 119),Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5062,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u75 Z2230 75),(R Z6060 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3131 u57 57),Z7029,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z641 u9 9),Z4206,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1531 32),Z5262,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,(R Z7206 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4434,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5563,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z6586 u119 119),Z2734,Z2734⟩,⟨Z3514,(R Z7463 u101 101),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z263,Z3806,(R (R (R Z7642 u21 21) u85 85) u89 89),Z263⟩,⟨(R Z1172 u21 21),Z4730,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2064 112),Z5849,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R (R (R Z6821 u21 21) u85 85) u101 101),Z3009,Z3009⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4033,(R Z7833 u119 119),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u75 Z1406 75),Z5100,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2274 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7088,Z3158,Z3158⟩⟩,⟨⟨Z668,Z4266,Z668,Z668⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),Z6432,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3382,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4494,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u100 Z1851 100),Z5601,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2775,Z6650,Z2775,Z2775⟩,⟨Z3572,Z7496,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3849,(R (R Z7667 u21 21) u85 85),(R Z296 u66 66)⟩,⟨(R u32 Z1216 32),Z4848,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2121,(R Z5887 u74 74),Z2121,Z2121⟩,⟨(R Z3049 u115 115),Z6872,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 Z545 75),Z4090,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1446 96),Z5145,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R Z6174 u74 74),Z2312,Z2312⟩,⟨Z3222,(R (R Z7116 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4326,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1605 96),Z5416,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,(R Z7280 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1004,Z4594,Z1004,Z1004⟩,⟨Z1880,Z5697,Z1880,Z1880⟩,⟨Z2803,Z6712,Z2803,Z2803⟩,⟨Z3644,(R Z7516 u89 89),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R (R Z7572 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1039,Z4662,Z1039,Z1039⟩,⟨(R (R Z1974 u101 101) u110 110),Z5746,(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,⟨(R u113 Z2930 113),(R (R Z6781 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z342,Z3875,(R (R Z7697 u89 89) u101 101),Z342⟩,⟨Z1309,Z5005,Z1309,Z1309⟩,⟨Z2203,Z6028,Z2203,Z2203⟩,⟨Z3103,(R (R Z6975 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R Z617 u74 74),Z4166,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5217,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R Z6320 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7167 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z4398,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5524,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u100 Z2674 100),(R Z6509 u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3491,(R (R Z7432 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3764,Z7620,(R u1 Z199 1)⟩,⟨(R Z1142 u85 85),Z4710,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5825,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2984,Z6804,Z2984,Z2984⟩⟩,⟨⟨Z382,Z3986,(R Z7773 u101 101),Z382⟩,⟨Z1360,Z5067,Z1360,Z1360⟩,⟨(R u75 Z2234 75),Z6084,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3135,(R Z7044 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z650,Z4222,Z650,Z650⟩,⟨(R u32 Z1535 32),Z5266,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z6384,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3333,(R (R Z7211 u74 74) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2750,(R Z6604 u101 101),Z2750,Z2750⟩,⟨Z3531,Z7471,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3821,(R (R Z7655 u21 21) u85 85),(R Z270 u2 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4739,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),Z5856,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6825 u21 21) u85 85) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4042,Z475,Z475⟩,⟨(R u32 Z1418 32),Z5114,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),Z6134,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3180,Z7098,Z3180,Z3180⟩⟩,⟨⟨Z676,Z4282,Z676,Z676⟩,⟨(R u32 Z1577 32),Z5338,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R (R Z7241 u74 74) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z984 u115 115),Z4510,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5644,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R Z2782 u114 114),Z6668,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3591,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z308,Z3856,(R (R Z7671 u21 21) u85 85),Z308⟩,⟨(R u96 Z1229 96),Z4902,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),Z5943,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3054,(R Z6903 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z554 75),Z4106,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1456 96),Z5161,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2316,(R (R Z6192 u74 74) u89 89),Z2316,Z2316⟩,⟨Z3233,(R Z7122 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z740,Z4342,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5459,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6472 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3445,(R (R Z7399 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z1014,Z4606,Z1014,Z1014⟩,⟨Z1893,Z5706,Z1893,Z1893⟩,⟨(R Z2813 u51 51),Z6735,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3651,Z7532,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3719,(R (R Z7576 u21 21) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨Z1112,Z4674,Z1112,Z1112⟩,⟨Z1989,Z5751,Z1989,Z1989⟩,⟨Z2946,Z6788,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u67 67),Z3879,(R (R Z7710 u89 89) u101 101),(R Z349 u67 67)⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨Z2218,Z6042,Z2218,Z2218⟩,⟨Z3108,(R (R Z6979 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z622,Z4178,Z622,Z622⟩,⟨(R (R Z1517 u85 85) u89 89),Z5240,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),Z6328,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7193 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4410,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5534,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2686 49),(R Z6528 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3498,(R Z7438 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3771,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u1 Z212 1)⟩,⟨(R Z1146 u85 85),Z4717,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2032 48),Z5830,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u114 114),Z6811,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z391,Z4002,Z7794,Z391⟩,⟨(R Z1381 u11 11),Z5071,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2243 48),Z6096,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,(R (R Z7070 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z654,Z4237,Z654,Z654⟩,⟨(R u96 Z1549 96),Z5283,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,(R Z7226 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4462,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5579,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2757 u50 50),(R (R Z6615 u101 101) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3540,Z7478,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z281,Z3828,(R (R Z7659 u21 21) u85 85),Z281⟩,⟨(R (R Z1200 u85 85) u119 119),Z4763,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z3029,(R Z6833 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R Z482 u9 9),Z4054,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1425 32),Z5126,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z6153 u119 119),Z2295,Z2295⟩,⟨Z3189,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z680,Z4298,Z680,Z680⟩,⟨(R u32 Z1581 32),Z5371,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2468 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3399,(R (R Z7261 u74 74) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z989,Z4530,Z989,Z989⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5652,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2789,Z6680,Z2789,Z2789⟩,⟨Z3614,(R (R Z7506 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z320,Z3861,(R (R Z7676 u21 21) u85 85),Z320⟩,⟨(R u96 Z1238 96),Z4915,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2142,Z5973,Z2142,Z2142⟩,⟨Z3075,(R Z6942 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4122,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1466,Z5173,Z1466,Z1466⟩,⟨Z2334,(R Z6208 u74 74),Z2334,Z2334⟩,⟨Z3249,Z7138,Z3249,Z3249⟩⟩,⟨⟨Z748,Z4358,Z748,Z748⟩,⟨(R u32 Z1632 32),Z5484,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2517 113),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,(R Z7415 u101 101),Z3452,Z3452⟩⟩,⟨⟨Z1018,Z4622,Z1018,Z1018⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2864,Z6742,Z2864,Z2864⟩,⟨Z3668,Z7549,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3739,(R Z7597 u101 101),(R (R Z166 u3 3) u36 36)⟩,⟨Z1121,Z4686,Z1121,Z1121⟩,⟨Z1996,Z5807,Z1996,Z1996⟩,⟨Z2965,Z6792,Z2965,Z2965⟩⟩,⟨⟨Z356,Z3883,(R (R Z7719 u89 89) u119 119),Z356⟩,⟨Z1348,Z5058,Z1348,Z1348⟩,⟨Z2226,Z6052,Z2226,Z2226⟩,⟨Z3121,(R Z6989 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z633,Z4190,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5257,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),Z6348,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,(R Z7200 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4418,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2698 49),Z6580,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3505,Z7455,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3794,(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R Z244 u85 85) u101 101)⟩,⟨Z1158,Z4725,Z1158,Z1158⟩,⟨(R u48 Z2045 48),Z5834,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2998 u114 114),Z6816,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z403,Z4018,(R Z7811 u101 101),Z403⟩,⟨(R u75 Z1394 75),Z5087,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2255 48),Z6110,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,Z7082,Z3154,Z3154⟩⟩,⟨⟨Z664,Z4250,Z664,Z664⟩,⟨(R u96 Z1559 96),Z5298,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R Z6420 u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3355,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4478,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5584,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2768,Z6632,Z2768,Z2768⟩,⟨Z3560,Z7487,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3832,(R (R (R (R Z7663 u21 21) u85 85) u101 101) u119 119),Z289⟩,⟨(R u32 Z1209 32),Z4779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5870,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3041,Z6853,Z3041,Z3041⟩⟩,⟨⟨(R u75 Z539 75),Z4070,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1432 32),Z5139,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,Z6159,Z2306,Z2306⟩,⟨(R Z3207 u110 110),(R (R Z7112 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z705,Z4310,Z705,Z705⟩,⟨(R u96 Z1601 96),Z5402,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3417,(R (R Z7270 u74 74) u101 101),Z3417,Z3417⟩⟩,⟨⟨Z993,Z4542,Z993,Z993⟩,⟨Z1873,Z5681,Z1873,Z1873⟩,⟨Z2796,(R Z6698 u119 119),Z2796,Z2796⟩,⟨Z3618,(R (R Z7510 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3866,(R (R Z7680 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z4922,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u34 34),(R (R Z5981 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3081,Z6953,Z3081,Z3081⟩⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,⟨Z1479,Z5186,Z1479,Z1479⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z6220 u74 74) u119 119),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨Z3260,(R Z7145 u101 101),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z763 75),Z4370,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1638 32),Z5505,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2646,(R (R Z6484 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3460,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1028,Z4634,Z1028,Z1028⟩,⟨(R Z1945 u34 34),Z5731,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2882,(R Z6750 u74 74),Z2882,Z2882⟩,⟨Z3675,Z7555,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3701,(R (R Z7569 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1036,Z4646,Z1036,Z1036⟩,⟨(R u98 Z1963 98),Z5743,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2921 113),(R Z6758 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z336,Z3872,(R (R Z7685 u21 21) u85 85),Z336⟩,⟨(R (R Z1279 u9 9) u57 57),Z4951,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨Z3099,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z591,Z4157,Z591,Z591⟩,⟨(R Z1490 u21 21),Z5203,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2350 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7159 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z769 75),Z4389,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1645 96),Z5518,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u100 Z2671 100),(R (R Z6491 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3467,(R (R Z7429 u21 21) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3761,(R Z7614 u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨Z1139,Z4702,Z1139,Z1139⟩,⟨(R (R Z2024 u101 101) u119 119),Z5819,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2978,Z6799,Z2978,Z2978⟩⟩,⟨⟨Z378,Z3974,(R Z7770 u101 101),Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z5064,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u75 Z2231 75),Z6074,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3132,(R Z7032 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R Z643 u9 9),Z4210,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),Z5263,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3327,(R Z7208 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5564,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2736,(R Z6588 u119 119),Z2736,Z2736⟩,⟨Z3515,(R (R Z7464 u101 101) u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z267,Z3810,(R (R (R Z7652 u21 21) u85 85) u101 101),Z267⟩,⟨Z1180,Z4731,Z1180,Z1180⟩,⟨(R u112 Z2065 112),Z5851,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R Z6822 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4034,(R Z7837 u119 119),(R u65 Z450 65)⟩,⟨(R Z1408 u89 89),Z5101,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6123 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,Z7089,Z3163,Z3163⟩⟩,⟨⟨Z669,Z4270,Z669,Z669⟩,⟨(R u32 Z1574 32),Z5309,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),Z6444,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3384,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4497,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u100 Z1852 100),Z5603,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2776,Z6652,Z2776,Z2776⟩,⟨Z3578,(R Z7497 u119 119),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3852,(R (R Z7668 u21 21) u85 85),(R Z298 u66 66)⟩,⟨(R u32 Z1218 32),Z4854,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),(R (R Z5906 u21 21) u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3050 u115 115),(R (R Z6889 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z4094,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1450 96),Z5146,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R Z6180 u74 74),Z2313,Z2313⟩,⟨Z3226,(R (R Z7117 u21 21) u85 85),Z3226,Z3226⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5417,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,(R Z7284 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1005,Z4598,Z1005,Z1005⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨Z2807,(R (R Z6719 u21 21) u85 85),Z2807,Z2807⟩,⟨Z3645,(R Z7517 u89 89),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3708,(R (R Z7573 u21 21) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1040,Z4666,Z1040,Z1040⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z6782 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z346,Z3876,(R (R Z7701 u89 89) u119 119),Z346⟩,⟨Z1312,Z5007,Z1312,Z1312⟩,⟨(R Z2212 u11 11),Z6030,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3104,(R (R Z6976 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z618,Z4170,Z618,Z618⟩,⟨(R (R Z1514 u85 85) u89 89),Z5224,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z6324,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7168 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4402,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5526,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6512 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3493,(R (R Z7433 u21 21) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,Z7622,(R u1 Z201 1)⟩,⟨(R Z1143 u85 85),Z4711,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2028 u119 119),Z5826,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2985,(R (R Z6806 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z383,Z3990,(R Z7774 u101 101),Z383⟩,⟨Z1362,Z5068,Z1362,Z1362⟩,⟨(R u75 Z2235 75),(R Z6088 u119 119),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3139,(R (R Z7045 u74 74) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z651,Z4226,Z651,Z651⟩,⟨(R u96 Z1546 96),Z5267,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z6390,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,(R Z7212 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z905 u50 50),Z4454,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5574,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2754,(R Z6608 u101 101),Z2754,Z2754⟩,⟨Z3533,Z7473,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3823,(R (R (R Z7656 u21 21) u85 85) u119 119),(R Z272 u2 2)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4746,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5859,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6826 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,⟨(R u32 Z1419 32),Z5116,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6140 u101 101),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3181,(R Z7099 u101 101),Z3181,Z3181⟩⟩,⟨⟨Z677,Z4286,Z677,Z677⟩,⟨(R u32 Z1578 32),Z5339,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,(R (R Z7242 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4518,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5645,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R Z2783 u114 114),Z6670,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3595,(R (R Z7503 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z309,Z3858,(R (R Z7672 u21 21) u85 85),Z309⟩,⟨(R u96 Z1232 96),Z4903,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z5951,Z2136,Z2136⟩,⟨Z3066,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R u75 Z557 75),Z4110,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1457 96),Z5163,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,(R Z6200 u74 74),Z2318,Z2318⟩,⟨Z3234,(R (R Z7124 u89 89) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R Z745 u11 11),Z4346,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1628 32),Z5473,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2501 49),(R (R Z6474 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3446,Z7409,Z3446,Z3446⟩⟩,⟨⟨Z1015,Z4610,Z1015,Z1015⟩,⟨Z1894,Z5707,Z1894,Z1894⟩,⟨Z2840,(R (R Z6736 u21 21) u85 85),Z2840,Z2840⟩,⟨Z3661,(R Z7535 u119 119),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3733,(R (R Z7577 u21 21) u85 85),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1114,Z4677,Z1114,Z1114⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨Z2958,(R Z6789 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R Z352 u67 67),Z3880,(R (R Z7711 u89 89) u101 101),(R Z352 u67 67)⟩,⟨Z1324,Z5055,Z1324,Z1324⟩,⟨(R u75 Z2219 75),Z6044,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3109,(R (R Z6980 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z627,Z4181,Z627,Z627⟩,⟨(R (R Z1518 u85 85) u89 89),Z5242,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),Z6332,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,(R Z7195 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4411,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5537,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2687 49),(R Z6532 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3500,(R Z7441 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),(R u65 Z221 65)⟩,⟨Z1147,Z4718,Z1147,Z1147⟩,⟨(R u48 Z2038 48),Z5831,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),Z6812,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z395,Z4006,(R (R Z7799 u101 101) u119 119),Z395⟩,⟨Z1382,Z5072,Z1382,Z1382⟩,⟨(R u48 Z2248 48),Z6098,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3151,Z7073,Z3151,Z3151⟩⟩,⟨⟨Z658,Z4238,Z658,Z658⟩,⟨(R u96 Z1556 96),Z5284,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3351,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z920,Z4466,Z920,Z920⟩,⟨(R u100 Z1796 100),Z5580,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2762,(R (R Z6616 u101 101) u119 119),Z2762,Z2762⟩,⟨Z3553,(R Z7479 u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z282,Z3829,(R (R (R Z7660 u21 21) u85 85) u101 101),Z282⟩,⟨Z1201,Z4767,Z1201,Z1201⟩,⟨Z2084,Z5866,Z2084,Z2084⟩,⟨Z3031,(R Z6836 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4058,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5127,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2302,(R Z6155 u119 119),Z2302,Z2302⟩,⟨Z3191,(R (R Z7109 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z694,Z4302,Z694,Z694⟩,⟨(R u32 Z1582 32),Z5372,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3412,(R Z7262 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z990,Z4534,Z990,Z990⟩,⟨(R u100 Z1863 100),Z5658,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2790,Z6684,Z2790,Z2790⟩,⟨Z3615,(R (R Z7507 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3862,(R (R Z7677 u21 21) u85 85),(R Z321 u3 3)⟩,⟨(R u96 Z1241 96),Z4916,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2143,Z5976,Z2143,Z2143⟩,⟨Z3077,Z6943,Z3077,Z3077⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4123,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1472,Z5183,Z1472,Z1472⟩,⟨Z2337,(R Z6209 u74 74),Z2337,Z2337⟩,⟨Z3250,Z7139,Z3250,Z3250⟩⟩,⟨⟨(R Z749 u11 11),Z4361,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1633 32),Z5499,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2519 113),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z7416,Z3454,Z3454⟩⟩,⟨⟨Z1019,Z4626,Z1019,Z1019⟩,⟨Z1927,Z5727,Z1927,Z1927⟩,⟨Z2865,(R Z6744 u119 119),Z2865,Z2865⟩,⟨Z3670,Z7552,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3756,(R Z7601 u119 119),Z184⟩,⟨Z1133,Z4690,Z1133,Z1133⟩,⟨Z1997,Z5809,Z1997,Z1997⟩,⟨(R (R Z2968 u50 50) u57 57),Z6793,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z3884,(R Z7720 u89 89),Z357⟩,⟨Z1351,Z5059,Z1351,Z1351⟩,⟨Z2227,(R (R Z6053 u21 21) u85 85),Z2227,Z2227⟩,⟨(R Z3126 u57 57),(R Z7023 u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z634,Z4194,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),Z6349,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,(R Z7201 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z830,Z4419,Z830,Z830⟩,⟨(R u96 Z1657 96),Z5560,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2705 u21 21),Z6582,(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3506,Z7458,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z247,Z3795,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z247⟩,⟨Z1165,Z4726,Z1165,Z1165⟩,⟨(R u48 Z2050 48),Z5836,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z6817,Z2999,Z2999⟩⟩,⟨⟨Z404,Z4022,(R (R Z7812 u101 101) u119 119),Z404⟩,⟨(R u75 Z1396 75),Z5091,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2261 48),Z6115,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3155,(R (R Z7083 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z665,Z4254,Z665,Z665⟩,⟨(R u96 Z1560 96),Z5303,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),Z6422,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4482,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5585,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2769,Z6636,Z2769,Z2769⟩,⟨Z3561,Z7488,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z293,Z3842,(R (R (R Z7664 u21 21) u85 85) u101 101),Z293⟩,⟨(R u32 Z1210 32),Z4798,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z5871,Z2110,Z2110⟩,⟨Z3044,(R Z6857 u101 101),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z541 75),Z4074,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,Z6160,Z2308,Z2308⟩,⟨(R Z3208 u110 110),(R (R Z7113 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4314,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1602 96),Z5410,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3418,(R (R Z7271 u74 74) u101 101),Z3418,Z3418⟩⟩,⟨⟨Z999,Z4546,Z999,Z999⟩,⟨Z1874,Z5684,Z1874,Z1874⟩,⟨Z2797,(R Z6700 u119 119),Z2797,Z2797⟩,⟨Z3619,(R (R Z7511 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z329,Z3868,(R (R Z7681 u21 21) u85 85),Z329⟩,⟨(R u96 Z1247 96),Z4924,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2164 98),Z6005,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3082,Z6954,Z3082,Z3082⟩⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨(R Z2344 u110 110),(R Z6224 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3261 u119 119),(R Z7146 u101 101),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z765,Z4374,Z765,Z765⟩,⟨(R u32 Z1639 32),Z5506,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R Z6485 u21 21) u85 85),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3462,(R (R Z7425 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z1029,Z4637,Z1029,Z1029⟩,⟨(R Z1946 u34 34),Z5733,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2887 u119 119),(R Z6751 u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3677,Z7558,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R (R (R Z7570 u21 21) u85 85) u101 101),(R u65 Z28 65)⟩,⟨Z1037,Z4654,Z1037,Z1037⟩,⟨Z1966,Z5744,Z1966,Z1966⟩,⟨(R u113 Z2924 113),(R Z6761 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z340,Z3873,(R (R Z7686 u21 21) u85 85),Z340⟩,⟨(R (R Z1280 u9 9) u57 57),Z4986,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2200,Z6024,Z2200,Z2200⟩,⟨Z3100,(R (R Z6973 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u75 Z600 75),Z4158,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1502,Z5211,Z1502,Z1502⟩,⟨(R u48 Z2351 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7160,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z770,Z4390,Z770,Z770⟩,⟨(R u96 Z1646 96),Z5519,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2672,(R (R Z6492 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3488,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z7617,Z194⟩,⟨Z1140,Z4706,Z1140,Z1140⟩,⟨(R Z2025 u101 101),Z5823,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2979,(R Z6802 u119 119),Z2979,Z2979⟩⟩,⟨⟨Z379,Z3978,(R Z7771 u101 101),Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5065,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2232,Z6076,Z2232,Z2232⟩,⟨Z3133,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z647,Z4211,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5264,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),Z6377,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3328,(R Z7209 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5565,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2748,Z6590,Z2748,Z2748⟩,⟨Z3527,(R Z7467 u101 101),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3813,(R (R Z7653 u21 21) u85 85),(R Z268 u2 2)⟩,⟨Z1191,Z4733,Z1191,Z1191⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5852,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6823 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4038,(R Z7838 u119 119),Z471⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6124 u21 21) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3176,(R Z7091 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z670,Z4278,Z670,Z670⟩,⟨(R u32 Z1575 32),Z5332,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2459 48),Z6448,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3385,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4498,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u100 Z1853 100),Z5624,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2780,Z6656,Z2780,Z2780⟩,⟨Z3579,Z7498,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3854,(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z4875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),Z5930,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3051 u115 115),Z6896,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 Z550 75),Z4098,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1451 96),Z5147,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2314,Z2314⟩,⟨Z3228,(R Z7119 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z738,Z4337,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5453,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,(R (R Z7287 u74 74) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z1008,Z4602,Z1008,Z1008⟩,⟨Z1886,Z5702,Z1886,Z1886⟩,⟨(R Z2809 u51 51),Z6726,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3647,(R Z7521 u89 89),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3710,(R (R (R Z7574 u21 21) u85 85) u119 119),Z141⟩,⟨Z1041,Z4669,Z1041,Z1041⟩,⟨Z1978,Z5749,Z1978,Z1978⟩,⟨(R u113 Z2936 113),Z6784,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3877,(R Z7702 u89 89),(R Z347 u67 67)⟩,⟨Z1315,Z5028,Z1315,Z1315⟩,⟨(R Z2214 u11 11),(R Z6035 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3105,(R (R Z6977 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z620,Z4171,Z620,Z620⟩,⟨(R Z1515 u89 89),Z5230,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2361 48),Z6325,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4405,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5528,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2681,(R Z6516 u89 89),Z2681,Z2681⟩,⟨Z3495,(R Z7435 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3767,(R Z7627 u119 119),(R u1 Z205 1)⟩,⟨(R Z1144 u85 85),Z4714,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5827,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2988,(R Z6807 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z385,Z3994,(R Z7787 u119 119),Z385⟩,⟨Z1371,Z5069,Z1371,Z1371⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z3141,(R (R Z7049 u74 74) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z652,Z4230,Z652,Z652⟩,⟨(R u96 Z1547 96),Z5280,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),Z6392,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4455,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5576,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R Z2755 u50 50),(R (R Z6613 u101 101) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3536,Z7476,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z276,Z3826,(R (R Z7657 u21 21) u85 85),Z276⟩,⟨(R (R Z1198 u85 85) u119 119),Z4751,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5862,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3026,(R (R Z6827 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4046,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5120,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6142,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3182,Z7101,Z3182,Z3182⟩⟩,⟨⟨Z678,Z4290,Z678,Z678⟩,⟨(R u32 Z1579 32),Z5362,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,(R (R Z7243 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4522,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5646,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R Z2785 u114 114),Z6672,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3596,(R (R (R Z7504 u21 21) u85 85) u101 101),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z310,Z3859,(R (R Z7673 u21 21) u85 85),Z310⟩,⟨(R u96 Z1235 96),Z4904,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2139,Z5956,Z2139,Z2139⟩,⟨Z3067,(R Z6914 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4114,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1458 96),Z5164,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2319,(R (R Z6202 u74 74) u101 101),Z2319,Z2319⟩,⟨Z3235,(R Z7125 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z746 u11 11),Z4350,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1629 32),Z5476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6476 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3447,(R (R Z7411 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z1016,Z4614,Z1016,Z1016⟩,⟨Z1896,Z5720,Z1896,Z1896⟩,⟨Z2841,(R Z6737 u89 89),Z2841,Z2841⟩,⟨Z3663,Z7536,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3735,(R Z7582 u89 89),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R Z1116 u21 21),Z4678,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1992,Z5792,Z1992,Z1992⟩,⟨Z2959,Z6790,Z2959,Z2959⟩⟩,⟨⟨Z353,Z3881,(R Z7712 u89 89),Z353⟩,⟨Z1327,Z5056,Z1327,Z1327⟩,⟨(R u75 Z2224 75),Z6046,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3115,(R (R Z6981 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z628,Z4182,Z628,Z628⟩,⟨Z1519,Z5247,Z1519,Z1519⟩,⟨Z2401,(R Z6336 u119 119),Z2401,Z2401⟩,⟨Z3320,(R Z7196 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5538,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2692 49),(R Z6570 u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3501,(R Z7442 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R (R (R Z7636 u21 21) u85 85) u89 89),(R u65 Z225 65)⟩,⟨Z1148,Z4721,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z5832,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),(R Z6814 u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z400,Z4014,(R (R Z7804 u101 101) u119 119),Z400⟩,⟨(R Z1383 u11 11),Z5077,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2249 48),(R Z6102 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3152,(R Z7074 u101 101),Z3152,Z3152⟩⟩,⟨⟨Z659,Z4242,Z659,Z659⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R Z931 u114 114),Z4467,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5581,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2763,(R Z6624 u101 101),Z2763,Z2763⟩,⟨Z3555,Z7480,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z287,Z3830,(R (R (R Z7661 u21 21) u85 85) u101 101),Z287⟩,⟨(R u32 Z1203 32),Z4773,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5867,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3032,(R Z6848 u101 101),Z3032,Z3032⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4062,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5133,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2304,(R Z6156 u119 119),Z2304,Z2304⟩,⟨Z3193,(R (R (R Z7110 u21 21) u85 85) u101 101),Z3193,Z3193⟩⟩,⟨⟨Z695,Z4306,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5389,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3413,(R (R (R Z7268 u74 74) u101 101) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z991,Z4535,Z991,Z991⟩,⟨(R u100 Z1864 100),Z5661,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2791,Z6686,Z2791,Z2791⟩,⟨Z3616,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3863,(R (R (R Z7678 u21 21) u85 85) u119 119),(R Z322 u3 3)⟩,⟨(R u96 Z1242 96),Z4920,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z5977,Z2146,Z2146⟩,⟨Z3078,Z6946,Z3078,Z3078⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4126,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1473,Z5184,Z1473,Z1473⟩,⟨Z2340,(R Z6212 u74 74),Z2340,Z2340⟩,⟨Z3256,(R Z7141 u119 119),Z3256,Z3256⟩⟩,⟨⟨(R u75 Z761 75),Z4362,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1634 32),Z5501,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6481 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3455,(R Z7419 u119 119),Z3455,Z3455⟩⟩,⟨⟨Z1025,Z4630,Z1025,Z1025⟩,⟨Z1932,Z5728,Z1932,Z1932⟩,⟨Z2866,Z6746,Z2866,Z2866⟩,⟨Z3671,(R Z7553 u119 119),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3758,(R Z7605 u101 101),(R u100 Z185 100)⟩,⟨Z1134,Z4694,Z1134,Z1134⟩,⟨Z2001,Z5813,Z2001,Z2001⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6794 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z3885,(R Z7724 u89 89),Z359⟩,⟨(R (R Z1354 u74 74) u89 89),Z5060,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u75 Z2228 75),(R (R Z6054 u21 21) u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3127 u57 57),Z7025,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z638,Z4198,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5260,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z6352,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3324,(R Z7202 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4422,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1658 96),Z5561,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2712 113),Z6584,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3510,Z7459,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z261,Z3799,(R (R (R Z7640 u21 21) u85 85) u89 89),Z261⟩,⟨Z1167,Z4727,Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z405,Z4026,(R (R Z7813 u101 101) u119 119),Z405⟩,⟨(R u75 Z1403 75),Z5093,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2269 112),Z6120,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3156,(R Z7084 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z666,Z4258,Z666,Z666⟩,⟨(R u96 Z1561 96),Z5304,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),Z6425,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5586,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2770,(R Z6638 u119 119),Z2770,Z2770⟩,⟨Z3564,(R (R Z7489 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3847,(R (R (R Z7665 u21 21) u85 85) u101 101),(R Z294 u66 66)⟩,⟨(R u32 Z1212 32),Z4812,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2113,Z5872,Z2113,Z2113⟩,⟨(R Z3046 u115 115),(R (R Z6859 u101 101) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 Z542 75),Z4078,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1444 96),Z5143,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,Z6164,Z2310,Z2310⟩,⟨(R Z3210 u110 110),(R (R (R Z7114 u21 21) u85 85) u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4318,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1603 96),Z5411,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3420,(R Z7275 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z1001,Z4550,Z1001,Z1001⟩,⟨Z1875,Z5686,Z1875,Z1875⟩,⟨Z2801,Z6706,Z2801,Z2801⟩,⟨Z3620,(R Z7513 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z330,Z3869,(R (R (R Z7682 u21 21) u85 85) u119 119),Z330⟩,⟨Z1250,Z4926,Z1250,Z1250⟩,⟨(R u98 Z2170 98),Z6008,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3086,Z6956,Z3086,Z3086⟩⟩,⟨⟨(R Z586 u11 11),Z4146,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1485,Z5191,Z1485,Z1485⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6228 u74 74),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R Z3262 u119 119),(R (R Z7148 u101 101) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z766,Z4375,Z766,Z766⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6488 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3463,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3463,Z3463⟩⟩,⟨⟨Z1030,Z4638,Z1030,Z1030⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R Z2890 u119 119),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3684,(R Z7561 u119 119),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36367 ok36367)
