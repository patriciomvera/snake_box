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
private def s19705 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1135019264605519939) (lf 286731) (lf 286731)) (node (lf 9150418326558640242840) (lf 1900648) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 876579) (lf 3211631)) (node (node (lf 44531361898505) (lf 9371927861033094037534) (lf 44531361898505) (lf 44531361898505)) (lf 1908935) (lf 16443662547) (lf 1134996725959720976)) (node (node (lf 1368227) (lf 8707610877302113878028) (lf 1368227) (lf 1368227)) (lf 999913480378695822) (lf 139105067163867) (lf 927828389891956766)) (node (node (lf 855780697969049742) (lf 9224119719063502241818) (lf 855780697969049742) (lf 855780697969049742)) (lf 8120901657) (lf 3490077) (lf 918829986596020270))) (node (node (node (lf 1812045835) (lf 1080980466318344259) (lf 1812045835) (lf 1812045835)) (node (lf 12685107357) (lf 137452510462026) (lf 12685107357) (lf 12685107357)) (lf 893035) (lf 3187075)) (node (node (lf 5704687645) (lf 78074452492296) (lf 5704687645) (lf 5704687645)) (lf 50033081278475) (lf 139104664330421) (lf 837759151089598488)) (node (node (lf 100617059377319) (lf 7748542315054057996300) (lf 100617059377319) (lf 100617059377319)) (lf 1712273) (lf 139105067180221) (lf 783718698635870248)) (node (node (lf 11879702697) (lf 9224263834251578359834) (lf 11879702697) (lf 11879702697)) (lf 104576584825608357357961290) (lf 3350935) (lf 1144009973803499566))) (node (node (node (lf 42334217805837) (lf 1144034163059310682) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341855) (lf 127557442535506) (lf 8523341855) (lf 8523341855)) (lf 13429788193594314408012) (lf 734172510832263184)) (node (node (lf 50031738707979) (lf 115457848393736) (lf 50031738707979) (lf 50031738707979)) (lf 1679437) (lf 140204310192311) (lf 711654507528044572)) (node (node (lf 128104984289447) (lf 7748380186566983991310) (lf 128104984289447) (lf 128104984289447)) (lf 1089990970954113170) (lf 3162371) (lf 1144006672785104936)) (node (node (lf 134153036562613) (lf 129753378816036) (lf 134153036562613) (lf 134153036562613)) (lf 1126020317460381850) (lf 3342667) (lf 918834390481076278))) (node (node (node (lf 43433863553039) (lf 7895909108658213191704) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548465) (lf 8707809069770579001418) (lf 1548465) (lf 1548465)) (lf 8523751471) (lf 918823943845543952)) (node (node (lf 103364630364300) (lf 9076707886164538376200) (lf 103364630364300) (lf 103364630364300)) (lf 5302214727) (lf 1121531563521933528) (lf 1080949679992365084)) (node (node (lf 130304007577741) (lf 9076689875064563744782) (lf 130304007577741) (lf 130304007577741)) (lf 135804250415303) (lf 3293449) (lf 1080958476085461027)) (node (node (lf 3825655833) (lf 108862791794726) (lf 3825655833) (lf 3825655833)) (lf 8523603999) (lf 3490145) (lf 981886984287633466)))) (node (node (node (node (lf 1335443) (lf 1080977167783411747) (lf 1335443) (lf 1335443)) (node (lf 137451705696443) (lf 2048122) (lf 137451705696443) (lf 137451705696443)) (lf 1990819) (lf 3482023)) (node (node (lf 114908697059469) (lf 9297969755648862617644) (lf 114908697059469) (lf 114908697059469)) (lf 15637995657) (lf 2007157) (lf 1143993478645571600)) (node (node (lf 1315079681179164706) (lf 115458116829196) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 7583965263) (lf 9372081034555501134010) (lf 1080950779503992862)) (node (node (lf 855780697969049742) (lf 129752707727386) (lf 855780697969049742) (lf 855780697969049742)) (lf 14564384921) (lf 3227941) (lf 963865988708352046))) (node (node (node (lf 5033385995) (lf 1144030862041055299) (lf 5033385995) (lf 5033385995)) (node (lf 16980091061) (lf 135254024044626) (lf 16980091061) (lf 16980091061)) (lf 876619) (lf 3416479)) (node (node (lf 5838921759) (lf 84671522357256) (lf 5838921759) (lf 5838921759)) (lf 120410416455883) (lf 1135041812513849524) (lf 954852741401444376)) (node (node (lf 100067236438178) (lf 8560235083095773691916) (lf 100067236438178) (lf 100067236438178)) (lf 1522263958689046594) (lf 139104597409980) (lf 918826693899681832)) (node (node (lf 11879686289) (lf 9076707896060143026202) (lf 11879686289) (lf 11879686289)) (lf 122610245066907) (lf 3522881) (lf 918833290969448500))) (node (node (node (lf 95118293049483) (lf 1135039055815114787) (lf 95118293049483) (lf 95118293049483)) (node (lf 17114325179) (lf 134156257230956) (lf 17114325179) (lf 17114325179)) (lf 139104396091627) (lf 756694357259911184)) (node (node (lf 120409073885339) (lf 137448081276936) (lf 120409073885339) (lf 120409073885339)) (lf 14027432139) (lf 1144050661371592886) (lf 783715955829489692)) (node (node (lf 128105521160357) (lf 108861181181966) (lf 128105521160357) (lf 128105521160357)) (lf 14564368595) (lf 3252619) (lf 819749701120606252)) (node (node (lf 1499191) (lf 7748542328248197529636) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 3457359) (lf 963870386754863158))) (node (node (node (lf 9961593105864873598986) (lf 8855193843688383250456) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 614467) (lf 9003074068540780544074) (lf 614467) (lf 614467)) (lf 1648379043382935598) (lf 927820693310562320)) (node (node (lf 10551960982613777399822) (lf 78074720927756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100948774286038799349235726) (lf 1121530463204868280) (lf 1134996726765027356)) (node (node (lf 130304812884109) (lf 9076707889463073259534) (lf 130304812884109) (lf 130304812884109)) (lf 135804653068487) (lf 3162383) (lf 1135001672419213347)) (node (node (lf 8120639529) (lf 8707755006783841157158) (lf 8120639529) (lf 8120639529)) (lf 14967070879) (lf 3195235) (lf 1144016570873266234)))) (node (node (node (node (lf 145138219352073) (lf 1117005968225271886) (lf 145138219352073) (lf 145138219352073)) (node (lf 4094124085) (lf 129755660517446) (lf 4094124085) (lf 4094124085)) (lf 197920146980969) (lf 3342709)) (node (node (lf 936845489248256140) (lf 8855401020266358947884) (lf 936845489248256140) (lf 936845489248256140)) (lf 1777801) (lf 68727329169461) (lf 711652308504789016)) (node (node (lf 94569275629730) (lf 129751768203276) (lf 94569275629730) (lf 94569275629730)) (lf 14027448525) (lf 9372076526007534436538) (lf 1116979577060089886)) (node (node (lf 3288719401) (lf 134150754304026) (lf 3288719401) (lf 3288719401)) (lf 2040025) (lf 3211559) (lf 1080959575597105187))) (node (node (node (lf 10403045515) (lf 1080981569252753494) (lf 10403045515) (lf 10403045515)) (node (lf 9298010295745849426076) (lf 137454792163436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16846250187) (lf 3359103)) (node (node (lf 14496768136) (lf 9076536749378697986056) (lf 14496768136) (lf 14496768136)) (lf 120410282221707) (lf 66528440148023) (lf 1080953530968047640)) (node (node (lf 57727112241161) (lf 7305604285601620901902) (lf 57727112241161) (lf 57727112241161)) (lf 120410819158163) (lf 140204578889951) (lf 954855490918711336)) (node (node (lf 16174686353) (lf 1343524) (lf 16174686353) (lf 16174686353)) (lf 138003407855819) (lf 3227975) (lf 981883685752750132))) (node (node (node (lf 774704907479523466) (lf 1144046257687216240) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226783) (lf 7748542346939895201862) (lf 12819226783) (lf 12819226783)) (lf 139104127393965) (lf 774698305241579536)) (node (node (lf 8043618172539944263826) (lf 129751499767816) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 13758980237) (lf 13872496543862660726840) (lf 918823944650850332)) (node (node (lf 8560118005452542083208) (lf 135249460641806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 134154915848402) (lf 3326211) (lf 918828892922937388)) (node (node (lf 135802505322663) (lf 9224317882944665042980) (lf 135802505322663) (lf 135802505322663)) (lf 8389369885) (lf 3293523) (lf 1116992774085738550))) (node (node (node (lf 113811198828687) (lf 7895918118056491204636) (lf 113811198828687) (lf 113811198828687)) (node (lf 1630279) (lf 9224416987425234813010) (lf 1630279) (lf 1630279)) (lf 13577312604388730732592) (lf 963849490866397200)) (node (node (lf 122056462254222) (lf 6125057699778824273932) (lf 122056462254222) (lf 122056462254222)) (lf 122609439695047) (lf 68727731871803) (lf 774706001822973982)) (node (node (lf 1062952877965025420) (lf 8707908115977032499214) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1108004270019068102) (lf 3457297) (lf 1144008871808360492)) (node (node (lf 12416639129) (lf 9002920926362240368678) (lf 12416639129) (lf 12416639129)) (lf 17114587343) (lf 3342691) (lf 963882481382768716)))) (node (node (node (node (lf 11342651529) (lf 1144027563506122787) (lf 11342651529) (lf 11342651529)) (node (lf 8389107757) (lf 115462277578826) (lf 8389107757) (lf 8389107757)) (lf 16175145129) (lf 3408249)) (node (node (lf 14094123155) (lf 76974940848136) (lf 14094123155) (lf 14094123155)) (lf 1044953874766020744) (lf 139104664576213) (lf 783715955561054232)) (node (node (lf 30239724216359) (lf 8560181039900245147660) (lf 30239724216359) (lf 30239724216359)) (lf 1712333) (lf 14020088513050138345532) (lf 1144001175226966046)) (node (node (lf 3288670225) (lf 7748524308352129875994) (lf 3288670225) (lf 3288670225)) (lf 67626072694859) (lf 3424553) (lf 1116988373153112110))) (node (node (node (lf 1155085) (lf 1135024762163740739) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 127556905664586) (lf 4228309039) (lf 4228309039)) (lf 68727060930637) (lf 3539327)) (node (node (lf 32437673631771) (lf 9076545756577952743432) (lf 32437673631771) (lf 32437673631771)) (lf 981897982156300426) (lf 140204444672215) (lf 1134996726496591896)) (node (node (lf 97318121824421) (lf 7748371179367729233934) (lf 97318121824421) (lf 97318121824421)) (lf 1089990970954121427) (lf 140204511772894) (lf 1080956277062393896)) (node (node (lf 134702591025317) (lf 129753378816036) (lf 134702591025317) (lf 134702591025317)) (lf 1126021967331868874) (lf 3162443) (lf 1135006073083625524))) (node (node (node (lf 918828892453732493) (lf 1144050653250650179) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564861) (lf 9003056051943247773766) (lf 1564861) (lf 1564861)) (lf 1135037413930401964) (lf 810727102260609040)) (node (node (lf 1946378253) (lf 9076689871766028861448) (lf 1946378253) (lf 1946378253)) (lf 130306155323533) (lf 136905775554745) (lf 927827290380328988)) (node (node (lf 59926403915789) (lf 127552879132686) (lf 59926403915789) (lf 59926403915789)) (lf 7986667603) (lf 3514795) (lf 927836086473351212)) (node (node (lf 135252279746726) (lf 111061815083046) (lf 135252279746726) (lf 135252279746726)) (lf 6376054863) (lf 3490139) (lf 927843788759089210))) (node (node (node (lf 927837191354310794) (lf 9371927859933582409756) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 14430101703) (lf 9224480037820018114642) (lf 14430101703) (lf 14430101703)) (lf 132506722107568) (lf 1080943082922860560)) (node (node (lf 1335331) (lf 8560027917512914272268) (lf 1335331) (lf 1335331)) (lf 999913480378728646) (lf 13946306041455445884986) (lf 819744752982736926)) (node (node (lf 3154436111) (lf 9224110711864247484442) (lf 3154436111) (lf 3154436111)) (lf 8120901719) (lf 3326231) (lf 819750794189783086)) (node (node (lf 16711622837) (lf 9076843010646034153510) (lf 16711622837) (lf 16711622837)) (lf 1827033) (lf 3309929) (lf 1117004868713644108))))) (node (node (node (node (node (lf 141841429446666) (lf 1144026466477916236) (lf 141841429446666) (lf 141841429446666)) (node (lf 138001394393243) (lf 1933420) (lf 138001394393243) (lf 138001394393243)) (lf 194620672196642) (lf 3244399)) (node (node (lf 10035389090457605750796) (lf 7896026211044618059816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1630345) (lf 16846348531) (lf 1134986279256612880)) (node (node (lf 1351717) (lf 1146892) (lf 1351717) (lf 1351717)) (lf 999912930287337614) (lf 139105067032763) (lf 954849988058832926)) (node (node (lf 104465417232550) (lf 1261594) (lf 104465417232550) (lf 104465417232550)) (lf 14564384981) (lf 3359007) (lf 927837185984806947))) (node (node (node (lf 5033271307) (lf 1117009266760155220) (lf 5033271307) (lf 5033271307)) (node (lf 16980091067) (lf 127557442535506) (lf 16980091067) (lf 16980091067)) (lf 8255283307) (lf 3219847)) (node (node (lf 3691241497) (lf 78074452492296) (lf 3691241497) (lf 3691241497)) (lf 99740291179273090748661770) (lf 1135043461982863572) (lf 918823944382414872)) (node (node (lf 819750800968704162) (lf 8560199054298754662412) (lf 819750800968704162) (lf 819750800968704162)) (lf 16174948497) (lf 139105000128748) (lf 810740302842593320)) (node (node (lf 11879702673) (lf 8560199061995336056858) (lf 11879702673) (lf 11879702673)) (lf 104576584825608357357895706) (lf 3375425) (lf 1144009971319988270))) (node (node (node (lf 9887797121270329483274) (lf 1117024657037197347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819325111) (lf 129756465823826) (lf 12819325111) (lf 12819325111)) (lf 13429788193594314407980) (lf 702640711203520528)) (node (node (lf 102815008792731) (lf 127552476479496) (lf 102815008792731) (lf 102815008792731)) (lf 59928551710733) (lf 1144050661371822294) (lf 756694358065217564)) (node (node (lf 128105521160359) (lf 8560036925811680657422) (lf 128105521160359) (lf 128105521160359)) (lf 1744981) (lf 3195139) (lf 783720904101576748)) (node (node (lf 134152768102564) (lf 135250937036836) (lf 134152768102564) (lf 134152768102564)) (lf 6241869909) (lf 3391821) (lf 927841589735833654))) (node (node (node (lf 43433863667727) (lf 6198817661073102192664) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515697) (lf 9076743951245441122378) (lf 1515697) (lf 1515697)) (lf 7583948847) (lf 918813493921603600)) (node (node (lf 12617752716) (lf 8560235080896750436360) (lf 12617752716) (lf 12617752716)) (lf 43435743043599) (lf 1121531563521933496) (lf 1080949679992627228)) (node (node (lf 103915460010125) (lf 9224263827654508593166) (lf 103915460010125) (lf 103915460010125)) (lf 122609976631495) (lf 3326217) (lf 1080958479508570156)) (node (node (lf 8120639543) (lf 127554489745446) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 3514795) (lf 1080966172667043898)))) (node (node (node (node (lf 10872832138) (lf 1080977171206242382) (lf 10872832138) (lf 10872832138)) (node (lf 1126004373065261210) (lf 111063962566726) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16242262178) (lf 3506545)) (node (node (lf 97316511015049) (lf 8855256905078282829868) (lf 97316511015049) (lf 97316511015049)) (lf 1908945) (lf 68727597867093) (lf 734172511369134104)) (node (node (lf 1315079681447600162) (lf 129751768203276) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 5436465169) (lf 9372081034555501002938) (lf 1080953531370700830)) (node (node (lf 104465350049934) (lf 134150754304026) (lf 104465350049934) (lf 104465350049934)) (lf 1777877) (lf 3309861) (lf 963865983540813870))) (node (node (node (lf 9597722763) (lf 981902377450422358) (lf 9597722763) (lf 9597722763)) (node (lf 12684992669) (lf 137453047332946) (lf 12684992669) (lf 12684992669)) (lf 8255266891) (lf 3473789)) (node (node (lf 152837888065560) (lf 90169080578056) (lf 152837888065560) (lf 152837888065560)) (lf 129206509478091) (lf 2023543) (lf 963859940656201752)) (node (node (lf 1384489) (lf 9076743917160580661260) (lf 1384489) (lf 1384489)) (lf 1522266157712302146) (lf 2089087) (lf 918826688061136936)) (node (node (lf 16174686381) (lf 91270471270436) (lf 16174686381) (lf 16174686381)) (lf 138003676356811) (lf 3547567) (lf 927840490224205876))) (node (node (node (lf 95118293082253) (lf 1135039058432458864) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292335) (lf 135255768875116) (lf 12819292335) (lf 12819292335)) (lf 139104127639757) (lf 756683906732064784)) (node (node (lf 120409073901723) (lf 111059801817096) (lf 120409073901723) (lf 120409073901723)) (lf 130306155323595) (lf 1144050111280234678) (lf 783712101566103580)) (node (node (lf 6789194545579406164104) (lf 111060204470286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134704738771155) (lf 3260675) (lf 837764099630121004)) (node (node (lf 7986405415) (lf 8560199067492894195748) (lf 7986405415) (lf 7986405415)) (lf 6241820701) (lf 3162451) (lf 981884785264377910))) (node (node (node (lf 96217938927759) (lf 8855211858086892765208) (lf 96217938927759) (lf 96217938927759)) (node (lf 680003) (lf 9224434997425697816650) (lf 680003) (lf 680003)) (lf 1648386739964330030) (lf 954852740864573456)) (node (node (lf 105014032031887) (lf 7305550241306580729868) (lf 105014032031887) (lf 105014032031887)) (lf 114912858300615) (lf 2056315) (lf 1144003926019784732)) (node (node (lf 846773498580074636) (lf 8560235084195285319694) (lf 846773498580074636) (lf 846773498580074636)) (lf 9076798002144061571270) (lf 3211535) (lf 1135001675037114412)) (node (node (lf 8120639513) (lf 9076689888258703278118) (lf 8120639513) (lf 8120639513)) (lf 14967038159) (lf 3228003) (lf 1144016568389754938)))) (node (node (node (node (lf 145138219417609) (lf 1117005965339246659) (lf 145138219417609) (lf 145138219417609)) (node (lf 4094074925) (lf 134153707094086) (lf 4094074925) (lf 4094074925)) (lf 197919610052648) (lf 3252619)) (node (node (lf 936845489248256136) (lf 9298276000423524368428) (lf 936845489248256136) (lf 936845489248256136)) (lf 1908873) (lf 1675405039931916340) (lf 756694357796782104)) (node (node (lf 98967322140834) (lf 134149814779916) (lf 98967322140834) (lf 98967322140834)) (lf 1712335) (lf 2072701) (lf 1134996726899245086)) (node (node (lf 3288703017) (lf 135250265948186) (lf 3288703017) (lf 3288703017)) (lf 1777817) (lf 3260711) (lf 1080959579020197934))) (node (node (node (lf 13624270987) (lf 1117010366271782998) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 111063962566726) (lf 1564735) (lf 1564735)) (lf 137454793089226) (lf 3383707)) (node (node (lf 14497022105) (lf 91268592222216) (lf 14497022105) (lf 14497022105)) (lf 129207314800843) (lf 69826975031351) (lf 1080947480969371672)) (node (node (lf 57727112224777) (lf 6125057700878335901710) (lf 57727112224777) (lf 57727112224777)) (lf 133604958691475) (lf 140204578889919) (lf 963862690173468712)) (node (node (lf 8855234388183685070992) (lf 108862657576996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410684874907) (lf 3260743) (lf 1080962874132037667))) (node (node (node (lf 918820095555379338) (lf 1144046255204073539) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 17114325167) (lf 8707773038774536716358) (lf 17114325167) (lf 17114325167)) (lf 1135039063399416012) (lf 783715955024183312)) (node (node (lf 8043618172539944263818) (lf 134149546344456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 130305886871693) (lf 13872496542763149099064) (lf 918820090991370268)) (node (node (lf 8560118009301034123400) (lf 137448483930126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1761367) (lf 3350935) (lf 918828887084392492)) (node (node (lf 104465954168998) (lf 9224480012531250675748) (lf 104465954168998) (lf 104465954168998)) (lf 1826911) (lf 3342675) (lf 1135007172595253302))) (node (node (node (lf 783713206245908618) (lf 9371657643955939688476) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 179225630400578) (lf 9003074072938827055186) (lf 179225630400578) (lf 179225630400578)) (lf 132507057856689) (lf 981863889644314640)) (node (node (lf 122058542669978) (lf 90169349013516) (lf 122058542669978) (lf 122058542669978)) (lf 113813078204559) (lf 69827243630651) (lf 783715955963707422)) (node (node (lf 1062952877763625100) (lf 90170288537626) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1108007568621101254) (lf 3490065) (lf 810743601377476654)) (node (node (lf 16711622839) (lf 9224281855247157641254) (lf 16711622839) (lf 16711622839)) (lf 14966972575) (lf 3178857) (lf 1080976068271767587)))) (node (node (node (node (lf 92369178460297) (lf 1144027565989544014) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107741) (lf 127556905664586) (lf 8389107741) (lf 8389107741)) (lf 16712016041) (lf 3424633)) (node (node (lf 3557007385) (lf 7748263089678137262088) (lf 3557007385) (lf 3557007385)) (lf 1663051) (lf 139104933028053) (lf 783709902542848024)) (node (node (lf 1324083581899038754) (lf 8707754992490189996044) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 16174948557) (lf 14020088509751603462204) (lf 774711505823563816)) (node (node (lf 7583703081) (lf 8707755000186771390490) (lf 7583703081) (lf 7583703081)) (lf 50033349713947) (lf 3522857) (lf 1135002774548742190))) (node (node (node (lf 24740957921293) (lf 1144031964036055126) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309023) (lf 129755928952906) (lf 4228309023) (lf 4228309023)) (lf 68727060930605) (lf 94568939282476)) (node (node (lf 50029859676187) (lf 1114120) (lf 50029859676187) (lf 50029859676187)) (lf 1053955576194228362) (lf 140204444672183) (lf 1134990677303123992)) (node (node (lf 101716168335525) (lf 8560027918612425900046) (lf 101716168335525) (lf 101716168335525)) (lf 981902380739747986) (lf 1148555360443547838) (lf 1116985077504344104)) (node (node (lf 134702859460773) (lf 134151425392676) (lf 134702859460773) (lf 134702859460773)) (lf 999919527894007962) (lf 3195211) (lf 1144013272338382900))) (node (node (node (lf 1171471) (lf 1144052852273938499) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 9076897071433748742214) (lf 1564857) (lf 1564857)) (lf 1135039063399170220) (lf 819744752043212816)) (node (node (lf 10478164998020038606860) (lf 7748542312855034740744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 15906480269) (lf 136905775456441) (lf 954852741669879836)) (node (node (lf 90673421238059478307602444) (lf 7748524301755060109326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7986667591) (lf 3547567) (lf 963864889196724268)) (node (node (lf 135252682399910) (lf 115459861659686) (lf 135252682399910) (lf 135252682399910)) (lf 6376054815) (lf 3318163) (lf 927843783054745658))) (node (node (node (lf 1187857) (lf 6715371534432717832222) (lf 1187857) (lf 1187857)) (lf 14362984647) (lf 1085497268139327664) (lf 1116982327450206224)) (node (node (lf 303139) (lf 8707601870102859120652) (lf 303139) (lf 303139)) (lf 8191291231262545068174) (lf 140204713140443) (lf 819741998096760862)) (node (node (lf 4228243471) (lf 91269800181786) (lf 4228243471) (lf 4228243471)) (lf 5973401625) (lf 3375389) (lf 837765199141748782)) (node (node (lf 12416524441) (lf 1622086) (lf 12416524441) (lf 12416524441)) (lf 1827025) (lf 3342697) (lf 1117004865827602499))))) (node (node (node (node (node (lf 1204363) (lf 963883580894396494) (lf 1204363) (lf 1204363)) (node (lf 138001528610971) (lf 1998964) (lf 138001528610971) (lf 138001528610971)) (lf 1990891) (lf 3285391)) (node (node (lf 79724190736521) (lf 7822230229749414133804) (lf 79724190736521) (lf 79724190736521)) (lf 15638143175) (lf 16577880275) (lf 1143993478645309456)) (node (node (lf 29140078370853) (lf 108861046964236) (lf 29140078370853) (lf 29140078370853)) (lf 1712209) (lf 140204578660539) (lf 963859941058854942)) (node (node (lf 96768768655502) (lf 111061009776666) (lf 96768768655502) (lf 96768768655502)) (lf 1777879) (lf 3473695) (lf 927837191689322542))) (node (node (node (lf 1812062219) (lf 1135023665269669972) (lf 1812062219) (lf 1812062219)) (node (lf 12685058221) (lf 129756465823826) (lf 12685058221) (lf 12685058221)) (lf 7315742795) (lf 3244411)) (node (node (lf 5838725145) (lf 7453124191697502322696) (lf 5838725145) (lf 5838725145)) (lf 99740291233316286277107722) (lf 1135043461982863540) (lf 927831143637172248)) (node (node (lf 95668787273890) (lf 9002920912068589207564) (lf 95668787273890) (lf 95668787273890)) (lf 1728595) (lf 139105000128700) (lf 819747502097350696)) (node (node (lf 16174686383) (lf 8707773014585280905242) (lf 16174686383) (lf 16174686383)) (lf 122610245066955) (lf 3440961) (lf 819754099167117364))) (node (node (node (lf 9887797121271134789642) (lf 1117024659922944112) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819325103) (lf 134154512400466) (lf 12819325103) (lf 12819325103)) (lf 13429734148749316948012) (lf 734173610343907344)) (node (node (lf 120407194837147) (lf 129751499767816) (lf 120407194837147) (lf 120407194837147)) (lf 100344827939109294114947084) (lf 1144050661371822262) (lf 774708756574732316)) (node (node (lf 128104984289445) (lf 9076545759876487626766) (lf 128104984289445) (lf 128104984289445)) (lf 64327672045651) (lf 3219847) (lf 783720897659125804)) (node (node (lf 134153036538020) (lf 7748524313849688014884) (lf 134153036538020) (lf 134153036538020)) (lf 6241869901) (lf 3457357) (lf 927841584031490102))) (node (node (node (lf 9961448981879765196810) (lf 6715371531134182948888) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 104466222612656) (lf 9224317903835385970762) (lf 104466222612656) (lf 104466222612656)) (lf 8523472943) (lf 927820693310300176)) (node (node (lf 1302559) (lf 9076743914961557405704) (lf 1302559) (lf 1302559)) (lf 5302214671) (lf 1121531563521802424) (lf 1116978477548462108)) (node (node (lf 130304812884133) (lf 8560199055398266290190) (lf 130304812884133) (lf 130304812884133)) (lf 135804653068499) (lf 3195149) (lf 1080958476085649452)) (node (node (lf 3825639465) (lf 134151559610406) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 3539297) (lf 1116994973108994106)))) (node (node (node (node (lf 1122313) (lf 1080977167783411779) (lf 1122313) (lf 1122313)) (node (lf 137451571470490) (lf 115462009143366) (lf 137451571470490) (lf 137451571470490)) (lf 1908841) (lf 3277173)) (node (node (lf 792713258540826760) (lf 9150539918246993887276) (lf 792713258540826760) (lf 792713258540826760)) (lf 1712265) (lf 68727597867061) (lf 711652306357305368)) (node (node (lf 99517413531813) (lf 135249326424076) (lf 99517413531813) (lf 99517413531813)) (lf 5436448785) (lf 9372081034554964132026) (lf 1080950779504255006)) (node (node (lf 1450033) (lf 137449289236506) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 3326245) (lf 981880387217866798))) (node (node (node (lf 10403029131) (lf 981902372551442499) (lf 10403029131) (lf 10403029131)) (node (lf 16980091053) (lf 135255500439656) (lf 16980091053) (lf 16980091053)) (lf 16846266603) (lf 3506557)) (node (node (lf 204809) (lf 90169080578056) (lf 204809) (lf 204809)) (lf 113813212455051) (lf 69827109511255) (lf 981874339165716504)) (node (node (lf 22542605918217) (lf 9224317869750525509644) (lf 22542605918217) (lf 22542605918217)) (lf 1522266157846519874) (lf 8523833463) (lf 927833887449874467)) (node (node (lf 11879653521) (lf 7748380198661611896868) (lf 11879653521) (lf 11879653521)) (lf 122610245001371) (lf 3162439) (lf 954862087988478004))) (node (node (node (lf 112710479126669) (lf 1135039055815114819) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292319) (lf 135256305746036) (lf 12819292319) (lf 12819292319)) (lf 139104396091597) (lf 774698303698001936)) (node (node (lf 6862900449933387776138) (lf 115457848393736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 114912724082829) (lf 2039929) (lf 810737553593761820)) (node (node (lf 8560118009301034123428) (lf 115458251046926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16443416787) (lf 3293443) (lf 837764093187670060)) (node (node (lf 11437512784544570728486) (lf 9224281854147646013476) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8389369933) (lf 3195219) (lf 1080963973643681827))) (node (node (node (lf 113810124972175) (lf 9298239960631389061144) (lf 113810124972175) (lf 113810124972175)) (node (lf 1745101) (lf 9003056058540317540434) (lf 1745101) (lf 1745101)) (lf 1974385) (lf 954842291477438480)) (node (node (lf 122606218076303) (lf 84671790792716) (lf 122606218076303) (lf 122606218076303)) (lf 114912858300559) (lf 69827377979483) (lf 1144000075715338268)) (node (node (lf 1062952877965025444) (lf 9076743918260092289038) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 999917878962176198) (lf 3244303) (lf 1135001672419401772)) (node (node (lf 12416639157) (lf 7748542329347709157414) (lf 12416639157) (lf 12416639157)) (lf 17114587351) (lf 3260771) (lf 927853684363739212)))) (node (node (node (node (lf 10268844169) (lf 1135020366734786638) (lf 10268844169) (lf 10268844169)) (node (lf 8389107765) (lf 135253218738246) (lf 8389107765) (lf 8389107765)) (lf 197920146923560) (lf 3277175)) (node (node (lf 936845489248239752) (lf 9150666024534118629430) (lf 936845489248239752) (lf 936845489248239752)) (lf 15638077577) (lf 1675407238955171892) (lf 756688304778575896)) (node (node (lf 98967590576290) (lf 135249326424076) (lf 98967590576290) (lf 98967590576290)) (lf 16174948559) (lf 68727732084845) (lf 1134993975838007326)) (node (node (lf 3288702993) (lf 137449289236506) (lf 3288702993) (lf 3288702993)) (lf 16711884953) (lf 3309863) (lf 1080959575597277230))) (node (node (node (lf 13624369291) (lf 1117010363385823299) (lf 13624369291) (lf 13624369291)) (node (lf 4228341815) (lf 129755660517446) (lf 4228341815) (lf 4228341815)) (lf 1941613) (lf 3441023)) (node (node (lf 118759605084296) (lf 91268592222216) (lf 118759605084296) (lf 118759605084296)) (lf 120410416439435) (lf 1684415537923153974) (lf 1116982327987077144)) (node (node (lf 89462576903014139050622984) (lf 90169483231246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 133605092909203) (lf 140204578693311) (lf 981877088682983464)) (node (node (lf 1482805) (lf 115459727441956) (lf 1482805) (lf 1482805)) (lf 138003407855771) (lf 3293511) (lf 1080962877555081268))) (node (node (node (lf 918828891648401546) (lf 1135043456478969976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 17114325151) (lf 8560235114981610897478) (lf 17114325151) (lf 17114325151)) (lf 1135039063399415980) (lf 783705504496336912)) (node (node (lf 8043618171440365453450) (lf 135249057988616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15906513101) (lf 136905775554793) (lf 927827290380066844)) (node (node (lf 8560118009301034107016) (lf 108861181181966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 65426781003847) (lf 3449251) (lf 927836086473162787)) (node (node (lf 1107989974287311014) (lf 1359910) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376087631) (lf 3359067) (lf 1144014371850010678))) (node (node (node (lf 927828394321764490) (lf 7896026204447548293148) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 179226167271490) (lf 9076861049233799479378) (lf 179226167271490) (lf 179226167271490)) (lf 132506990739664) (lf 1080943082922598416)) (node (node (lf 999903581552459918) (lf 7453223273088327909388) (lf 999903581552459918) (lf 999903581552459918)) (lf 122609439694991) (lf 69827243499579) (lf 783713201077731358)) (node (node (lf 1433647) (lf 7453223280784909303834) (lf 1433647) (lf 1433647)) (lf 1108007568553951430) (lf 3277079) (lf 810743594935025710)) (node (node (lf 12416622761) (lf 9076743931454231822374) (lf 12416622761) (lf 12416622761)) (lf 17114587295) (lf 3211625) (lf 1080976071694614604)))) (node (node (node (node (lf 1138699) (lf 1144027563506122819) (lf 1138699) (lf 1138699)) (node (lf 12685107381) (lf 129755928952906) (lf 12685107381) (lf 12685107381)) (lf 136355549880488) (lf 3449251)) (node (node (lf 5704491033) (lf 8707493781512778776584) (lf 5704491033) (lf 5704491033)) (lf 50033081294923) (lf 139104933028021) (lf 810737553325326360)) (node (node (lf 1324087979945549858) (lf 9076689873965052117004) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 14027432081) (lf 139105067245805) (lf 774711499381112872)) (node (node (lf 7583703057) (lf 9002902905366661087258) (lf 7583703057) (lf 7583703057)) (lf 67626072694811) (lf 3506477) (lf 1135002771931029550))) (node (node (node (lf 42333143965709) (lf 1080983764853276739) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341879) (lf 134153975529546) (lf 8523341879) (lf 8523341879)) (lf 62129722466349) (lf 734170311808974864)) (node (node (lf 50031738724379) (lf 108860778528776) (lf 50031738724379) (lf 50031738724379)) (lf 1053962173263995018) (lf 136905775308983) (lf 1144003925751349272)) (node (node (lf 92919941079177) (lf 7305658328797149446158) (lf 92919941079177) (lf 92919941079177)) (lf 1089988771796639890) (lf 140204511576254) (lf 1134999476013858856)) (node (node (lf 103366442524836) (lf 111061680865316) (lf 103366442524836) (lf 103366442524836)) (lf 1126021967331868826) (lf 3244363) (lf 1144013269854871604))) (node (node (node (lf 25840603766799) (lf 5829873772398985314328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564849) (lf 9224480031222948347974) (lf 1564849) (lf 1564849)) (lf 8523751531) (lf 837759150552727568)) (node (node (lf 10537353356) (lf 8560199052099731406856) (lf 10537353356) (lf 10537353356)) (lf 1062963875027697804) (lf 136905641238713) (lf 963859940924637212)) (node (node (lf 97318390243469) (lf 8560181040999756775438) (lf 97318390243469) (lf 97318390243469)) (lf 119311441748167) (lf 3178761) (lf 981879287706239020)) (node (node (lf 1515577) (lf 129753513033766) (lf 1515577) (lf 1515577)) (lf 8523604047) (lf 3408225) (lf 963872585778118714))) (node (node (node (lf 9346855575561) (lf 7895963155152276619294) (lf 9346855575561) (lf 9346855575561)) (lf 1712327) (lf 16577896691) (lf 1116971880478695440)) (node (node (lf 319523) (lf 7453232280287582666764) (lf 319523) (lf 319523)) (lf 936862535504150670) (lf 140204713140411) (lf 918821190502998046)) (node (node (lf 97318524477583) (lf 7453232287984164061210) (lf 97318524477583) (lf 97318524477583)) (lf 8120901717) (lf 3391773) (lf 837765192699297838)) (node (node (lf 16711622825) (lf 1654858) (lf 16711622825) (lf 16711622825)) (lf 1777873) (lf 3178861) (lf 1135019264605519907))))) (node (node (node (node (node (lf 1335435) (lf 981897979403911246) (lf 1335435) (lf 1335435)) (node (lf 104466222637210) (lf 2015350) (lf 104466222637210) (lf 104466222637210)) (lf 1925283) (lf 3457393)) (node (node (lf 97316511015053) (lf 9150395803058917769260) (lf 97316511015053) (lf 97316511015053)) (lf 14564253833) (lf 16846315731) (lf 1144003925214478352)) (node (node (lf 1315075283132653602) (lf 111060070252556) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 5436465229) (lf 9372081034555501134042) (lf 981871586225709086)) (node (node (lf 104465417232526) (lf 115459056353306) (lf 104465417232526) (lf 104465417232526)) (lf 16711885015) (lf 3178789) (lf 927837185984978990))) (node (node (node (lf 5033287691) (lf 1144030862041055267) (lf 5033287691) (lf 5033287691)) (node (lf 12685058205) (lf 134154512400466) (lf 12685058205) (lf 12685058205)) (lf 1007723) (lf 3391869)) (node (node (lf 5838921753) (lf 7748272096877392019464) (lf 5838921753) (lf 5838921753)) (lf 99740291233317385788735498) (lf 1117027414004367540) (lf 927825091357073432)) (node (node (lf 100066833784994) (lf 9076707888363561631756) (lf 100066833784994) (lf 100066833784994)) (lf 50033618231379) (lf 139105000063164) (lf 837761900606865448)) (node (node (lf 11879686313) (lf 9002920919765170602010) (lf 11879686313) (lf 11879686313)) (lf 138003676356819) (lf 3473729) (lf 837768497676632116))) (node (node (node (lf 95117487743115) (lf 1117024657037197379) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819325087) (lf 134155988795496) (lf 12819325087) (lf 12819325087)) (lf 13429788191944845393964) (lf 711647910458277904)) (node (node (lf 120407060603027) (lf 135249057988616) (lf 120407060603027) (lf 120407060603027)) (lf 12249124504285802504204) (lf 1117028513516011702) (lf 774704902311346204)) (node (node (lf 101716168319113) (lf 1163278) (lf 101716168319113) (lf 101716168319113)) (lf 7852433491) (lf 3227907) (lf 810742501865848876)) (node (node (lf 1098981675520925860) (lf 9076689887159191650340) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389369947) (lf 3490125) (lf 954863187500105782))) (node (node (node (lf 9961593105863934074890) (lf 7895963151853741735960) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 581699) (lf 9003056054142271029322) (lf 581699) (lf 581699)) (lf 1648386740367212590) (lf 927831143100301328)) (node (node (lf 2080595983) (lf 9224317867551502254088) (lf 2080595983) (lf 2080595983)) (lf 5302181903) (lf 1121531562716496056) (lf 1134992876326117404)) (node (node (lf 130303739076749) (lf 9002920913168100835342) (lf 130303739076749) (lf 130303739076749)) (lf 135804116164807) (lf 3244301) (lf 1116987273641484332)) (node (node (lf 3825639449) (lf 7748524314949199642662) (lf 3825639449) (lf 3825639449)) (lf 17114587355) (lf 3162467) (lf 1116994970222878778)))) (node (node (node (node (lf 22541666230281) (lf 1117005965339246627) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705688218) (lf 127556637229126) (lf 137451705688218) (lf 137451705688218)) (lf 66528037642281) (lf 3309941)) (node (node (lf 936828446616682632) (lf 9298113870836938735660) (lf 936828446616682632) (lf 936828446616682632)) (lf 1908953) (lf 66528305913909) (lf 734173610880778264)) (node (node (lf 810742502202319010) (lf 137448349712396) (lf 810742502202319010) (lf 810742502202319010)) (lf 7583965201) (lf 9298289549712696230074) (lf 1116982328389730334)) (node (node (lf 3288719405) (lf 108861986488346) (lf 3288719405) (lf 3288719405)) (lf 14564368537) (lf 3162407) (lf 981880382318731310))) (node (node (node (lf 13624254603) (lf 1080981565829988387) (lf 13624254603) (lf 13624254603)) (node (lf 16980091037) (lf 135255768875116) (lf 16980091037) (lf 16980091037)) (lf 15906726091) (lf 3539325)) (node (node (lf 5972893705) (lf 7748371176069194350600) (lf 5972893705) (lf 5972893705)) (lf 129207314784459) (lf 69827109511223) (lf 981868287690825752)) (node (node (lf 57727112241189) (lf 84671925010446) (lf 57727112241189) (lf 57727112241189)) (lf 120410953392339) (lf 14093884496544902398014) (lf 927833893154439208)) (node (node (lf 16174686377) (lf 9076545771971115532324) (lf 16174686377) (lf 16174686377)) (lf 138003676356763) (lf 3211591) (lf 963869287243235380))) (node (node (node (lf 112711552868493) (lf 1144046255204073507) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325175) (lf 137455463252086) (lf 17114325175) (lf 17114325175)) (lf 139104396091565) (lf 774708755769425936)) (node (node (lf 8043492070650799079562) (lf 127552476479496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15906480331) (lf 66528440393833) (lf 819744752848519196)) (node (node (lf 8560081976655523119240) (lf 129751902421006) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16443449557) (lf 3318163) (lf 918828887084204067)) (node (node (lf 135802102669479) (lf 9076743930354720194596) (lf 135802102669479) (lf 135802102669479)) (lf 6241755165) (lf 3277139) (lf 1080963977066709046))) (node (node (node (lf 113811198713999) (lf 6715326497336932417564) (lf 113811198713999) (lf 113811198713999)) (node (lf 1736908) (lf 9076843034835289964626) (lf 1736908) (lf 1736908)) (lf 7584194665) (lf 963859940119330832)) (node (node (lf 122608365592731) (lf 7305604284502109274124) (lf 122608365592731) (lf 122608365592731)) (lf 114912858267791) (lf 69827377979451) (lf 756694358199435294)) (node (node (lf 1062946280693858444) (lf 9224317870850037137422) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1108007568621101266) (lf 3408145) (lf 1144008874291871788)) (node (node (lf 12416639145) (lf 8560199068592405823526) (lf 12416639145) (lf 12416639145)) (lf 14967038111) (lf 3309923) (lf 927853678659469379)))) (node (node (node (node (lf 11342585993) (lf 1135020364117164099) (lf 11342585993) (lf 11342585993)) (node (lf 4094009373) (lf 137452242026566) (lf 4094009373) (lf 4094009373)) (lf 16712081641) (lf 3309943)) (node (node (lf 14161240211) (lf 9371927876426256826426) (lf 14161240211) (lf 14161240211)) (lf 15638143113) (lf 139104933028083) (lf 774708756306296856)) (node (node (lf 1368103) (lf 7748524300655548481548) (lf 1368103) (lf 1368103)) (lf 14027448465) (lf 14020088513050675216444) (lf 1144003926154002462)) (node (node (lf 7583703085) (lf 7453376403172240179226) (lf 7583703085) (lf 7583703085)) (lf 1794139) (lf 3326247) (lf 1116988376039227438))) (node (node (node (lf 909811796654784651) (lf 1135024764781297750) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4228341791) (lf 134153707094086) (lf 4228341791) (lf 4228341791)) (lf 68726792478765) (lf 3506559)) (node (node (lf 1269787) (lf 7748380183268449107976) (lf 1269787) (lf 1269787)) (lf 1053962173398221003) (lf 1684415537855774774) (lf 1116976278525206552)) (node (node (lf 89464347826477860678582280) (lf 90169483231246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 133605361344659) (lf 140204310257855) (lf 1080956280485314600)) (node (node (lf 7852171301) (lf 127554355527716) (lf 7852171301) (lf 7852171301)) (lf 138003407790235) (lf 3342663) (lf 1116991674574110772))) (node (node (node (lf 918828892453707914) (lf 1144050655733727352) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1441185969646010416) (lf 8707809067571555745862) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1080994218401956012) (lf 810737552788455440)) (node (node (lf 8043618172539877081226) (lf 7748524298456525225992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14027432077) (lf 136905775554777) (lf 927831143905607708)) (node (node (lf 1417261) (lf 111060204470286) (lf 1417261) (lf 1417261)) (lf 5839151175) (lf 3482023) (lf 927836092177694764)) (node (node (lf 135252682408119) (lf 108862791794726) (lf 135252682408119) (lf 135252682408119)) (lf 8523604059) (lf 3391835) (lf 1144014369366499382))) (node (node (node (lf 927837190414786698) (lf 9371783744745506291740) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1468220762757849154) (lf 9076897078030818508882) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 132506990543024) (lf 1080953530431176720)) (node (node (lf 122058542669966) (lf 7748371178268217606156) (lf 122058542669966) (lf 122058542669966)) (lf 122609439662223) (lf 13946306041455445885018) (lf 810737553727979550)) (node (node (lf 3288719375) (lf 7748371185964799000602) (lf 3288719375) (lf 3288719375)) (lf 1777753) (lf 3293463) (lf 819750800632234030)) (node (node (lf 12416622745) (lf 9224317884044176670758) (lf 12416622745) (lf 12416622745)) (lf 1585318752055656528) (lf 3228009) (lf 1080976068271767619)))) (node (node (node (node (lf 1006739467) (lf 963886879429279828) (lf 1006739467) (lf 1006739467)) (node (lf 12685107373) (lf 135253487173706) (lf 12685107373) (lf 12685107373)) (lf 1925227) (lf 3539321)) (node (node (lf 5704687641) (lf 6124958618387998687240) (lf 5704687641) (lf 5704687641)) (lf 50032947060747) (lf 136905641074869) (lf 819744752580083736)) (node (node (lf 1324087980348203042) (lf 9224263826554996965388) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1974481) (lf 139105067245757) (lf 783718705078321192)) (node (node (lf 11879702701) (lf 9076689881661633511450) (lf 11879702701) (lf 11879702701)) (lf 67626072629275) (lf 3506487) (lf 1144009971319816227))) (node (node (node (lf 42334217707533) (lf 1135026963804553306) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243487) (lf 135253487173706) (lf 4228243487) (lf 4228243487)) (lf 68726792233005) (lf 684626312694005776)) (node (node (lf 50031738740763) (lf 111059801817096) (lf 50031738740763) (lf 50031738740763)) (lf 1053962173398212746) (lf 140204310421719) (lf 1143997876692082712)) (node (node (lf 128104447402149) (lf 7453232281387094294542) (lf 128104447402149) (lf 128104447402149)) (lf 1089990970819895442) (lf 140204243140798) (lf 1144006675268616232)) (node (node (lf 1098981675520925860) (lf 127554355527716) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1126021967331803290) (lf 3293515) (lf 837769597188259894))) (node (node (node (lf 43432789811215) (lf 6715317487938654404632) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548473) (lf 8560235117180634153034) (lf 1548473) (lf 1548473)) (lf 8523751503) (lf 837748700024881168)) (node (node (lf 12617752730) (lf 9002920909869565952008) (lf 12617752730) (lf 12617752730)) (lf 1695823) (lf 136905641107641) (lf 963856087936163868)) (node (node (lf 130304007577765) (lf 9002902898769591320590) (lf 130304007577765) (lf 130304007577765)) (lf 135804250415315) (lf 3211529) (lf 981879282807103532)) (node (node (lf 3825655861) (lf 137450094542886) (lf 3825655861) (lf 3825655861)) (lf 6375989279) (lf 3473761) (lf 963872580610580538))) (node (node (node (lf 26939175854089) (lf 9371783745845017919518) (lf 26939175854089) (lf 26939175854089)) (lf 1777863) (lf 16846332147) (lf 1134986279256350736)) (node (node (lf 1351843) (lf 7748380185467472363532) (lf 1351843) (lf 1351843)) (lf 999913480378728590) (lf 139105067229403) (lf 927831144039825438)) (node (node (lf 105015105872015) (lf 7748380193164053757978) (lf 105015105872015) (lf 105015105872015)) (lf 5973385241) (lf 3473693) (lf 918829992434565166)) (node (node (lf 16711622809) (lf 1720402) (lf 16711622809) (lf 16711622809)) (lf 14899937488) (lf 3244397) (lf 1135019267223158860))))))
set_option maxRecDepth 524288 in
private def p19705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5631383d68ae72b542b9887696930e64196454b84d6152a44ac4cf112917fe00f85fe968f169c20a45af854616bc2dd4b458ac616da5a1c13d0249176e21685da968310bc01782d305752cfe21782ba967b07cc2734b3b845605c259cc1a508ed2cde00c81fb01692cd62378b0308892cce24383b5012e0cfa598c07900ea2cbe0d18094965b07b40eb454b86b2152a595c247040d04760e5811c9653067c0884b27876a025c57f462982ae18a2592c26104c60702591c225033e0992590c38f016518560d584768b2718542c94b1f86aa09d258ec3ef06dd2c6e09f8124963307d40a94b17957e06bc0d581108293052458ac1b902252c4e18e8ae69623144428382230a512c3e1148528961b07cc27241db86720d4c13a41d983b6096c0ec4b0b872e0d4c57f4b09870a0dca583c3a707fd2c16287852904b214fa581c5fd0bcd2c061a6826e95ff121c1a04afd810e014257dc59704ed15b615185bd0ad92be618d847695ef0c5423b4af588de104a0a0c1410249143610885a88a171434202850a95e704b40834aeb85c209da54cc34304dd2a361c384e48c670e5c196462982560442087c13d021d124e26784928bc7178c201462384de0d0c13a862195320ca22a5c0ad015615d42a5461d83de075a102c203040918660dc813b0225081610282648c2708bc07145178c32189c28b460d82720492304c35305be09ea302c22d0a5117fe03e8a8f0ace010a2fac12b02ea04922f9c21f02e117be13580028bc7174419445e1951a0a8a2edc0ff158d176601a8aea8b8f07bc2e3410781f6041a13ac26704e9042607d8108854709a415142a584d20a92153c269054d16862f185d88007168400145798b4215e22b1c5a10ac515de2ed85768ac3176c2b045c98c1217222e2c6090b89175e31485d68b8718a42e145d58c6617522efc6050c19177630985fe8acf184c2b345a78c4617d22afc6230abd154631085f2880717bc20143f78bbe0fda1ebc5dd07ed095e2d382568007154400143a187ae13b41e383a0865309ac194432d84d60cb208ec0fd0239046e07e811a84ef099c13b4303884e0c0a085c0fb021504960808124824f04040934129820204a2091c1010245044607f8110821f03fc087411581fe04522ccc61d0b3116a612b83f70bc216a22d1c5a304ad16ae12b85ab0b512bc6015808500a92bbe0428074946310ac2118a1c8607108451842fd82f2275a0c5c30307f60bf20c2c18504ba062a034c17905ce01a2300c4270c012a761738a9c84e72a0c139411f83920d4c08f4aed86b609da034c02500d12bae1d982be8c2b181430a45af8c4616bc551c26704e502ee29680ba954310845494a9584ce09dc31bc4690c0616c21d0c3a10a5e17642f18636823f099c550811e8c07184c3014a8584ce2a12545ca9502391806296846a8be3188c30045eb8be2100a2b6c5eb1515151e07e8aa280d3039c03480030a8e15b2574c49908152b9e0d4809095cb0c8c0d8809295c708bc2934ae186320ffa56fc32101211286250852495bb06a40b849958436146244bc38507d6220618983fe90ff02fc278899490f300bc15c460b871202ca2b9c60b0bc615ca43bc19d061e020a2cdc02d0b3521ce204800a8b0318b42f185808c0f11f420540bb817621e443b80bf10e502ee440887f0176225a238c60708e1220605e80b911012b6e016800a8b4b169412b457d8afa036a2b8c0330015155e2ab85708b0718cc2c14ad9880a128a089c0ff0225179e2f384028b37025c005455b8ab6166a56bc03500152b560ce830f08e1189e314862695a712042054ad18c56155c2e282c6959f082406b455d8c421572566c0970062002a085c1b702152b2e1f883fe9593095c26885550b49031e11380c701bd2aee55d83ba94f7098c12d8a7a958f11fc2054ac5833e05c2069c38b06a10346069800501a12b0e18983e50c360ffc1548ac1871609ba55fc31f08f52af623784688c370c4c30d83fe95770cec19e8487077d2ae615482dc938f03fc080814a8c3709fc17d45e58906130a2f0c55b0bc9171e09081d28aab155430d457d87ee15f431485dc8ab315642f083f68b3b271c1ab89ce82b708641e6843f02b60b1c2ce85e30b8d18c63198630956f0aa41dd49cd93a20e6c4e64ab58722139a559c53309892ac62168458955f106c2744aad885a115a555c48308152aa6216840a954f090c10345cd872602d22c8c5cd0b212a96309856c8c0f095c30386090b4d189630986248bfb18842fe4aa3952a046a2f4c5e9080516d62c985758c0a15d22cbc5db0b69154e2a985969543165c13b85530b6d2a6e1358a9a8ad7188c2b54a9f8b6a176c2ca454b8a96000a54ec26b06aa2a6e13b832d153316bc2e6c6230b9916f630985bc8a831504001458d8aa6163254bc2d104dd0cae135832a9513000c544810a8ba3176c2e845ed88060cac2f685cf8c0a173a54ac4030b22188c2f44a938bda100a2c3c6210b0d151e309854695230214015807694ff29fc15345bf8bb616fa2a4c2a50b7a1524547c547000529fe53f85bc951b2a042dd4a8b84d2100a2a2c5450b21153e20185ef0a9b153c2a680029513161c3108540808b03640224a878056002a542c277150716bc2a2c5450a87150c0014a818c4616ba53fc54914fb17ac201411f81fa047a53dc1010301) (ReplayFast.packedGroup 6 0x5de01782d100a904d62ae801080cf07b4093404793f6167c5cd85bb008e0c845738b55011d011e5cd859f026a01ec4a382e700022a8c2d685b10aba15442fe8aa500ce05dc0bd804702ce2d5408888bb0256004209ac13f0f2204440ae83210125011e5018b9b01f603f42008a0108de2bd4314841102560b040f4811102ae0574025804708862afc370821b064216941068599001a04d22ddc59f173616ec45d8b55128e27ec173859f0b7622ec5cd87cd154616c43018791140210040b3815d14062afc373846f157a19d4189817506021a361f9868c8b771f344fd881902ea251c173859f17362a8c2d6855d105e059c0ae8a03030e16ec3cf482f9736167c5ab859f173e049a413c0df00a120664a389fb05ce2a8c2d6855d0b3e2e7c09246e79402280c5c486e68f9b251c4fd82e70b3e2e6c0008903154616c455287cd117601f4332806706260c040ba83f916360a623e6cb9b0b3e04f400d811316aa07dc3e681248af30d6c2bc47cd9736167c09e8b230f3f092c0934791827a2c6c0898b550f07049c12581ed16451da60f881268e9f19fc17282e714651c2612a83f501e91b9e2378808821f043c0f68b6e8d1b1e4402e87088cff255417089568c9b04fc0f981268b3f03f44ea45598ab2167c3c884651011167e230845f0f05156640c884f08c61e7a235c3f1049e14ea233c1a508f5105613782bd07160f94440434584f60b2e1f18aae839b04540fa8110808709845cd80fd13aa0ca445d81cd128e0b2c501834502ae08b40b18903011a01f433f8127000204ac09f8043157e10e433a4345973603f44ea8329117607344a382cb14060d1411382291092280423582df04be098420a85b90256119c03d805f00a2016401789fd05c627ec13d8319070a02d41ff83ef015a1a32233c8bb002215842fc841308da1d3c16b80930c9a10ec33f44159406251c45d8903011a01f4373864d08762afc33a4345822a2e6a165cba508d607344a382cb173603f44ea816510920ca422a845908da03f44ea8a011176049c09584130bf20b6c2b0890300fa0042165c42f05ca27f20e6cb9b01fa2754194846b05be09840e68a0302ca2124093812b068a0b2c4fe82e113f609ec3b0841508b60c8416d8094859700cc21782bb08aa0b2c23c4415870a0d4c5008b9b02ca098420a85f90b2e16fc13a89fb0ec20004200845508b610bc21682c1063227f450483ff054a0d8c1cc89fe882b2e6c0b28413082a11b422f845b05b60b5408a890304da0ffc0dd82270dce0fb4502848b104d0d1607e89d517360ca40e68ba514050ca609e85b8839b10d407e89d508d6097c1308b9b080222ec2dc812b027e280455f8af508de17e42fb87cd0b2e15842e885dd0c060044009830b025205d4233852b07ba08f43b4882f04ea0e144fd81cd037604540ab822b02c6111437081e1807a240a0e6c82f0f9a078407e8a0509d2210c5cb8381140e07341b3859f13fe15641a283288ed314ac1a984b3140e132c264847d0eab0e4427446e78ed21b9c01d867e88d703f44ea846b024d1b562a88af488d711ac5018b9b01fa275409481750b7516e60888225022511ae07e89d5024e04ac5d08b9d1736059423585b9174a00042008ba688d72e6c0b280fd13aa2d5445d825f0aba00445d2845b05b60454481822708d61d5401d86d497532e6c0b28001080216c42de8ba5174f115422d842f05820a8e15189fc974b2e6c0b28ba3845204525d0c0fd025227525cfc12b17292e765cd80fd13aa1ff4424c13f024d1ff61308761863e11e23a7c7610fe61d3c21d87fc8ec31d8421e84390ed11d863b0843f10912e6e07d89b097330fc429e45698002019c008855d0ad12e5e3e6884f095e210a5cac0ad00252e4e1c98b3697230f941f58340971f0ec457f457984ee15e40554aaf870a2b82438c27f07fd180612683ef01ed17c61f9861a8b771004095813f14022af44388af488d705d40dd8229155e2e3c16f80010802115422d8405085e10b416089fd14120a8c2dd8a810be22a8c300846b13f6281c295827909852e3e5c5813f02212abe1c88aaf02212e3622a82290a492e2e18a81a508f12e2618f8474970f0fbc07845798af216da2b2c3830abf0fac1ff4043808600442af8564970b0ec415e42a788560e7c1534b8384d229fa578c02b010a2bc40298b0d8456037a25ec4bd16192e061c384e696ff07f4557458187a2010421f80db0b0214625bec3ed049e130429d4b3f859e2cfa5bdc22d08a2149a5bcc39503fe02d25bbc39501652dd61ca84e8841f0ec424382bd000a0cfa106c05700a606a404941438286073c09341c5841a096410741c3838a097c0e14b73803e15325b8c2df154518a6209862908892dbe09e812696db1cf439b843b0e3521c630185f690df0f8412085a88b4f17a42d38af490c321c4051886090bf21bc052885e96d70cc41374b69812e0ed40674877880e102428380cb0a1115fe06d88770aae15fa5b3c12b08292a2e07e8a8a96cb04c408d4b6381be014a5b0c0df00b12d7e2c3810896bb11bc3b24b5b806601e25acc03507660af2581c02f05a20aea2bec217008215f2223cb03088d2d5e090811096ab04f40884b53836e04222fdc1010815154e08d85530bf51526134854896a3165c5514b4f82f2046a5a6c7a108be1e4a5a5c0ff0815)) (q (ReplayFast.packedGroup 6 0x154e2d0862c80d3099c034441388de04c42a98412974f10842a74ba5876e0afa5d0c12903de04925cec08500352e6e0428050972f16dc2e98632937f108450149ab824a04a40f781548b1326fc09889aa888b16242224b858b1a2d4a594cb2900352dfe0978133116d2dde294850e96eb10845084b6f86ae09da5abc25101e52cd61ab827496530e4c0594b2387ca0efa166c02f059a0ffc17582ba962306ac0d8805495db0bc41664ae783f213a2564c21d037d16262ee8588818f031c02b4abd8b6e09d2553c24304c90b3616683fe8c3b04a430e8124954b2c3402a499584862652551c22101bd157e15f859f0abd29fe5538207132b0914094495780a608ac02a416984a614f20b0c16902c20992427c1fd09d121260148002868b0afc1a282ba8c6709dc16f8633057d210e40485ea905f0b2c15f4819834a06022f0c4290bc1178e13585e28b4f10842d3457d879e15f231bc02f0c6d203e13e8870882b105415d480984ce16ea221c2cf0885159607f85648b0308642c045bd84ce2bb20a8c42f0b79053e0a88263029d128601784a08fe710c45c242a780520a9a107c431041d1f361e889948b8f092c2e3449f871a127a2acc2550ab103e612a80f88f670e445bf479f83fe2dd225ec38709791e460ff8b768c432c7c1aa86208e5b0e5c1a983408dcf097413181d28dc30d1c200468d86b609d22e1c167022111c6243840a861f06741878470858b0c3401e83d70b860b12342c02f057919d6242836706811756217802f05a60af22bdc5d50af519961e384f10745145e296851510b50bfe21182fe83d707ac1c08ac889a7145c269464d897214fa12bc55704ad18de1688b03057a154456146298b7616dc55145e185c209bc16085e115d518361c583fe8c0707dc2fec38f0169127e0fc849f09d117b61a783fe8b7b0b3c15e45bb81fa000a2b4c429004e15a22d8c31304f510de07d810b036e100c21b84948b5308b40cf816a8b3f0af418882be8af310b423f851d0a1d15a613482e514fd15960b787508ab30fd429d44ff880a0d02250c2d1057111b62188b10888f0c442438aff0aca0cfa221cb3f07ca0af2200c26b0bd90dd60ac810686e3108459a42ff8a2a111a033c1f500cd05ce0b3811482df05bc130817283cf006c0bbc38502cb0c841ff415d86ea0fe41b8410f83de0684090815281f30fd407b404382ca057c132401182ba058c13240018b3e00040928b9b165203e2000c10f0b3e000400880430252020413d8559011b093c1f684c10a7d020617782f710e1010e00880430b3d00465cd859f027a22ec09c89470022240c046807d010100465cd810f0022059c16d846d022a116c137842d015f08a42504081928e2e6c000859f021e004403f89fd05ca04f445d812b0cea15a4332827d08c20bfc1f8868480ff0b3c217826f1696114c22b827f04fa12640b283ff0a4a0bc427f82b680232e6c2cf8001027a22ec09f8a01027604e4095810f0802280c2378af50bf217dc13f827d0ac21774009801100f615e44fe85b1128e01f403f8081120605dc1688157021a058c3f983ff08861ecc13283d3042a0f340f38233015e16a22d8c57913fa04ac2cf8001173604f445d813f1402280c57a85f90ac2004403d803305e601dc021c17f008515e6095859f00022e6c09e88bb027e28045018af50bf21584008807b021e11bc13e829b0b6215e448182c305ba1fca2bccb9b0b3e00ac2bc85bb02c6045411380508b630a6c095859f00022e6c09e88bb027e28045018af50bf2158400885f70c06043c237827d0802251c17286e7157a0bfc0ba868c8af300ac0bf8073049a04a22a8c03305e60aea236cb9b021e059c16d8456821f167c5cd810f027204fc3b0410f8b3e04940d280f98b3e0494093824b173616e42fe8112808f06943b040019736167c000804701f205fc5a140f981f22e6c000859f027a0ca4314812681f32e6c2cf8001008e03e4087817d1685043e5cd859f000204f4023810f02fe0492087cb9b0b3e000409e804704ca043c0b880850ed2006a07ccb9b0b3e0ca4000c59f008e2e6c07c813f163605fc0be8001083a193430640018b3e011c5cd80f9163605d400089fb080211b42a885b113fa0b8431b8aa28aa30c7c59c40f981f215442cf8b9b0ec209741308139034a18a409140f98aa222ec000859f008e27ec2de80f913fa0b84370857902511b865d48aa28b7b011c2cf8b9b02fe05f402185bd0c1b16e413245bd8b3e011c0bf80430aa2280400089fb173616c44fe82e110121cb4207880f03f2044a2d8c033167d1546000859f008e27ec5cd8b890dce0b844fe80f902fe05f402185b90226019c13240438b3e16ec090804281f300cc07c855900f209541fa853d0a7e11a62188aaa854700cc03b40018002280c16f804713f62a8c2d685b10aa2180c2cf8b9b0546280409f8b1b0222044c2dc812702fe067c2fe42a38b3e100457a85f51579000616f859f13f62e6c200800108da0c5455185b10c0611a40ba8b1b0c1a11e2000c2df13f62a8c2d885bd17360b7c2cf8047000209bc189838b053204fc58d841d022605fc3268b2302210006000840105820b3c15145798b3e072431481d1140e02b42bc4629973616ec088811302be17f60f682648b77167c5cd85a5827204ec1324599812e27fa0bdc38709c1) (ReplayFast.packedGroup 6 0x20c28c86270add0286050809f0d15209642a8825091e1ee25e8c40901fe070c0fb8bd0875f002400380ed019e01e406683af048a32561118208992710d40ac82c30ac9324607f821f02d5291e0db8a46889f08b407f844f035605b260fc009000e307a647c101033e060a646c73d08761cda5cdc0071735322e0048007043a307a59dc0ff1675322609784d2990f00644e34c85807600f43a84c83880e03fc0b78453035605aa1d1c3d5060e0e8a640c1e9081e134263ccc7904f531fe1a482ef158531f6004840a98f7033c110820898f30f942d883fe983308bc06f4bd7915a2f060db88d296cf2c8c1a04a9f89020d3413b4a31890e2aa230bc399170517e65188bc117ad12d6218855084ef306419e411b82362a7c13b445d804e000a208c5f9099e12d422e8410896b133c30b85f9096a07245b3812698ef0b3c1374c7585e62cfa0afc15f035e0442639c033088531c61cd854890eb10b460a486190c221d2637c431171e0ec400282be98db121c19c4bbb88422eea635cc5716dd0a9e17082a698d30b3c217845298cf196c08c865298cb108420144238846100a631c357150931862c685ea98bf008455e4c5d8042153262dc55d0a8131660b88110865b09ac1964c57950217a2196cc5706592af61338abc8b5f10a417085ae98af000c2e94abd80062af262ac4831695314e067820698a30d441374b4b885a2d2a5b9c16d05b605aa000c00116e525f6000897c84e7000413948438002210a2f1c0010bc52ebe0008bae974f00045d340fd800203f2150c00105412a260008a88950700045414c178002305a424c00110911b8600086e085ff000417f454f8002153a2b4c0010ad110060008400970700045c14aa180022a822d3c0010b4d152600085488a9700042a5437180020dc22b6c0010ad9150e00085428a8300042a04a8f80022a3a2f5c0010bd52a4e0008a928bcf00042f34a7d800229f2201c001080517a600085e8800700040014a8580022a122a6c0010a992b9e1c887b305022b9c0894c4f83f6182a626c3f50a7d24fe49f84c49187003c4614c4b871a0cf2624c127034204a249fc253025124f649f82e11279175e1c183fe878b13f42ac43a3853a0f141eb85d70745187e0d181868ab700bc0054137826e156c30f4c478202074a350c6a100153116115816a988706a40b54c41809a038261dc32318752cee11381bc954f069c59d40498456012407049cd844e038a4bcc1f112f1260611f80e892ff07b4553497d84d615324bcc389016925de1f383fe92eb25f44bc8977073225d24bec9cd073e0e744e44445888a27dc4bf839f13d91116222839d073225f2222c44513010dbe1c2836e987f06bc09241e5842207942d14c3d84c2037a036c3f300da03c261dc1b1012130e6240833e986f092c0d28264986b0e442704c3388fe12a4251839103f2139a618c45708a608b42924c2f89020d3419e4c2d8706157a615c3fb07fa09f41b64c298706309e1f183fe8fff1ffc2b2843b0fe930961c2833c984709340ea4c218b3e2b2c15f4c1f838a082412380ce983b0b2c44b82be98370fb42884c1984de0b2c19f4bbf820227522ffc0cd07d20352032c0e700c903ee07d85fe975f09a45df40fd84d22eba034c0fd00d1305e133854c909309a4424462984ce18a260ac1011555181e0808606934b2ee44d24aed859609ba2f7c0fd0bdd110e2178442949700d4576460f806a292a21bc60f086d304e0fb81be98230eb415f4c0f81fe181a606c47f085a17ea605c1a7045a05c2604c21f040d301e28e85068c2b0c7c30a4c0588622b1a601c1010ae12e96179827a8aa300cc2a84ab18a3a2ac2063c005018d2bb62188aec949710c45d24a3f947e292c5a08914980310bc5014bff8226045409d801097fb07440bf812897f70fb40b44bf9835e11da5fbc42f0c0d2fd650b842b14152fce2138a1697e30d5c1cc82e115352fbe28e845289ef14b427b4bed804623b2063c5d505a6059c063817297d70fb429c4be9825e28b25f3c1ef03a92f9612a853e979714745e5857897c714742544be185e209ea5efc0ad01552f7621389de9193109c4644bdb884e28aa5ecca19085628aa510c42714412f5e214842714d52f5600281670b86005c02a42eb85d627ce17883fe888b0e6c4f94107888a041a5c0c1f317012f4e1f6853c9137003c44d4b999732130a5e8c4a3045206f25e6c47d17992f3e20d8ab4979b13542534b4389aa130a194c329168604f45aa81270226067c125806780ce099258dcb1b027e1e0e0898783022120be26384c3105e09ea5e5c5071793092429f4bc78952128c5e2c1f917010b3621882cc97872e042534bc1884a2882238c43108e1151607d812f0a892ec610e81c085b30b641ff49a5976226925dfc4290bd52ef601489fc977710a450e4bb9805228725dbc25f016515162a28b4e85df0bdc17783fe976b0da417b827a976709740b64bb1805226225d7c42908052bb61db82bc858b0f3c16242cd95da0eac1664aed857e2bb415e45e386b2178a5ccc4c7105f093c5cc45ff82b217fa2a8c55105e620bc13d4bad815a04c40094bab868e0caa5d4c24701e52cd607d82a186ae099c20185970ba22dbc19682a10a9d268e52f809713452a0e1338a83166929262cb8b348c5b06dc50245a1836e2922085c1590215))) (q (q (ReplayFast.packedGroup 6 0x11e20aec4170a1a136c1e4829309be098c1b584dd03e60a4c04987c30c4e01ac0ae46278f9e118c3bb45c58f9e118c0c187768a1b0f24149850c8b131e1440584611035143608088b489bb0f2408081fd03fe006c45a858909b9137e0e588d489bb0c3c0f98a7b18ce07cc1878a7b079a07fc0fe801b079201bc0fc84dd0eee018445144dd81fe2f5c26e43cd8f8604643c243c986d60c3c03781ff001a0e441ff83c90a1a1a9426f84170d620f342c4c101000e098c12d851b830601da1e6ca7b08c60f32286c36b07220ffc1e4800d061e01bc0f9800f0cce137c20b86770a1a0fb422f86868a1b003c32d80a70cdd137e11a84e0888b0da413d43c984c60dac006809307920b1c187840900120404003840701fe097c12d815d07ea03b41f4806b040e0afc1a08511088a201c231878c888b1114096897482bb0404003826304b605721e4c26306d60034049806f0792098c1b5800d0126040400381fd03e607fc12f825b09be1a7c286815d081200240808007080e0fbc07683e900d6081c15f83410d5a32a4288844489bf098c1b5800d012607cc20b84de8a1b0404003826304b60fd40ae44df8f9e0b1c0538830858f0404003826304b60b1a1e4c39109c22ed414c436b879207fc0fc81fd09b20dac0f987a5061e0404131825b0642060c26ec6570f560404003877300ee0464030889e89b30c8400d43cd8d32003c32943c983fe07f4187826304b604040c181f3079a0f245df43cd8d3e003c190865a879332a408c800f0642194a1b5c06f01fe2f5a187c1fd03fe1a4c0f9830f06260dac18f837b097217121bdc7370e5e117c39f436b83fa0c3c189872f07f60404131825b030614fc38f84650e7d0c3e0fe81ff0d2607cc2e2839103fa07fc0f983ff0d260f24392423590d60da414c406f80de137c0f981ff06260ffc1f983eb046a1a7c11cc68f01521aaa11ac3ff07d60fcc1eb406f89b2137c20481fd03f2096c03783d307fe08d439783dd07b20f5439f87330e6a14ec27d84a9065e09f41b5423589ba329408080ff03310676190866683331624096813313c501be07f81ff04be098c1bd819d0c7a1a9418581990d4601bc5b9869680df07f40ff819d0d2607e434e806f09ba22b4082810101fe16220ccc1ff0c7a07f434981f90d3a07cc34f806f09ba122400381dd04be098c12d82c10332126c354823500aa038c05042358012040400380ff02da113c21a851d0d6208243508235042222b418781330b11066631e819901fe077412f82630d7208541e6837f0d2e05b40b584350072146c315862f0aae16ac041823900b629ec34c437f8582001c20380ff02ae041401f843f00aa116447d419d86f601bc26e84df091203fc0fe81f903ba097c131865d0e461cbc324830b033a05ac38d8213032a0dfc394803f119e126c39e8627087e24421bfc31907fe0a64136827b0e620b2c1f783ed06fe1cd4377873f078621ba0cec1fd0cba1cbc1bd8649061607cc392806f09ba137c0ce872906320ffc14c827b07930fbc05186ee833b00e40fe864903f21c8c0f987250912001c07f81dd04be098c12d82c100aa05b4313849b0a3a113c39882090e6e0dfc1e48727033a1432313c4350c4e1cf232ecca506f601bc26e84df0912001c07f81f903e6077412f826304b6003c32d86570cce32b401c8caf0cc20154183816d086a197424d86810c4f08541e686268cbb195c20484a90cd61474227837f0792082433b865d0336143611a850c995f196c18c83ff053209ec1f780a30c8932b632b810101fe05ac32781050b1132ae14e8664994b01bc45d48cf8e46027c39848ad81fe233c4564ad187da141a467c101116a224609788ce91171c7c082874290d709ec14c45c58e4a029c39943d787ae1f24051870487af029405386f886f701bc26e84df0202001c131825b06420ffc049829904f60b1e1f7815d830601e2037c4d909ba137c24481fd03f207cc0ff825f04c6006c19083ff07a6329424d8cab050609b41a6815d00de0dec1638837014e1ae2163c25f04c6085416380a70d461a941e6830707ae1714313cad10a35171607f8435087210fc55f816d10d50f5e07f803902d6038c34b80410d150b1e07f825f04c620143f883cd060e0f5c28d862b0b8a0b1c01c816b01c61d6c02086dc87af03fc12f8263086a10e421f8abf02da22421bdc0ff0d3e1f043e987c90f860f34183821506f60f5c313851b086a10e421f8abf02da222a037c4090012001c203825f04b60f941f983f10a0e0af410480d701be01bc656869f01361b3a656c009000e035c6568cae80df01bc53d4caf8d32026c3644cad880e10242838cad0e7a1cd4377887f0e4d32b60808119088a1ab4053882a99571a743d28283069a057405387ae994b137c0ff81fd09b207e40f98ca504dd32a634981190d31329e08c8bbe994b006c19083ff1932097c65280e3050605745f3cbe7103e1f1c05386a8994b006c0268ca397ce1eb436dc6a901361b6a5f3cbe701421b325f3c09d01421a721f0c10117cd0f6e1ed83e1107531ee0048007038a091463d42a188520a82650c10100ea01e40d18c9f848a060a314c2e10c51309620480090716309264ec2db04dd326e134854e99331024004833d07c60cfa64bc40900120d8c13d83e5068115be08080ff0832053a28cc30d079a) (ReplayFast.packedGroup 6 0x72c2638a068fcb01bc623879f87ae1cc63c886aa872b2efc0c984fd106e102424487310f920f5c0e586ab140e131c298839516f21e7c14a83fe8e6304040ec86e7097625fc419848d0f5d1c5e3d084ad0f2d140e3f484ad0fc907fe0ff8a0c83271c5c398835b0e621c5c28181930202076440d8bd1142a07fc0724bd1895a12c43ea4a1590ae12cc3e8481b820207643ec80e50faa12b43c887d08fb304040e589e08e631c5c0c9810103b21f240e58bbe8e2f064c50346eb94520d5c50a4631960e2bfa281c7050e2e064c08081d90df212cc50341ff83fe0a245bc4449820207621edc10105da06120c9c1930bca101c20484cb020201bc0e9824317a214420f2c4170891064e2f2806f0812132c203819317c614420c9c5e519aa102426584ab09d6140c66e823304ba092c0c987170dfe1194379419380de040407f81930337106c0a6419387b603fc24e81930fd2206c3dd873f0f42064403181e50b061cc405b80b918321baa0c9ccc50c621f6423287730e3e336c0cd81930f26113c3a147d98fb21eac39787850322079266ec5e500de102462384ca99b71dec0f2871e99ab179403784090996101c2848be38486311a5e4c0c917912f461f2815c938310f421f884a8b4303fc2d089c086ff0dfc3bf4bcb862616262c48b4d969a1194231885086ff1c7c3b987430ca60dfc3cd4ac981fe2b225e4c221040d21865e884a690bf0fa412380cb01e921761f68bc88bb7143c1f3850883f307e45f1822519a90396072835307ae02a434f4579835611e226dc35903961f22239c86110be02a4053885c83f32ac4216851d08aa0c6c23f84a317c607e42ed8c070af2092410e826508e6136c1ff84d71795136e1fc84da8bb711fc216851d09462f8c0fc85db08fe10b4558851d08aa0c6c25183e719b30e441ff4ab787ca2ada66bc35b1419176e284821d0bb5335623f851d094607e42edc5db0379334e65a8cd187520ffa2b4c39b0ad1333e0e881cf04c9333621883b1056d2b061678ac0999712141a04cc983ee2c82638c02918e12f5616d8bd4818f00bc07f80c7001509ce1708272875b0eb42504cc78a3a0b725abc2670a9d23e603a8b5700ed22460028a9e8eab04a40a6468d8406142226dc53109b6139a24ec22909391126224839100de219423a844d04dd138e3468597196d07fe1ca81ff09cd125e09688908893138c3aa848308f2098424b84490a511d562718cc908fa149412f875491e304145eb88f9026223c2224c4490815138e66384e3092f125c664c40b089211d2663c26308f6112420584971869112e2258526893b07e424e81be998b09042974b8586ca0ffa1b6c3fb07fa0db2280c50115b1184618d83fe892706dc249812f170a1842661c0231935330621882b6997f0b241ff4ad788622c0c54b831315ad2f8e23f8be2997b0f941f48078997709ac2f34c0788fe10b46034cb9856e30a413d4c6b84d631aa61cc34d187132de1338402989331cc01985ed05da2cfa033c21d132a31240334cb5868232ce1b183fe901f0bc44074337866e102a658caa500a532be18c82dc995b10142534ca986260c8403a4afb98ca0b9c57d4ca583962a2a64bc2ed05753206133827298cf0ea42e246178856185a62bc1f104fe02d2616cae501260c7422b4afd80562bf25cfc027182d0f2613d827d07912d060cf816d168205aa35cc27b0b621ae25b9c42708050b3601782cc92ff08744bf4b4b84da2bc25a3c27d07fd2d16177827a95af10c42f6826d07560af22e5c25904c2060221bc3470656172c2e88587086d2b565cf81109573035c067822101c5175656b8c97101d0b4e2ea8b4107ca0b4c1898a8d8c1a09ba53dc1a10302096c0a945e9899e2d1c2f441d583da075412c81be8a9310ac1cf8548932f2d1400948ef932e00bc47749e3819e19ac06a497584c2098c0df491185c22d4407e48d5985a0cfa467c27b0b622b2a456c3b1067d197612a865c914705c45a5816a826f103c09b8c80913f0964130818691072b140cf8259030d21f60d180908b53114c2d4845690f700a4010890690df088c132486b87ce0ee21e8c3d115aa1f3220cc1af0831219e20b8ab490cb126c274486387fa02ca403c49b051613a220cc4190ec11e0e13680568e6308dc07446b987ca1832351c44d08ed1a8624d84e48d030e4c00a80b48cd7091c07b465d87ea03ca31ec63d0cba219c05488648cbb028c05288828c7b21f443180a710f512e625c8a8c8c5f26cc5088159120918ae507846f1421189e1888ab88b8b12141b28340820f10a40ac82c308de041a26fc7830249137659f8ac302a10f361a483fe87932a5c61484a086d70b4420a41fd84ce315c58f40ab83960d6c055406f83e607fc03781fd058f0fcc1f58239858e0f5c11c430f89be22d2163c3d70d3d07f6037815d87222202037c30f0792057445684dd02ba0dac187806f03fa07e40f981ff04c6006c1c88c3507fe11e4080825f04c6096c163818301220f34286c7ab0f6a118c3b943cd8202060c1e68ca7080e03fc3c9888b0f0a117c0b6804f0f42114c2988524879b2efc2048009000e101c07f8119079a1e4c22f87a10a620fb41f383f504120afc3c6834101ae25d226ec1f30f8605741b5810104c6096c26d85c4858f098c12d81010306102400382c700f20fd426544db84c6)) (q (ReplayFast.packedGroup 6 0x1c20385090a0e032c42f8b2b00ee09840c1431186320c421f0c0ff04b22eca188c00d04aa067403783fd0812159426584e50c820c4432280ff0b6205bc1e283e10c5e2f2c0808007080e061426c805b0576241c170866710161fb421e857287c31dbc3b183e108be13643ab43c5878a12ac3a846458812101c2c080e10a3e0884284431187f6001c07f805500a608ac2c0816d04ba067c18880f48c83101c5f745818812101c06280c30a2115960ce806f001a093462344d9820213620cec255001a067408083130b1209440c1826310c51366038818487c31dbc3b184610e850a5626c8a1510650676190840904aa130c1fd800d01fe06741f08581052a06442b280f704b609743aa458187f6040407f81910aca03dc12d825d029513665e8883b095e1f221f0c24d07c1064608082510321067612a831306f6095426c83130b02107420484c3020203fc0ce8851106219dc35884ad001e230c458812f1171067612a84d90626160420e840f033a230c35e845f0d490676343845f0339160642b884508be20422b2c007062114ce07c800c87471cec34987290e6a0e041d142738012001c2994255864209cc12a800c8a6713ec27e80d484ab095418983d7188d136e362874701361a5a255c3c50c8a1b12188c31300ed09ce006825507f60024003827309f613f418880d501e50f161e2803b09550f16320803f0da10c4620483c5098e09cc117831101c60b5c137431180de0ff44034273801a095413983950e12136c188808901b90c46003831100aa0372188c101000e0c4403b8c3d0305136e0068b0d072b102420380c5072909ce18f800701fe136c18c827302de0c840294273862609ca255c6450cc10de64e08378892f040407f890111f604b444e427389d6003418f8319000e015c26d85b1080e03fc15d83210aca09cc32086c50dae1ba4317803f0432241c171849684e7101c00382bb0aca015c07f86450a66101c00382bb0aca191402b80ff09d612ac31789070b0210fc1338bb904e512ae20380070576159402b84eb0956193a322cc850082193a26dc4070632114a255c40708a603fc0b784ab0d8a1b5c317803f09b512ae203845301fe05bc64284ab0a671dac29988148957101c22980ff02de0404255805b030a1c2405b85810eae01843a14565880e114c07f800700a605bc33087ed0da2159464285338c5e136e1708906895703fc0b78c850436125c3b184391215125e0ca89c10a310f5e12a8101000e098c0c1807701f10f1600683fb17c90e56061850e86f31d8c21c876a862f002400383c509f603520f5c7b90f521d1c2c086cc832703fc5f489c2815304042988a0701fe136c1ad81cb138a29540978724801b04040f5800d015207643c880e4832306840c14137826e1bcc0308644826f018c02f86528153064c00684bb07ae07ac0728b79072a0064282831f026e02a43bb87cf0626118c3e141378df2329c379400d87ae07ac0c98409001a14cc2638c4703de07c439884d90322029409b86ee832313643988693026f0c7c24b400d862e12ac1eb83fd03d6064c08081d901ca2cdc08081d90a0a1a3c00687d10df21c3c0f183790fb21bcc08c8191026e0c7c38547d9820206123e8c73101521f441fd853f04ba1d843e7840f14591a3e1fe83fb016a096c29f4535935e04cc4fc431787ae0fec18b81928a0b1c9405486ee862f0c5c1298409020214fc0c186e7098d0c5e0038073062e01e2255c4ab07ae16c40f581930812002408081d90a6a2c9c57f833d0a0a03941ad868f0fb2263c37c87bf01721b3a347c0df04be2c8218ac40706220c542294535895604040ec83d70b6207ac29883d70b6207ac26d8cd68a6314c44f5835713e914c61ac835b13cd0f5e34787e903d6064c0808007080e0e4c1eb88cf07fe2b2c29883e70a6a30840d1807911561be43e1877700c624f450384db06b6256a455c0a90e9e1bfa269c48b09a5206e14783fe834704040038183030a068c03a468f83d61fa407243d780122bfc6128b0681cb03941eb868e8fd307ac0c981010fd2098c03781ef03e2076429883ff051e11e440d8291092f22ac24b8bbe915703fc49980a50e1e22ac385493381fe1ad435888ab881e26da40dc6ef014a1a4a3f4c193049e311a3f2c39307fd1e7e24b88ab026226da398c31f083908de08080ff046e04c40998932846f040407f893b025a250a0fbc731177d07ae3828193081207ac0fb8533188e1f2411b84c68e6305e44a343958202001c654818483ef07dc419810103b21e7a11bc0a30e6107de08081d90f9207ac1ca819303ee13ec3f241f7899a04040ec87c9081220dc0fb87e90f5d07de41b8705020207643e480a30d5613343ee84090012001c6648b3b103e128c06686dd091602e44c841eb83ee1aac0f587af03da0f5a0f5c1f70d5601bc419826304b61c141ca87dd046e0404108881b03b207bc255873303061e240c881eb081a103c3b08830903707dc1eb86aa83ef01bc41983950326102408081f103ee1f2426387af0fca13ec41b87e9894a12344f281cb14991f963ee870500120404003882b01ae02fc4c981cb12f50e560c982490a0a20ac27e8837078e102408080ff09d62efc1ca87e510661fa43e486e703a607bc4bf81dd03e21ccc3d784a50d5608544dd838119111fa65df84090392) (q (ReplayFast.packedGroup 6 0x98c05a889707de097407b800700ee06441ff8731063e0c640548055080e115c07980b700da102408080ff09d6032c061806b078a136c0b584c509fa1294478827282d70fbc1c283ff04fa0dca050c00d07de0e141ff88970812001c20380a100ee03c407c866b0a2203ae1da8c2a81430404128818280db00341f78101000e180412686e7112e0e141ff83210a3501ae1d1872e801b00340ce824707fe01ac5d484070812197428480f304b209741268511001202845c7818100da2adc07584cb09b2001c07f805302d607d2075c65d01d5060632e80f304a20974003840705761a8c2c440eb87220a52050c00d00d619742048247080e2ea4288819d07fe00241dd8349157501ae0ce824707fe09fc0d4819d048e0ffc0c0840901fe0e4c1c8838b00d6070c0de851f094501ae0808181001a01ac07581d3164e102425380a080d701ac123819d0012001c17d83b713c506a6035819d048e0ffc0f1827f0351078e0ce824707fe0e4400681eb0b0106a6123819d060101ae0ce824707fe0e4403540a9800e06a40cf807680d70404006830901d606040e9860f016e067412383ff06ee02a40f183950b02085c1328afd10ee331c03586dd107620143ad83070fe1085e20484070a3e1a320f1c4090202003418480eb0302074c26382470a7e003418480eb0302078a054c00d061203ac0c083950152078e0f18c8f0b11078e2048407089e06ac102850881530404006830901d606040e98395052a16040ce824707fe0ddc27580a910661f2436e883b100a1d6c0f1823d07ba085c29786350c7215542d584d1031a065c20683cb08ea20c2054c309001a0e542c0818101d602a41e580ff12ea04040e9819d048e0ffc1c983d187162f9a1e5c409080e081413285210a1102a600683950b021024080830901d606040e984c70c1e09ec59380b7033a091c1ff806b05ba2bf45cd89c7051e02a2035c409098e0a541bb800700ae0f2c48a83c500d6001c02b891507a21d5c3a184650edd0f461e88393014e1a2a1e8c0410fda1dfc232880287971f0c3ea86cf0e921f04183c3dd060e15f20f5c0eb081204040c081ea872b00340c0830901d6091c204810103d7074c1e840a183d60e54050431182f22efa184c533033a091c1ff830907221792184c00d0b02067412383ff03020c2407b825907260c440ce82470c190c4607f81bd17cd0c260808c22848f060400684090012040420380ff07f20fcc1f483f507ae09ec1a08507048e088c10380c303a6132c503829509ca127424d86270f220c22100c1850b1106060ce800d081201bc0c081f1098e0e4c1ff83f50ae507d61e289148303060412f800d04b62cac1eb80f2830306040ce800d03ea14740fc83cb062107d607f81c303ea0604037819d001a080432283ff0716097c13782db01c6328a1e8c4c70a7d07d65938181001a07bc0fa83d10622160428e83d981a62f9a050c81f01421eba1e8c1ef081201bc263825b189a00321cac0a70f4a027c3e341eb8812131c35586b50d3a1aa434f848f0962296c1ab8a768303060412f800d03d614a41ca80de87970fd430641eb8302097c037825b001a10240f581ed098e037c626858083d701bc0c08409094a129c0ce800d07160ffc1fa84d8830307ac0c081ed0aca098c0ce800d09d60f4457b83f307fe0e2c12f852906ee03fc131816d00de077418487470f6e1b3439187b90f5a1ed410b840f07950f460ce800d03d60fcc1ff818103da01bc204864e83d706040f6825f00de0674006840903d62cac1e884a70bda0f5e204840707d20fd428843d1801a097c0f585290cba0c421e5c3cb09a50c2605086da84e7001c02887470d9a1c8c3da87b90cae00ec21d849683d706040f6856501fe097c131816d00de096c0ce800d0812040427580b70c1e19141ff83770cc217941eb80f904e6060c23b84a503d614343d787470f561b343da87b907b20c2421d83d08a1b10742d08b6d12660a4407f80ad17ad07ae20e8409094a03fc0f582dd010a14345238bd70cce04cc38d46678b42041464641eb883a102425281eb0b42291c1bc87f90fea103c3944661801a01bc0c0864504b614fc0ce800d00de060432283ff03da097c20483110a52193e1c584a68c8b102408083f5062f130c0ec418184be098c12d819d001a10240808407062e0fcc1f483f50a22081c076818108ee162218bc56501fe067403782010812070c18b85ed09450c5e037825b001a03cc20484c7062e15ce14a8a068acb03fc12f826302da001c006819d03ea15942b9805700de102432283f5062214a413684a68c8b03fc006819d0aca15cc12d810107fe03dc042828f029d189e08087af0f4a072c298457384c6005c04a456583ea07bc204806f098e03fc12f826302da0674006800700a215cc1f9856500de096c204862705ba14fc23685ed094d15ce00380ff04be098c0b6805104b6067400684070ae60b7415f860f075603ca2b9c00701fe097c131816d00a2102403784c7001a15961e28565052a24322b2c40901fe13ac32e80b7062e07ac25284ab922606dc479419d863e0672188c25f04b6102420385090a0e032c103425581fe304a0cec321001a09540ce806f07fa1024188840d09ce132c1268565062612aa2b2c31907fa06740378311081a219413744d98b023062255c4090202) (ReplayFast.packedGroup 6 0x328404140a9848a068a041c1010401015602a805701c201b41ff80a90632001c6548407000e0aec08081850e861e143bf8793087a09f409b406b82ca015402b806d001a001c20383fb07a60f8c1f681ab02da01ac2af8c07167211dc37980790f0a1e8412e818d036209041038653016e0c2c07485850aae020c01c8cc703050236122881880ab05d40ce800d00aa0ffc1f183ed00d606442c4800d07da015c1f18c0700d6001c23b825d1622038c046419180ae301c0ba840901fe09b42c48af908ea098c20b818f837a129a02ac00700da05d40ce80790622015c07083fb01520c6400384070576060c1908054830703fc49a894b129e324c4744017835a005c04941378cfe0b9c1728a5281230244412848b0f6d028619f836e81231244412408d80da0034004800707c60232035c1ab044605b202bc00d031e015c0d5813680af063c05082630202096c0c1805703e207bc12f800d01c201b400384070a5201ac048845708f2225c03c829318590246080818301c201b40068009000e101c44b8079185a02440f3804d05960236629816c80d7028412f852904c6040412d818300ae0034046806b089a0642035c06d0142098c080825b0306001c039805703de07c400d818f04be003425e84eb112e0e140d483ff07c605b410380b700d6228410b812d177d063e050825f01c2101c0c78529063206520c7c06d0142096c006805703e20ff412f808d031e10240038407042214241038b6906a2328a050c00d00ae023408086e70141065618f845681430654203840900ae09941218511001a0284576419580ae0964623418f801a1024080840701fe25d40f681d512fe06fc26082290a11015e006889700da0034080800700ae06140d18075048a077202bc0e100da015c05b81e9031e08543a186f30f0a1ddc329823b07be0c2c0ca80e90b0a160c2ab808300761b2410c82030ee6084c0ef85a2842b01b4003807903ed080e1138254831f00340c781dd82da05da0c7c00700da01e402b81e9016e080c10a81dd0456063c12a81f700da086637982190eed08ae003806d00f207a407f8935042a001c036807901c207dc3798777111607ec10cc0a30d31063e03680e10ee61eac37b87a50e8e08ec1ef818f1302160c2d182190f7213f423287ba842b07a402b800700da01e40708ac9040a06b410a421781fe24d210ac0ff126e07dc445877283d3015c307800700da01e400681a903d207dc0c0878502ee0fb40d5816d088a088c2948435042a08140d88b4c842b001c036807903ee00340d4817707da1e843c2826300de2b7c3cb803905ca12bc51f405780da003402b816d042a001c0368079128d08560bb81a882db0034204840707c6306a02bc00700da01e4070816d042e1624124820704c2088402b8adf000e015c03c8214842f001c03c8aa300ae30ec10ac1a9078a23a20b6c00d02da0fb40d5858904461134294416d955e0032070c06d001a10240048007080e03840b6804b112e0e1419083ff07c60fb40d58511019e113c116820703eb09142c441e98df21f0c031877683031d3c0fb878482db00341c2816d045a113c070800d112e01b4080800700ea06142c4800d000e0fb40c083ff06322d8a0cec897001905b60d583ff063e067407081ab03ea0f841ff8305007201b4006800701fe13ac029822b02da063413181a7033e08443268b3b03d1084620484070a0e2f2428441e9842e001c039841d046e08f40f482110ff2103c4ac41e98e16211433b87b5109608fc0f48083042a095a108c2110f721edc21c840f12e108464ac840f0cf6084442a423d8ee61e4c3cd865304221dfa11bc8970351085e37786490e3e1cf439487370e460174108c215087214620fac40705b2114a070c0e101fe05bc228819d801a0e140ce41eb86c20ffa0d5c00d0812101c1f18ad0833b0034204840706320b2c56883fe81c303fc0b7800d0812101c070844f0356320c6488c4504b2143c647819d0646078e614826e833b101c20485090a1e176c036800d000e01cc0ce82bb062a0ffc18083610a7d067603680070012033400683bb0a7e0d7c0b2c31f07fd038607f816f00da00342048009000e101c229822d1146097407083e307da14441038613019d038600680e1026f0e141ff40e181fe05bc3208409080e114c11688a312ea069c12e806d0b52001c0b28073001a067460480e1051a078c0f581370622194a09bc06d026e00340fa805d112e1e120fac06d001a225c37f41eb81fe05bc20385a9034e098c45082370e6212e40c841e38dde192438f87290e6e1c8c39386c300ba084405c83cf007a15fa0d4c13706221e120cec0ff02de101c22985a9001a06040c8c8970b1106060368009000e13f427d80d682d70e14006406d801a0e14036416581fe08b4621406d80da00341f7816481d7102407f84a3038502a600684070a3a07e4558845507061842050c32f01a501b607f80a104c2098c0de8007001a0fbc1c283ff0632028444b825d01ee02a418f840708ae01dc0c880f304c6098403680eb016a19342c088770a52126c65140eb81d60032036c007001a0fbc050889704ba03dc03b819104c601b4075c60b03cd01b600683ef070a0ffc00383190142225c12e80f701520154079826100da038c006838507fe001c00480eb01a901b600683850142))))) (q (q (q (ReplayFast.packedGroup 6 0x203441e87f7109a19e435988470dc60f5421f8381058903d61b48879057200cc01a82cd0776069c0b8847b110609645e980f5017e20343ca846510a502fe0f086470cbe198c33486830c8619cc05f81ac83c311c436c81e10fdd11c622f8470891f0eec133816f0c5e05b63ac816d0ec9122e033832f15d90db621c876486bb0d74659406786d2084c128836904d6084c16683bb00ce2894515849101fe122c13e8bf904f2124c511846f107a0db427a84f102ae214c426811507da14e425f8229091e112c20544938502084a248c26b07762894109816f136a0e541358a2508320a045ae8a2286db1d9441e8c0b09e22132033c26b059a28ac109827904d60eec512806702de26d41ca875902da10643b2416d859a117c231877117f61d12033c213059a0eec13e8bf900ce069c0b8847b04b21f8c3ed8bd308be1faa033c21304fa09ac09582cd06a604540f58beb145214b41b687eb13b605b4033448f84d60ae41378033006a02bc4a6898701e20c2a245caed04fa30a223dc1a70be5078e13e81e3057111c623187a286d30e141b442e985d21c0a1b4c36904d2099c2348a3288d7161c1ba446984fa32ca233c26912ce237c492845b00fa18fa22dc0ad11bd107625484a308362f121fbc0e708b50f0e13081a716c10df607f8101029d0da6135826904ce2944140836886df09ac1348a63077629841668a6517d611bc296885286d309a4133826b14a20a0c134826b14be0eec53088db189e2e24056841c86c711ec2338c3e859b09ac134805f059a2862185c0e706dd0ba6388848b0e290b3621a81dd86c60d745a3406181ce1c0432380610de905ee3b28767081e1c7202fc43503ba0eec218805f090e0d8c1b383b108da2174582405f886a10c40ee83bb04fa0a0423a81eb096a05ec1c282cd07fe0f4c1f183eb07de0f74134826b04ce0a0c036826d08d20da44108679107a2034386837d07860c2c02f83f70b920ba2234c26b14da25ac49488e300fa11a21b4c38708de133c539417b83ba10d40bd83bb04fa0a0423a8847070a0ffc1f583ed1026117c42c41eb86d207aa1c3ca7508de29ba0bdc27d070e0ffc1b4828102f511a6336848f091619645878682886b084c243843503ba0eec134826708d211b4505446984260ec41e4445d851a0ffa21ac43507da2c2222dc0d90d81114e0068470889f32fc4408ccc886b003423483c885af2554073898e83bb113c21a826904ce077458082d7070a0ffc1b18a0a889f10d422783bb195e2c02227c435086211364488c1d160110de0068c04886b003460283e0883b11bc359440d801a2b1a1fec00d14610f7e296840d099e138442c43bb87760e1413e8cb307760f7c1f0c26904d6286201ec8f5124623f44938493124900ee1f0803b007a1d4a1f0c6d3007e1b1a1efc42f18ee0b3c13e8c2904f20ada1ddc3bb0427099c10943dd87c60fac15b43d78066325a1ddc3c9059e09bc19788970775027e414809f013a1ef44e686ec879f14b406c86ec87971aec27686be879309a41e2c26714650eee21782cf056d07e61a681f8876b109464d43a3833a0b9c5a8408d81f20232142c5b1050908c60e18230872b05644844377874a0ffa1b7c6f10e2a10fc37e436d839604742c984b686c3280445d8b6513a90a1614283fe86bf04e409d8bff064706ec132431d859e2b041378c4906a10c6e23f851f09490c561fd82dd0a4e0eac218851085c7009c1718c808623233c261430996fa11ac13d430786aa2e5a17dc24510dd0b6638f800a835b10e40d684f10aa61f32161c04f16250ace018807884e70b9c2de42578ab221ac06b41e7915e26b4206814f07f610d4210846f08ea09cc0f38257139d09ce20683f907f60a6212bc13104ad079e0988bb51272079c36a858e84af1ce4652425185a22a5c128887904ab0e2c17542518c6e0acc1e44247952e2c0c1c5824185ea0ffa11fc34b06be0ce211ec27f088a0ffa115c22b0b9908ee093812b0b4d004e62d8012846f08dc11d888d0922224a11dc48f091a223a11bc889110e122c442422d8c7a04cc09788b481e32e1c07883f304f508ae0fd8768843311745d7421782522e844d5825d03ad0856141827f0161084e1358a0c84230b445254207884a0b0c638420384d2153407e41e984d210942f541e782622d3a0f2c38b12ed03ce12680f283bf0c7c0f2418b919e132a0c0c18b0301064e0e5819283bb00bc56b41d584ce2bea0dfc26b086d06f60148548835b0f546554091868602420d5c42709ed06a604b85d4833b099c632419588fa2d0a0c8c4871159060e1c686a082e700cc63a416d84862cb20b5c38b15c1059e133884282cb135423e84a304522f3209bc4c707da1312074c2db02ce170c0b98419155a03a200bc321002d018e3ac86f100be018c328887d0e89011e023812481d3044413780af0832116a070c131132e09d2046c4cb098a0db41f78083870e0ffa036c321011d01ae0028ca91661015e18e8b2e80ab0564579400d82d6015418f805701c200345588055033a01ac02d806d07fe05b404181a9036211da041c1010119003602a819d00d6016c02b806d001a040418d8c2707fe0fb40b68c0708ea0a4c572808d035101560ce806b00b60034080805507fe0fb41004055833a0fec02a406b801a225c036800d000e01ac02a83ed02da) (ReplayFast.packedGroup 6 0x2f4141827d06ba062c580827f024a09a413783ff016202ec1a08229000a03d41f883f500f2026a07ac03b02ea09a407a8197058a116a05dc0a304fe00ec63f897701762074230880c82ef09a44f789cb11ba04b410d40a3817a0a0c05140bd82ea018411281c703620bcc5ad80bd07de05da0d8c061044a06c20e3cba50363016c0ba812504d6073205ec17500b6049413582a30399028e01d805b050209a413580bd14be236c051873882bf2504453813112d502f6134826b14be11bc530405b808216c413f827b13e6010413d808102ea010413d85b104fe016c141803b04d222945658b93015a03d202dc05b0be2005c56580bd08c21a2402e8718817b00ec33c805d0e19026e4a5817913b100ee20c803a807b01cc1f982f880770ab40308269063e09bc1a1838b017a0a041418b890ec215e41dd826104c606c40af82cb07c20d340c581c70bfa0b3458880e3045200f401d86430c7e026c32c42cd87fe0014318852508b2101413d83e519690b2e030826b044a082e0b981cd93b605e44a640bd84d2099c505806104de0c7c1568267039a02f430641cd80660bf44a440bd80c209bc18f82ad04ce110c5c4861508ee0a4c088825d04c22c440e682cb012e0cc415480e30416149c31780bc859709ac13389e714ae245c46b89c502b204b438e42ad82ea106409242a980c210d43f98005171d07ce1bb83ff057a0f74002834083172c0413f8c3509d212140f9818a84531214188422583ba09bc1a4821584fa2f841ff41e180c209ba031c03f12110186154806304520c641408061012e0c64136827f19a20cea031c063079208940f0806304f6085415683e50c350ab6242826d06710856140821504f60b2c156827f15c10ab6134806303c225a44b283f907e60f940f384e112ce133c15642cb850609ec03181e104d209b4561833b01e2079c61a80e708b60aae13482cb05560b1626782c485570aac41a42cb815a2372073c26904d61adc34880e71352268c26789a6858b02b447042b1814e029437d41e183c2020411442ad906a1adc155c0a50e210aa603183e0846f2c1c63641e18452078413d423184d2299c46f8a69082627c2114c26900c60f12112c28104fa018210dc0ad0d290786031826904ce0c640308281146502ee232846310a5027e1a4837680c702ec031827b013d05c65bd8ba30a4d03764b7852d12d9027e05d80630426037404f40bd84ce1d7c363874d0eda02f427889a081bb084c15780dd00120cda06ccb2501b1037615882d1059e073206cc22502e1027e136833b0672001420282be80c70b44156809f05ea0fcc40782a904d6099c0318ab901ba036448b895b07ee266206cc0bb05520ab40f08063901e09ac1338a0d00120b44156809f08860bd41f983f1101e0aac15480bb00c6079c06c83330815036606e826718da0ce4291848501b2258c4758961079e24c206cc26701b224741fb899e81b3099c06c80e71342266c28b899c81b3099c38c86c10a5a03620f3c34d09020ce20f0c87306810736133800b01fe18bc0b7863a81eb1acc35f84610d35027e407826b04ce02ec15482d1059e32fc5068349052205741c9833b18da0ce404b84850902148c04f40d9923e03644d0409f81ba099c29c809f039a297448f80f51341073613381ad0a5a02b446c41ad87961aba04fc09f0d7d03d606c80f4832f21643cc8461108d05b608a81cd176103d636f86ed095a1b9206dc21b078e02f4332857b01b502ee16480610502019e13389fa80c70b4401a809715710186135826700ce283405d82cb112e0e1465f83ef05a2019c1368041059a0eec1338365193203d461a852302da101419a85d90ae211d4030816f0c5e05ec031895c80c3099c2dc8111158a2b7403082d705d10186133899d00c2257a0b6c523067e025c06e81c508ea05b40cb81c3164a31620cbc267022605bc317823702f629620b6c5b902de08c207ac481089a02fe5e3844b04be08a45e140bb8792019e1c28cb303d6019a051c1330262272426f89ec80cf09ac51180bf0776019c1c28cbf07de0fb416580a3059a02ec07a826b145628a41ef8a26817709ac57185270446034405d40f5870a32fc1f783ed04d60b2c13682cd15b2307401a80dd038a02ee5158a290176261a05fc38500ce32fc13580a3050601041dd8bc5167a044c093816f144628940f3839516fe1c72033c0a300820eec134826b14be0dbc1b18b1700cd028e1dd826904d60b4452f847506dd019e134826b1392298452f89ed124204bc0ac816f0e39010644b838500ce0da416683bb00820b441648c27197e0d941f680a3069a120461c844d012e071420e831504be08a45e78cac81470da40208cbf07de0fb405f8c4f01ea207438c86bf08e2171c05187d681eb118422f87870e021a9c2e380a30f8902fe1dd82cd06d201042918067197e0fb41648c2703ba099c5fc883d109a214c2768a1680830da403381dd059a0eec2458b0110f20ae401980350a46005c06e8419172601041ff83ed07de03d423d8883017e20f4426870d10fe1f8a07ac16d007603d433c416d84d2099c48d88eb061623ba07ac66908be1a22020c06716021ecc20c8369057200cc00b887903ba0eec18283fb0516123c08180f502da06b40cb81e10cc61a0c321804102b50786133803b123611bc48c41ad84d2)) (q (ReplayFast.packedGroup 6 0x714080805313f615440f5805880a7101c003803b057e0d4c02082df006e260c0248a9b13fd01261ce89fe808310240048007080e23541a0403b806e00340e284090012010401d805300922d9c4fd840900120cfc1c1800d020219d4177805997d607dc0c287a10f1a13d43bd4049808227f401b8049112e00ec020805313f601645df8039020203fc2d8828507fe2804143812f029e1cd202cc04100a627f401d80370812002408083eb068201244fd82f703ee06143c64053801a2c8a020c9fd00a622ec01b800d00820f040248061051e00dc02480b100b1018608080ff029e066439a405b955e09ba02cc0ad0d5901060298037001a102400480ff04ee0d241a681c300b200e41a0862d00821ec43d584f509e20a743dd87b90f520fb429182d50bad016607f81c3001a0efc1f483e30162016437b87af014a1a7202cc62d0071014e4fe80370856260c5de810113aa0a0c0b389fa80930e641cf8986808300dc00681c50fc21e9c1cf81b7132100ee4fe8037085604044c189d5177a059a01cc0ff136100de0068a08805b003c2a740178b4e003e0078269078a018c00b83670502018413f818b0451005e031827f08d209ec13c806100c62c0413f82ef002e16c41ff83f3005a0494093824b03ae098c0c3402d84fe0a0400b8283016200ec0ec802d022616e459281c104b606243c5869b014a1bd2016c00f04d205dc11689bc802f00b400b804105020a0c0a7827b04fe085c0d0815504b60bbc0c3402d80c20104140806304fe2c044278228802f010413f8b4500c6018413f804105022c044278229002e0a0c5c9803b14f61e2c34d80a703b21de200bc06100c62e4c0208b01050609f413f83ff001e00b4140801704f60204233884f04520fcc1be80370016018c04b800f04d2252c15580e6806f01840318b9300822c04141826f04fa09fc1ff800f005a0a0400b827b0102119c42786b904520fcc46781390ec209a400280370c62334c2028c310a46016c15581ad14d500b6030806304fe01041418281160209f400b884f06fa019c0298005005a18c41e180e90a4601b409d8039021a070411380588073018402082830502018c580827f109e0df4137827d002e019c029802d07860ffc07480050c62148c03683d3172604540b18049007101b658c806c807300e442780410d722ffc53f88cf01e208cc047810f08e6026c057883905621aea057c26904d6036c3f587df0fce12b41d0409b8e0e20b405286ae811f00ec134879d0d961e3c06d877c80db003c01d8a7b04621e643ba848d0f39014e030828305020df4031827f002e255c029859b01bd019e031806100562b34658401780822d1400b4063801e0f8202fc42f08b100fe1a78a96801f019c133826b141a003c179803300c2078c5d2400f813600fc007804104f5003e141800f04d6019c01d8127015e061432a872104a20a04036403f85e2018413e8a8c801f0944141805f04d6019c00788e712de09f401d892d011e01f432a8063024200fa031c28300be09ac033800f11ce25bc496807d04fa023c325828114e204c409989f709be2742007c06300be019c0ad827d04a20c24047800f0242137c0af83bb16720a0405a8b8101b902d613580b50cf21a24296838682bf048426f830904d609ec140827f17162cf406e80b50ce219f433c86890c96103c2568a6e81bb09ac0bd88e30e82214c2078858816b09ac0af807d12d6037405a893882bf09ac495892911ee14b405ac1330e81003e0ad827d04a2023c031805f061209ac033803b1742003c3d1865505021e2c06e817b00fa2ad449584ad0f3101b60af80b500fa23fc0988928801f018c02f826b00ce00ec020825116fa25e439087a30d3605ec007806d0ca905ee29688e480c7018c0adc185013600ec32a803f0e4202bc141826b00ce0a0405a800f18ae1a6a05ac8b711c604bc45740af850609ac033803b00c209bc088827d02260a040c28579093e180c39086550f2a1e6434d840f001e238a01fc05f007601842e381ef05061e0432a830d0502054c0a7818d034e040c13781150e8a02bc01f815b0f39026e128828300d9018e0e88063002e187c092406384fe09440e880670136018c020821480c7018413581250e56192c0c3819f00c61c7204dc27f04a2073c0e880670256137c0928283113e061c05a8c37033e0a040cb817b09d2181c217809a82f7071c095806104d605ec35b87fb036219f20e3c12b00c209ac266840f02f619e43fb86b3036300fc44d419784d6288a02fc05f03c1026e0b7826b144a26d4511839516b9017e030843100be095415d405f80be026c15a827a8137018412a8cc080cf0184112806680b700ec030809b1106016a05dc02f1961028e04b84ff16b1026e03080a3013610ec21f87f681370184400843d1099016e3c0879d08721e5201dc05b04d2099c505806101362c0402d803b055202ec07ac42f186102f617682408177026c0308b0104de016c1548523071600ec1338a131422285c28a884d08c61184315881710b60a2c56540a380c21db41b687528137084c02dc17504d6016c09280a30136082c1f0809b81460eec0ba805b024a0184134827f044a2d1404d40a3817a0a041348a1b014602ec2428061050202f4141827d06ba062c580827f0162233c07a40bb80c2028c02d828102ea) (q (ReplayFast.packedGroup 6 0x27612e825b006e10240048101000e027412180d707c60c5a04ec019006e10240048007026e08e41f180d705f601e4503809b83ee1e843cb84af0eed02561c5800d04b2149412d804b081203fc0c74091801a0964292825b009600dc20480ff01de0ffc1c5818e80e7096c0258b21001a0964292840910c101b6204838f10c1012e1c883ff001a01b42938073093600dc004800700960fa4077820901aa09bc16d80e2809701cc24d806d001a149c04d81df00de006401b8009000e02441048265019a038c0d18161009606ca048c09d07220ffc0478073093632640ef8019020209740488095009a080204ac0a507220ffc0ef800d00da149c00c80370126025402583ae814b01bc04e829315690276039849b00da0034293809b07220ffc0ef806f0032040422284d5053209bc22882db013a005402681850366099429b8588813b006401b800d0012001c00d80e3075e2b7c12e82090bfd026e1c883ff00de00dc00680090202001c07f841b029a097413782db0412038c2ff4091806e003400480070492095a047c019006e001c2038c10809b006401b800701da01d2025c407009a012c22b406d806e0024003806c80e700dc0068009000e1494036c22f0446033406a806387d2336202ecbbf02f2253a01dc09100761eb202cc25d04c20822020c00d043a082201dc091104a12344114019801a10240808897003207640298063007500e607f879f177d006644b84090032132c26383f102b9006644b800d003200e41fc83910a720a5201cc01901360c4c44b8acb07fe0a541f9803906b60d640ff80e48033006404d8897020203fc020805d07f230943758285050e064c29a805880bb0c4c44b83ff07e608e4189806c8083026c189800d000e010404e83ff07ca0fcc01c8063058e1f2c63d86f9009200543bb80730cb6023c02e832712d902766128297050e026c0808531003203fc5f4859c8083026c1898897006e0034020869f058e0ffc1c58c250f8e03942ac87d500e21efc05287cb018a027436740a589ea0c9c53c4071806e003406580c319162f9a020c313072617341ff804900c50066189889700821c9403883ff07e6018c11c804900321732038c89700821c9405980a7052a1f5404d83f90726309405280e501ee01c43bb80b9050e1baa05cc56f08c21f3a053c313001a0fc456580a50a75010604d8313112e003402083f30ab20ffc05c8c250726040407f80a70d261bac1428287029d02d600785468083026c44b8037001a002400380b507ca018c06782210412097402040b9852a12cc059873e808308e40208504816b026c189889707fe0e4c07240a5820203fc12d825d0149026e44b800d0812026c41d83f102ba131c29c40a582960a5c0a6409b912e0034204852b0996026c052829500de057443383f300c620c463d84610f11029644b80a50e66026c204852b09961f24189800d0202001c05a80af07260ffc03183f3009231ec38286810f1219bc039811900ba251205ac82b006e0034004800701fe03546458c1f0f5e087c111875b106e041427689d2814b026c20488970a56132c05280b3052a2e4c05740b380de2f3a057c82b081214ac265800d015e1f7427a8a4e815f00dc0618238814b0c4c01b800d0012040400380ff01aa307c067804904c20fcc0a5814d052e0ffa04dc89706260f941ff839307161aac40f809b013a1b7204dc037018a08e2047cb210f8d02060ec8791098501b61ff8063009202ca033c1f1188d018e01b8009000e0f941f980d680c3101c22b83790ffd0166080830e80a72f8c024c00d04b6097c104404183f6321a01dc15d173100e62048009172100de01b81f700c200e4006803702ea01041de803b00121024024403b80c200242048039001a00dc0ba8041077a0cf401d8407000e05ac15d4041800e32f201bc00d0072016400681c5006e1dec01c803b08120024020805307ca0f6c1de8c4b07fd014e00681c5006e00ec0038407057603fc16882cf02de1d2c4d88a0302b2240a020c00d038a00dc3bd803900820f9c0b44041801a071401b87dd0812130c2818a06806f1024080805300c2018c0338037098607642b94037800e00ec20382bb006e069420b82cf157d00de01c80070076101c15d804107d20e9413d80370812040407f8185034601d412c824b18822d04265806d08aa280c04084ef10a210ec3b74081820220dc3e986e90e2614c40e580b9132501b603780ff093a060c3c88ca280cf018c02980370f0a1e8403384ef0f36077c5a6406380c2018a033c0610f12014c20484c30e2e281a031c00d00720f940048409077a0126024833c80c300e40068059881200241f180590779014e01c800d081200241f383bd00a60166197827680a700e400683e7077a00ec2048009000e101c19e804105760126189860c8083003401c83bd001210240b5833c807300ec01b800d038a04040038407057a0104029805913f601243f0882b007227fc4ea8355140e0184007800d081203fc42084c3099613cc27781c9107e2dec24e875d0f62041454540618076101c00382bf18420fc403040498076010401b804913050186029803b080e001c15f800d081214e41c88b9880b3101c00382bf001a1024080855105e207dc0c2815d0f1a1dec5cc84f50a721e82029c03b000e101c2cf8037001a) (ReplayFast.packedGroup 6 0x464004802f086202dc1688b03062602ec02a8093841a30f4049405588620b4434283ab003100260048902802707e450240098026048402a8021006620242db800913fd0156090801300aa00844be858b064a0c740aaca01025e0dd45014055804210c40198809060e25f42c58325018a0a4c4638055063a28ba0a6c0c5140d00261d884870fe600240ed4121928e004c090814b85ce32020a0c5b7163d02e650180b9117504de243800985920b3c1d88137000a002209bc3b118722e3c2eb812787da11b2027c04f11f1004e4fd825113f612d40908127128e004c45d4127850627ea090c021004a23a208cc2d107ae091a087c48300e1043622681e6820b14fc12c824916ed004e0968013169d03e621482e101f104061ac8b4881ff05f40a0400d804e00345c1406f8856185c04582df0ba201bc13d40fb83d620ba07cca8516162e0a07bcb9f196d03c61708616815f06dc05740ed803a00b2075c46f10d1039e219804a81cb121411f84d70a01038620f802c81bf16b4096855d1729004e0368594801f003c0094007800e2b4a06ec00f0475036e007821881af003c5b940cf801e17a2066c00f0845032e0078c5c8003003c00040c9800e15c2062c0071555030e00785448173003c07d40b3801e2e9a057c00f151102ae0078aa08153003c1b840a7800e2b32052c00f0b7502860038ada813b003c2a1409b801e150204ac00f151d024600785ea811f003c2f3408d801e29f2045c00f0805000e00780028107001c5744081800e2a1a005c00700150136098804c80ef0d541964071800e2aa2037c353169101b6007854c80cf072c026406380862e3408a406185b6188a02ecccf127e099202dca490339016600782ff0a2a0b0454c849480a70d640e58bdf0b6a0472028c00f18c20152026c00f1515012e003840a8093079c580819507ce2b82020c0ad01c100ee05680aa8073001c5fb4037800e156a00dc00f084a2a4a00cc29108b9005658082c10b5d0036304832c8013121c16e834d069210c4610846c800f005414680150516005418f80ff0202053c00d801507f600640068009000e00e416c816906f5006e00a8019000e05d40fb832100ed005600a801b007603e43f283f9176e00da01dc03b0812010400d8791016500de01b800d0012001c05283e7159d010601d801b08120404040801b049e019a01dc01b001200dc1c483ff07de001c1f180d70092182a00ac01b07260ffc02680150161006e07f8101007601bc00d80630336003402c401b80c600ec00c800d02020e441ff801b00b6105c025804109aa06140288221041209242c44051807601bc0318ac900a6328a025c019006e03b405482b2808300ec1c8806300de006c272805b082e012c00684090202001c20380710412010403685cb0442087c254805108aa09b41bf806100b901c60318019049207d202dc39107fe01bc00c823509cd006e01d839107fe023c031806f0096006400d829309ce13a4222805b00da09140c0406d801a1024003820900820984110821f09521e0c56f405b807601bc1c883ff0526139c02d8063003200dc08082b30116327a031c03b003200dc0048007080e018c15f80d707220ffc07683ef04f604040c2818080c700ec031806d007601c40378c47047101b601b803b00e2006403682b3049608e2036c03b00e201b4127823880db04040c2806c80e30f8c041406d84ba006401d8589082e11e202dc06d0032111401b840900b501b601b800918cd016e07780ed188e0232029c06f00120e3402983ff06a217142724053806e0e341ff83a906a100ee02580370202014c02d824d03a6097c0f781ed00da03b41ff8071071600ea038c409094a0e2c01b84090012328c06280e3067e2e741c2801904f628dc52288d306ae02b4355406d82020764204860101f2130a02dc06d00a6016c1f483ff006e03141e88c29194501b6029805b07d2012c07f81c30bda03aa02dc0530096102407f806d0386128c3068037081203bc1fa81370082016a036c0530096102400484a500da0fe41fa83ef026e0d0402d835100e101b6029804b08120064006800907fe02542ac806d012209ec1a08295015d02562048385098d024620484a5001201b41a083d880a700dc00684090012001c02980cf01ae31ec11082090492090c2628a070032001c03c809a80a7014c039cc2915d9014e02580530812040411c81d903ca130a029c4090012128c19e80530122131c03980a7006e03240068009000e2a5c12b40918812002419e800d0202076426183e7152e0ee2029c0370812002408080070472014c0ec80cd0986038c127825f03a501ce07f81c317cd01b620480090706028202dc10103b2002401b800701ae0fbc2b9404b801a01cc025853d07ea0f9c048404b809601b404e83ef00b5012e204804b012a02ce2628572815f1bac057883a813b0254025806d013a0a5420484c5140d02560368073009610240808c47012a0c5c04ec3ef0bad0256006840904be07b4253852480db01cc025809d07fe00340038009006e0254066822f0a4a0e1420484c3089201b411c409d80e60244025840907c6130c2248572812b003464a4091806e00340048007019e035c117820880e7012c0398091012a0ffc052809c814f102408084c303b208e2052c0370012001c1f3824901ad)))) (q (q (ReplayFast.packedGroup 6 0x27f4058894713fe15a44c180a10502240c2148027050622ec4d88a01008e04cc0838a03181a10b40878a05140e04d408282c10b5102be4a380b113fe0944140843712062804502801f015e02cc0af40af92fa1044016408d800a023204ac2eb19710236218880f06890116018804508a6022e48889fc808b0114018808d012e260c02b848518fa107c045404593fa00c4022818912050116018808d012e03044d88057006212140468c7d012e00c44fe8c011306056401080af012a28142b380451601023601880570102030c481802308520232064c03313f9030e06489fc811b0b840a84057806202c44fd80570062023404b80c182de260a045c08b0b7e0a9c504408d82ca015e02b89fd0062114c01880330249015e0188057011a030404b898301fa28ea060c057011a26c4090858d143a042c0b0408d891200c401980c300620c0c0648a0301620234312808b012e28244fd8a07130614542968c170356030427c405780ae2812061c48708620ec415f82f50185015e02b80dd13f903f6210817a81bb114c018405780ae00c405fc48101cd015e018805709020d340258b01055e02fc0f3405780660d341478a97052602f406e82b900ae079c1f78cbe81bb0a2c1bb403193fe00c406e810f01fa00c406e8c0d0852281c50283470bc503f601880fd096a27f206ec0dd13fd021e043882681bb03f413e80dd176a21c206ec0fd05020a0c01884b5177628045038a031176022c06e857703920d645ef40fd93fe03f401889fb032e21d40c08a0702d227f20cbc9fb137e065c15089fc832f10c460a81fd140d0656524808a81fb03f40b2c0810406008c48140fd980627f202fc05f0af231a2035c421118900c64ff8165136200c41408283117628040998b950ac203f2018c9b100620594035817705020a0c4658a3902662e542ae8cba80d709f41798ba500d608f41c28b1c82cb27ec0b2817713622cd44fe4165863a050e4fd805b80b6280a09bc42913f904c62138a0881ff2ff407f814302ca0992018c9ff0062300c4c189fd026e03f203ac4271319015e019807900ea015c15c40538262014a0c9c1cb0a9501ae179828304a201aa023c047035e1d820b1c27f02c50636242809704ee0d240c68ccb07520a2c1ff418d86ca06320c7cb3f0886039418f8300831b0a2c2eb4151890a2e0c3968a8481d70b3c2178487041e03ac1fd80f8824b05f459f815101ca0c7c1bb828f08322e2c092418b96e212820c4c2d118062dac54b84a1071602f20c2c097076630e20c1c2f507590606002831d09b905f61678b0082c72ed45a3400d8732003209bc02912f904161728104816f008c1da40b182c602dc0d480b1026e05f20b1c16300ed02c65938b3304fa02c209bc137083e05dc17985d882fb260c4fe80970142330c481417b977a00b20bbc42914410296052809082d70084016413782c604da036c06d141104de09b89fc82c70774407827a82b701545c740b582f2109c05a4155884e254a026c1cb0099053e0898aa70229003e056800e82970b040de4135824a04ac067411b89be04ac00b4071928e121c038815a81f30d2422740eb869207ca072c2cf01e9037e1a580e481af0b2413740b1869232ca054c02917d9028e1d980a280bf0b3c02f400982060022036c06d01ad01060ab80a8802726c4004c0130012010404b807793062ef4033c20313f9004e033804101f2052c05380131305019e0b1814a802704bc03b80cb0b1605545a98012808327fc03b80df026a019c0048a0106ae01040978271000a052c1708c63023622ec011817512062a44042803d862600f2033c13501f204bc03b81170852019c4fd8a0702d60a0c087827f015a053c0588b8901d6280a0b5c283117503e603b8a0081bf052c00489fd0102240c01184290bde024203bc0df026a01dc07c816b02df10a40148b5682d716644c140df81f20d5c09a82931176037c5754169885207f207cc28113f501de03b814b006300c40054077930601dc0b4800901f227f20b4c0090502260c08fc11f141501de03b80091306047c50c41638102240a0b0c081120d01de0a58983026a0e6c014808112060a044fd8077040e057e0a6842d140505761a68b3282b7009c1da8a02829704d409bc0db128d04d600489fc82432eec04840f9805203e208fc029040504762c8811c823313540ca811f09890416214856c817300940a5400988a6002202ac487076210c400287f3057e04dc44b83388013002402a89b4813704d404d400980aa00241db860f149627fc04b84468013002402a8453130d015605c821100a90316098801680ab01544b98055017210c4168868505a610341cb8989037e262a05cc119017204143078a4b05be0b3c06289b8823302e4082860f101e26ca082c05512e602e605c812114960b3c30782df140603162108c6a817302e425a812114960b3c31782c1120a28442108051015222f41498a0e817302e4082811914960b3c474890b08620314486835503a9046602a88ed020b02e40828a4b006a0b3c0ad801f129e10c40628951023206720adc60f05be318a082c0b900aa24bc00f814a8173048452582c1059e27ec05c89028187041423640b9928e02e400f828901862802090c0551305034e069826e823317442cb83550c650116160804480ab26c4004c0090862) (ReplayFast.packedGroup 6 0x254560829906260adc1cb88c71142230454e88bc808700f4019810c8083137c01b403d885200f401b403f8652011201ec03b065222fa01dc03101620114505403791662f74214842113b22774075808c805f18640218111022a06ec2d2401f8002004a00dc01f014100663028b0f022900564d88001802a0004128803b006e27ec4ff801b002a00044a38019005e0b4454b828b068605e42f680410c420b9c1d683f101b6281a01bc01b002a000401d8019152e0a2c2f68183013200da00cc0150002031c501801904a2251c1d189fa8033000400a801b152e00fc05e84a1072e011c00c8343018e26fc200803c80332a5c00c8183169500f600a8001018e0134521403b8036000402380148003016400a8001007627ec481808913fd00ee000801502fa006a000c059000100ae23e84d70696128a000c9fb00b600ac14980008057006c00a800101021204580834d00aa01b40b883a50946079c1b28ab4802b27f400a8281002a02c4141802b117627fc5008053140d00ae01d8027005500ee00d80e1181d00ae0b189468047008c0244015802a27f2011c365103500460a48011021604540a28322802b27ec0658091002a006c23f8293029222ec1708629177a260c0ae89ff06ae2dbc2d685b30aba15d456a803b17be004450381c9021d00564fd80cb01d226fc06080cb003603a44df809314062804170846f002a27fc011817506ae2a52011c085005600f45484015814e008c00a4093819603a45018a01018a22ea048c9fb019602445048bf113fd024607480bf003502060a38b1480db0b241e680b4809b23340628a408037013400d8251009a01661418000809b006c4fd806d020a006c0638a03033a165c0268a090036031c5018a05001e01644a3406d80360004036805513fe02340a1406d8036020403680008103240c4ff89fb0102022608980a081030c0c07b406d920601b40338983060605aa033c2930145013601782d1082a02e40c5400f801e2a5a020c28b0526024a007c349001e0b4405e84a1013e022405d4023977a260a00dc9fd0046006c14180e9016228144df89ff1176280c3708091005a158c14f828115aa0104500401b8036008c0748911020e252401380a4803701344fd801b13fe04dc07b401b940a008c01581170036002c149806717aa28045c48a07186a0764501846f0396225200dc02301d222ec09b8a03003602442ba8563016d013601180e90bf2281450189fb1412006c04885750b9e158c02689ff010222ec05bcbad007621245008a07031a260a040c0a71306052c57840678102025c2438af1016e09b400c83650671008e4fe89030046019a05cc2af01a5021e0158011010e099205bc3a7003102d61378291197d008603a8021015d02ae2148a1e806b00d4086408d85260232036c03500d9000600088ba80db04340c280970171015602a8a9f018500e60fc8118800302d403680391206281405b89470002165414080aa816f02c44ff8347096a05cc05b83030bc6281a036c0b513fa240c01180fd00d902d601c80b50196030c06480c3028627fa065c9fd120627ec01186288187121c075805501860642064c2cf1582314205cc035076603d406c89cd02da035205ac0391412240c08e80b90606280c066802d0ac2032c00e898301ee2b544ff80d90766025c05a40b9853627ec08680c9006a251c05c8982823b04dc090404d87322eaa01cc039009a240c08e8023003e27f425a8946823b013421b8039009a27f407ec0b113fe0ed40c98a0318aa281a026c039120601b40898023003e26fc4fe8947050202dc500804d140d02de17980dc807300e407e84371206280c05b89fc81fb00e41818903024a04740108983030a03f2092c9030606048666189fc823b0c0c0164119953e2c0402a8cae807300e421681f9120627ec4ff81130006053201cc903007205f404589fa81e30fe41c283bf03cd00e650489fb13fe044c0018a0701e200e2089c01d004604344fe410f89aa2aca086c42f059e1052080c11d0201042e0088110820b00bc082410794221094505410588620daa07ec0f713fd03e60108166818303044a340a990f602a44c240f7832a27ea07ac115016b044c0a7847b01a902ae08b817906c1016605580b50bbe04ac0898111036a055c02c40dd84fa08f2022c0450019015e02b800c806300c400640db88fa046202fc76100be098429240d78162252202fcc69063e017a061c3b102b6049c07c400380060502060c0f713f9016e02d89fe81470a34075817d00be14943fe80e48143000c2e985b7085e0b3c137834306560e5c5b882b6811b0b3c05080d2801b251c00682e3011900e601c89fc811b0034051808d018227f41388035085e110c59f830101ae0c7c63484990bf5023606d80a3001a09c4060808d13fa00d40c7408d811a27f2060ca0307460032059c097153d02be213890e8147260c4a380b90019024e0498aa50419020e21883b10219003600689fa808f0d3454b400f85a20ecc0518897094100364a38281016227fc00780af008e04dc00689fc808f094402380831206007c0598a02815f003c5044083885e0b3c63b8c69010603d204ac42d04fa0b3c63b838b01290286146851d00bd02361678a4a801f27ec0508281011a0a0c4d88947140227f445d8133004e003a050c9fb015e)) (q (ReplayFast.packedGroup 5 0x3400480b11602001c0088045142d004618c8b1b06520a62003c097000e00240784007801a0024240834d02fa001c5808319055e0ce41c283ff06ca015c0b88b1b178d003602c89df00130164041800916020044006801b13b100360068b55027a186401f401b80b20024008801b01620b8c4eb4011869a0a341488237112202c4028837300720fbc1f58aee8013002400880708013004400d8083069a2ccc4c28025001100460fc834d1666224424080b108a600e458082c106320134011801100522c6c0bf829918660fe428982f900f223e4079807b024604ac500802b11a2269404d402b95ea11bc2fb85dd009100a61a68b010632114c59980b113b200ac147823706a6275c4bd80290bc100ae229834d00722c0418c80b109022ccc026802300222244027401180220a6402d8c3280470d34580831908a62ccc4488481016200dc0118299009e00ac02dc3910a3e129c0dc808680472c0418c828f0045013e12e825b06320a640a983f902220be4027403797fa00da026c34d16020c64160845303f202c4026805b182a03fc06f829880b702c44ec891113c101365998983090202c402b89d9005221242db85c1009a0e5c19c835304ea07a44f440598002004c5044055855e001a028c291051a2e1411b400380060142029c003019d013600182a48093000c220404182fa10bc16783d718e6039402483fe807b000c0ca403b8006138a01ac07318f100ce07780d0805b003426f813902761064573827d00c610140c380fb0c390086001808e803f000c076401d800603e200dc0d71222114c4a54009805a000e21489fd137e000c04a8009000602c401889bf02ee137c20c807e8007006c0bb89bf07fa007400d8035137e282c50c835700060184054401d8036010401d401b8012006c00e8453006100764df810d13f600744df8c55150600cc00e809d19022af454082df06a631bc4a682731451006e0048035137e01340638021003601d4057809d0ad600f4019815500fa007c2fa809a809b01145f94035806a27f400e803c807700ec0044035806a26fc02683fd02ed013601a804d17ea2a0c5ec404d806a286400489bf10ea000c01ac035137d00264ea80011362002409840038156000c5054049851e017a021c03113a9010662a89be807b04344df40378c320d7c085401f804a019200dc037003e05dc01e88c906062f6c18e82d305060554057801b17e500f60bb830300ce232201bc037007a0034020832900d500fe1618b28807b010401e803700d6107c2a8803f16e9010601e8037008200c403384531191010601b803d0652232462a841f008204fc02182cf01d6) (q (ReplayFast.packedGroup 4 0x27f4097806f004e04044a38163140d00160018325000226c44fd812f030209440108a0308d6240a001c00313fe003c4ea8045065227fc0228097002a22ec056803b140e1214115804b00ee001c5028b1b000a114c0868c01141200642378515162e21b200ac04516362802007c0b113f500360188c0f01320024011800d0865002613e827f003600bc1ff80e904b226540718032800700544ff8003001e280c004808a801f02c451a80b1012e263c004811e800702c44fd8003004a04bc00b40038006280404b8025025a00a40348911003a251c1498899001e232a014c2931151000e00380030052001c010858702120a4c5e04029948e2d7c010400380060096081804513a9000e04b8983000e040c034894712220084001858702122d4c255800f1479008e26f8139027609f400d8163004602641028025199e12ec28f850a804b120c094818704a607ac2654023890601740dd831a803709f413f8034802309fc62a8ae702c60ffc0088537005900460b181eb005a0744264400d901e0372004c18108a600140c0804109b9001e00489fd16020b0400480070166260c5de854880130614023800906a602c448189fb18be260a004c34d03ce09bc02a8c2f012e001c1a6848104de0b044c18009193a02a42a489fc801313ac0734007953e) (ReplayFast.packedGroup 2 0x1f0016000c0008a01050200f44fd4001800600f4002800100060c944ea89b113f6137c0958009140600345038053000e2812006c27d00060c940068010801300144d8800102362752003c009013100160008003064a040c0214001800600f400280030002004c4d889fb1412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19705 : (runProg 6 (evenMask 217) (s19705,get4 s19705 0) p19705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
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
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h110 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6449 u21 21) u25 25) u85 85) u89 89)
  have u80 := (R (R (R (R Z6450 u21 21) u25 25) u85 85) u89 89)
  have u64 := (R (R (R (R Z6451 u21 21) u25 25) u85 85) u89 89)
  have u128 := (R (R (R (R Z6452 u21 21) u25 25) u85 85) u89 89)
  have u10 := (R (R (R (R (R Z7227 u21 21) u25 25) u74 74) u85 85) u89 89)
  have u11 := (R (R (R (R (R Z7332 u21 21) u25 25) u75 75) u85 85) u89 89)
  have u55 := (R (R (R (R (R Z7639 u21 21) u25 25) u85 85) u89 89) u119 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19705 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4615,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1463,(R (R (R (R Z7637 u21 21) u25 25) u85 85) u89 89),Z1463,Z1463⟩,(R u49 Z2501 49),Z3820⟩,⟨⟨Z360,Z5306,Z360,Z360⟩,(R u100 (R u98 Z1847 98) 100),(R u113 Z2927 113),Z4042⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6966,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2028 u119 119),Z3139,Z4223⟩,⟨⟨(R Z1195 u85 85),Z7422,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2261 48),Z3456,Z4387⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4659,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1548 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u55 (R u49 Z2682 49) 55),Z3866⟩,⟨⟨(R u10 Z478 10),(R (R Z6736 u21 21) u85 85),(R u10 Z478 10),(R u10 Z478 10)⟩,Z1886,Z2991,Z4078⟩,⟨⟨Z967,Z7009,Z967,Z967⟩,(R u112 (R u100 Z2074 100) 112),Z3193,Z4259⟩,⟨⟨(R u96 Z1232 96),Z7460,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2316,Z3613,Z4418⟩⟩,⟨⟨⟨Z267,Z4706,Z267,Z267⟩,⟨(R u32 Z1582 32),(R (R Z7712 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2755 u50 50),Z3978⟩,⟨⟨Z638,(R (R Z6822 u21 21) u85 85),Z638,Z638⟩,Z1924,Z3044,Z4123⟩,⟨⟨Z1022,Z7100,Z1022,Z1022⟩,(R Z2135 u97 97),Z3317,Z4311⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7517 u25 25) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2346 u110 110),Z3670,Z4478⟩⟩,⟨⟨⟨Z310,Z4915,Z310,Z310⟩,⟨(R u96 Z1649 96),Z7798,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u55 Z2796 55),Z4014⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6861,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u55 Z1989 55),(R Z3099 u128 128),Z4173⟩,⟨⟨Z1137,Z7143,Z1137,Z1137⟩,Z2223,Z3357,Z4353⟩,⟨⟨(R u32 Z1419 32),(R (R Z7579 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2411 48),Z3762,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R (R Z7642 u21 21) u25 25) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2519 113),Z3830⟩,⟨⟨Z383,Z5441,Z383,Z383⟩,(R u100 Z1854 100),Z2946,Z4047⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z6975 u21 21) u85 85),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u48 Z2038 48),Z3153,Z4237⟩,⟨⟨(R Z1199 u119 119),(R (R Z7429 u21 21) u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2275 112),Z3491,Z4398⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4671,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1558 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u55 (R u49 Z2693 49) 55),Z3875⟩,⟨⟨(R u11 Z531 11),(R (R Z6782 u25 25) u89 89),(R u11 Z531 11),(R u11 Z531 11)⟩,Z1899,(R Z2997 u114 114),Z4094⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7016,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R Z2107 u9 9) u57 57),(R (R Z3210 u110 110) u128 128),Z4278⟩,⟨⟨(R u96 Z1241 96),Z7466,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2334,Z3619,Z4434⟩⟩,⟨⟨⟨Z281,Z4713,Z281,Z281⟩,⟨(R u96 Z1602 96),(R (R Z7724 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2762,Z3986⟩,⟨⟨Z654,(R (R Z6828 u21 21) u85 85),Z654,Z654⟩,(R u98 Z1951 98),(R Z3050 u115 115),Z4134⟩,⟨⟨Z1030,(R (R Z7109 u21 21) u85 85),Z1030,Z1030⟩,(R u98 Z2164 98),Z3322,Z4322⟩,⟨⟨Z1360,Z7539,Z1360,Z1360⟩,(R u48 Z2359 48),Z3684,Z4490⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4948,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7809,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u55 (R Z2810 u51 51) 55),Z4019⟩,⟨⟨(R Z748 u16 16),(R (R Z6889 u21 21) u85 85),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1999,(R Z3104 u128 128),Z4182⟩,⟨⟨Z1141,Z7150,Z1141,Z1141⟩,Z2232,Z3382,Z4361⟩,⟨⟨(R u32 Z1431 32),Z7600,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2431 112),Z3767,Z4550⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4638,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1520 32),(R (R Z7655 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R (R Z2649 u36 36) u50 50) u51 51),Z3849⟩,⟨⟨(R Z403 u80 80),Z5495,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u100 (R u98 Z1859 98) 100),Z2965,Z4055⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R (R Z6987 u25 25) u89 89),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,(R u112 Z2058 112),Z3157,Z4243⟩,⟨⟨(R u32 Z1206 32),(R (R Z7441 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u100 Z2285 100) 112),Z3500,Z4405⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4678,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1570,(R (R Z7681 u21 21) u85 85),Z1570,Z1570⟩,(R u113 Z2724 113),Z3880⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u80 80),Z6804,(R (R (R Z613 u74 74) u75 75) u80 80),(R (R (R Z613 u74 74) u75 75) u80 80)⟩,Z1906,Z3009,Z4106⟩,⟨⟨Z999,Z7073,Z999,Z999⟩,Z2116,Z3249,Z4286⟩,⟨⟨(R u96 Z1247 96),(R (R (R (R Z7501 u21 21) u25 25) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2338,Z3645,Z4450⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4718,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1606 96),Z7769,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2780,Z3991⟩,⟨⟨Z667,(R (R Z6834 u25 25) u89 89),Z667,Z667⟩,(R u98 Z1957 98),(R Z3077 u64 64),Z4154⟩,⟨⟨Z1039,(R (R Z7116 u21 21) u85 85),Z1039,Z1039⟩,(R (R Z2185 u74 74) u110 110),Z3327,Z4334⟩,⟨⟨Z1404,Z7551,Z1404,Z1404⟩,(R u48 Z2364 48),Z3704,Z4502⟩⟩,⟨⟨⟨Z346,Z5067,Z346,Z346⟩,⟨Z1765,Z7822,Z1765,Z1765⟩,(R Z2866 u64 64),Z4027⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z6946,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z2014,Z3115,Z4195⟩,⟨⟨(R Z1145 u85 85),Z7158,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2239 u75 75),Z3395,Z4367⟩,⟨⟨(R u96 Z1445 96),Z7609,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2435 112),Z3774,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4645,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u32 Z1534 32),(R (R Z7660 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u100 Z2673 100),Z3859⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R Z6720 u25 25) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,(R u100 Z1869 100),Z2978,Z4066⟩,⟨⟨Z941,Z7003,Z941,Z941⟩,(R u112 (R u100 Z2067 100) 112),(R Z3182 u64 64),Z4251⟩,⟨⟨(R u32 Z1218 32),Z7454,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2312,Z3510,Z4411⟩⟩,⟨⟨⟨Z247,Z4687,Z247,Z247⟩,⟨(R u32 Z1577 32),(R (R Z7706 u25 25) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2748,Z3886⟩,⟨⟨Z621,Z6816,Z621,Z621⟩,(R Z1919 u97 97),Z3031,Z4114⟩,⟨⟨Z1016,Z7088,Z1016,Z1016⟩,(R Z2130 u97 97),(R (R Z3258 u119 119) u128 128),Z4299⟩,⟨⟨Z1348,(R (R Z7507 u21 21) u85 85),Z1348,Z1348⟩,(R Z2342 u110 110),Z3661,Z4462⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4727,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1643 96),Z7784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2785 u114 114),Z3999⟩,⟨⟨(R u10 Z676 10),Z6854,(R u10 Z676 10),(R u10 Z676 10)⟩,Z1966,Z3082,Z4159⟩,⟨⟨Z1114,(R (R Z7122 u25 25) u89 89),Z1114,Z1114⟩,(R u11 Z2205 11),Z3337,Z4339⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R Z7570 u21 21) u85 85),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2406 48),Z3739,Z4522⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5186,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u100 Z1796 100),Z7832,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2891 u119 119) u128 128),Z4035⟩,⟨⟨Z830,Z6953,Z830,Z830⟩,(R Z2024 u119 119),(R Z3127 u57 57),Z4206⟩,⟨⟨(R u55 Z1167 55),Z7410,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u48 Z2248 48),Z3430,Z4375⟩,⟨⟨(R u96 Z1452 96),Z7621,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2473 112),Z3799,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4618,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1502,(R (R (R (R Z7638 u21 21) u25 25) u85 85) u89 89),Z1502,Z1502⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3821⟩,⟨⟨(R Z377 u16 16),Z5357,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u100 (R u98 Z1848 98) 100),(R u113 Z2930 113),Z4043⟩,⟨⟨Z883,(R (R (R (R Z6971 u21 21) u25 25) u85 85) u89 89),Z883,Z883⟩,(R Z2029 u119 119),Z3141,Z4227⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R (R (R Z7423 u21 21) u25 25) u85 85) u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 Z2269 112),Z3460,Z4389⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4662,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1549 96),(R (R Z7667 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2686 49),Z3868⟩,⟨⟨(R u11 Z518 11),(R (R Z6737 u25 25) u89 89),(R u11 Z518 11),(R u11 Z518 11)⟩,Z1894,(R Z2993 u114 114),Z4086⟩,⟨⟨(R Z984 u115 115),Z7010,(R Z984 u115 115),(R Z984 u115 115)⟩,(R u112 Z2076 112),(R (R Z3205 u110 110) u128 128),Z4262⟩,⟨⟨(R u96 Z1235 96),Z7462,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2319,Z3614,Z4419⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4709,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1599 96),(R (R Z7713 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2756 u50 50),Z3979⟩,⟨⟨Z647,(R (R Z6823 u21 21) u85 85),Z647,Z647⟩,Z1934,(R Z3046 u115 115),Z4126⟩,⟨⟨Z1024,Z7101,Z1024,Z1024⟩,Z2136,Z3319,Z4314⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7520 u25 25) u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u48 Z2349 48),Z3672,Z4482⟩⟩,⟨⟨⟨Z320,Z4921,Z320,Z320⟩,⟨(R u96 Z1652 96),Z7801,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u55 Z2797 55),Z4015⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z6863,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,Z1990,(R Z3100 u128 128),Z4175⟩,⟨⟨Z1138,Z7144,Z1138,Z1138⟩,Z2226,Z3359,Z4354⟩,⟨⟨(R u32 Z1420 32),(R (R Z7582 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z3763,Z4539⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4634,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R Z1515 u89 89),(R (R Z7652 u21 21) u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z3831⟩,⟨⟨Z385,Z5450,Z385,Z385⟩,(R u100 (R u98 Z1856 98) 100),Z2958,Z4050⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z6977 u21 21) u85 85),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u48 Z2039 48),Z3154,Z4238⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z7431 u21 21) u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u112 (R u100 Z2279 100) 112),Z3495,Z4399⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4674,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1559 96),(R (R Z7672 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2698 49),Z3877⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R (R Z6794 u21 21) u85 85),(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,Z1900,Z2999,Z4098⟩,⟨⟨Z989,Z7020,Z989,Z989⟩,(R (R Z2108 u9 9) u57 57),Z3211,Z4279⟩,⟨⟨(R u96 Z1242 96),(R (R Z7490 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2335,Z3620,Z4438⟩⟩,⟨⟨⟨Z287,Z4714,Z287,Z287⟩,⟨(R u96 Z1603 96),(R (R Z7725 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2768,Z3987⟩,⟨⟨Z660,(R (R Z6831 u25 25) u89 89),Z660,Z660⟩,Z1953,(R Z3051 u115 115),Z4135⟩,⟨⟨Z1036,(R (R Z7110 u21 21) u85 85),Z1036,Z1036⟩,Z2165,Z3323,Z4326⟩,⟨⟨(R u11 Z1380 11),Z7540,(R u11 Z1380 11),(R u11 Z1380 11)⟩,(R u48 Z2361 48),Z3697,Z4494⟩⟩,⟨⟨⟨Z334,Z4962,Z334,Z334⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7811,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u55 (R Z2813 u51 51) 55),Z4022⟩,⟨⟨Z764,Z6892,Z764,Z764⟩,Z2004,Z3105,Z4186⟩,⟨⟨(R Z1142 u85 85),Z7152,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2236,Z3384,Z4362⟩,⟨⟨(R u32 Z1432 32),Z7603,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2432 112),Z3769,Z4551⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4639,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1530 32),(R (R Z7657 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R (R Z2651 u36 36) u50 50) u51 51),Z3854⟩,⟨⟨(R Z404 u80 80),Z5506,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u100 (R u98 Z1860 98) 100),(R (R Z2970 u50 50) u57 57),Z4058⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z6989 u25 25) u89 89),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,(R u112 (R u100 Z2061 100) 112),Z3158,Z4246⟩,⟨⟨(R u32 Z1212 32),(R (R Z7442 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u100 Z2286 100) 112),Z3503,Z4406⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1572,(R (R Z7697 u25 25) u89 89),Z1572,Z1572⟩,(R (R Z2731 u85 85) u119 119),Z3881⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),(R (R Z6806 u21 21) u85 85),(R (R (R Z614 u74 74) u75 75) u80 80),(R (R (R Z614 u74 74) u75 75) u80 80)⟩,Z1911,Z3018,Z4107⟩,⟨⟨Z1005,Z7082,Z1005,Z1005⟩,Z2119,Z3250,Z4290⟩,⟨⟨Z1250,(R (R Z7503 u21 21) u85 85),Z1250,Z1250⟩,Z2339,Z3647,Z4453⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4719,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1607 96),Z7771,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2781 u114 114),Z3994⟩,⟨⟨Z668,(R (R Z6836 u25 25) u89 89),Z668,Z668⟩,Z1960,(R Z3078 u64 64),Z4155⟩,⟨⟨Z1040,(R (R Z7117 u21 21) u85 85),Z1040,Z1040⟩,Z2189,Z3328,Z4335⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z7566,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2401,Z3706,Z4506⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5072,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z7824,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,Z2879,Z4031⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R (R Z6948 u25 25) u89 89),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z2016,Z3120,Z4198⟩,⟨⟨(R Z1146 u85 85),(R (R Z7399 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2240 u75 75),Z3397,Z4370⟩,⟨⟨(R u96 Z1446 96),Z7611,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2436 112),Z3793,Z4605⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4646,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7661 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u100 Z2674 100),Z3860⟩,⟨⟨(R u10 Z471 10),Z6724,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1871,Z2984,Z4067⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7004,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 Z2070 112),(R Z3184 u64 64),Z4254⟩,⟨⟨(R u32 Z1219 32),Z7456,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2313,Z3515,Z4414⟩⟩,⟨⟨⟨Z261,Z4690,Z261,Z261⟩,⟨(R u32 Z1578 32),(R (R Z7707 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2749,Z3915⟩,⟨⟨Z622,(R (R (R (R Z6818 u21 21) u25 25) u85 85) u89 89),Z622,Z622⟩,(R Z1920 u97 97),Z3032,Z4115⟩,⟨⟨Z1017,Z7089,Z1017,Z1017⟩,(R Z2131 u97 97),(R Z3260 u128 128),Z4302⟩,⟨⟨Z1351,(R (R Z7509 u21 21) u85 85),Z1351,Z1351⟩,(R Z2343 u110 110),Z3663,Z4466⟩⟩,⟨⟨⟨Z300,Z4731,Z300,Z300⟩,⟨(R u96 Z1644 96),Z7794,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2786 u114 114),Z4002⟩,⟨⟨(R Z695 u16 16),Z6856,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 Z1969 98),Z3087,Z4162⟩,⟨⟨Z1121,Z7138,Z1121,Z1121⟩,(R u11 Z2209 11),Z3339,Z4346⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R Z7571 u21 21) u85 85),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u48 Z2408 48),Z3756,Z4523⟩⟩,⟨⟨⟨Z353,Z5196,Z353,Z353⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z2892 u128 128),Z4038⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2025,Z3134,Z4207⟩,⟨⟨(R u55 Z1168 55),(R (R Z7412 u25 25) u89 89),(R u55 Z1168 55),(R u55 Z1168 55)⟩,(R u48 Z2249 48),Z3451,Z4378⟩,⟨⟨(R u96 Z1456 96),(R (R (R (R Z7634 u21 21) u25 25) u85 85) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2474 112),Z3800,Z4611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4626,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1508,(R (R (R (R Z7640 u21 21) u25 25) u85 85) u89 89),Z1508,Z1508⟩,(R u113 Z2515 113),Z3823⟩,⟨⟨Z380,Z5436,Z380,Z380⟩,(R u100 Z1852 100),(R u113 Z2933 113),Z4045⟩,⟨⟨Z894,(R (R Z6973 u21 21) u85 85),Z894,Z894⟩,Z2030,Z3147,Z4230⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z7426 u21 21) u85 85),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 (R u100 Z2273 100) 112),Z3464,Z4390⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4666,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1556 96),(R (R Z7668 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2687 49),Z3869⟩,⟨⟨(R u11 Z519 11),Z6740,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1896,(R Z2994 u114 114),Z4090⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7013,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z2083,(R (R Z3207 u110 110) u128 128),Z4266⟩,⟨⟨(R u96 Z1236 96),Z7463,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2332,Z3616,Z4422⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4710,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1600 96),(R (R Z7715 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2757 u50 50),Z3982⟩,⟨⟨Z648,(R (R Z6824 u21 21) u85 85),Z648,Z648⟩,Z1948,(R Z3047 u115 115),Z4130⟩,⟨⟨Z1028,Z7105,Z1028,Z1028⟩,Z2142,Z3320,Z4315⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7532,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u48 Z2350 48),Z3675,Z4483⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4940,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7802,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u55 Z2807 55),Z4017⟩,⟨⟨Z724,Z6867,Z724,Z724⟩,(R u55 Z1993 55),(R Z3101 u128 128),Z4179⟩,⟨⟨Z1139,Z7146,Z1139,Z1139⟩,Z2227,Z3373,Z4355⟩,⟨⟨(R u32 Z1424 32),(R (R Z7585 u25 25) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z3764,Z4542⟩⟩⟩,⟨⟨⟨⟨Z141,Z4635,Z141,Z141⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7653 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2628,Z3847⟩,⟨⟨(R Z400 u80 80),Z5491,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u100 (R u98 Z1857 98) 100),Z2959,Z4053⟩,⟨⟨Z920,(R (R Z6980 u21 21) u85 85),Z920,Z920⟩,(R u48 Z2045 48),Z3155,Z4239⟩,⟨⟨Z1201,(R (R Z7433 u21 21) u85 85),Z1201,Z1201⟩,(R u112 Z2280 112),Z3496,Z4402⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4675,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1560 96),(R (R Z7676 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2712 113),Z3878⟩,⟨⟨(R u11 (R u10 Z567 10) 11),(R (R Z6795 u25 25) u89 89),(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,Z1901,Z3005,Z4102⟩,⟨⟨Z992,Z7021,Z992,Z992⟩,(R (R Z2109 u9 9) u57 57),(R u55 Z3222 55),Z4281⟩,⟨⟨(R u96 Z1244 96),Z7494,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2336,Z3642,Z4442⟩⟩,⟨⟨⟨Z288,Z4715,Z288,Z288⟩,⟨(R u96 Z1604 96),(R (R Z7730 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2774,Z3989⟩,⟨⟨Z665,(R (R Z6832 u25 25) u89 89),Z665,Z665⟩,Z1954,Z3052,Z4138⟩,⟨⟨Z1037,(R (R Z7111 u21 21) u85 85),Z1037,Z1037⟩,(R u98 Z2170 98),Z3325,Z4327⟩,⟨⟨(R Z1382 u25 25),Z7545,(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u48 Z2362 48),Z3699,Z4497⟩⟩,⟨⟨⟨Z335,Z5052,Z335,Z335⟩,⟨(R u100 (R u98 Z1749 98) 100),Z7820,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,Z2840,Z4023⟩,⟨⟨Z765,(R (R Z6934 u21 21) u85 85),Z765,Z765⟩,Z2007,Z3108,Z4187⟩,⟨⟨(R Z1143 u85 85),Z7156,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2237 u75 75),Z3385,Z4363⟩,⟨⟨(R u96 Z1440 96),Z7605,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2433 112),Z3771,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z4642,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u32 Z1532 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R Z2652 u36 36) u50 50) u51 51),Z3855⟩,⟨⟨(R Z405 u80 80),Z5702,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u100 Z1863 100),(R (R Z2971 u50 50) u57 57),Z4059⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R Z6990 u25 25) u89 89),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R u112 Z2064 112),Z3163,Z4247⟩,⟨⟨(R u32 Z1215 32),(R (R Z7443 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2287 112),Z3505,Z4407⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4683,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1573 32),(R (R Z7700 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2734,Z3883⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R (R Z6807 u25 25) u89 89),(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,Z1912,(R (R Z3021 u51 51) u57 57),Z4110⟩,⟨⟨Z1010,(R (R Z7083 u21 21) u85 85),Z1010,Z1010⟩,Z2125,Z3253,Z4294⟩,⟨⟨Z1307,(R (R Z7505 u21 21) u85 85),Z1307,Z1307⟩,Z2340,Z3649,Z4454⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4722,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1608 96),Z7776,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2782 u114 114),Z3995⟩,⟨⟨Z669,(R (R Z6837 u25 25) u89 89),Z669,Z669⟩,(R u98 Z1962 98),Z3080,Z4157⟩,⟨⟨Z1041,(R (R Z7119 u25 25) u89 89),Z1041,Z1041⟩,Z2203,Z3333,Z4337⟩,⟨⟨(R Z1408 u89 89),(R (R (R (R Z7567 u21 21) u25 25) u85 85) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2403 48),Z3733,Z4510⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5132,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z7825,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,(R (R Z2887 u119 119) u128 128),Z4033⟩,⟨⟨(R Z774 u80 80),Z6951,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2018,Z3121,Z4199⟩,⟨⟨Z1148,Z7403,Z1148,Z1148⟩,(R Z2241 u75 75),Z3427,Z4371⟩,⟨⟨(R u96 Z1450 96),Z7616,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2437 112),Z3794,Z4606⟩⟩⟩,⟨⟨⟨⟨Z194,Z4647,Z194,Z194⟩,⟨(R u96 Z1546 96),(R (R Z7662 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2676 u114 114) u115 115),Z3861⟩,⟨⟨(R u10 Z472 10),Z6726,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1873,Z2985,Z4070⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7007,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 Z2071 112),Z3189,Z4255⟩,⟨⟨(R u32 Z1221 32),Z7458,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2314,Z3533,Z4415⟩⟩,⟨⟨⟨Z262,Z4695,Z262,Z262⟩,⟨(R u32 Z1579 32),(R (R Z7709 u25 25) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2750,Z3974⟩,⟨⟨Z628,(R (R Z6820 u21 21) u85 85),Z628,Z628⟩,(R Z1922 u97 97),Z3035,Z4118⟩,⟨⟨Z1018,Z7098,Z1018,Z1018⟩,(R Z2133 u97 97),(R (R Z3261 u119 119) u128 128),Z4306⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7514 u25 25) u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2344 u110 110),Z3665,Z4467⟩⟩,⟨⟨⟨Z308,Z4904,Z308,Z308⟩,⟨(R u96 Z1645 96),Z7796,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u55 Z2789 55),Z4006⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z6857,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,(R Z1974 u110 110),Z3093,Z4166⟩,⟨⟨Z1133,Z7139,Z1133,Z1133⟩,Z2217,Z3351,Z4350⟩,⟨⟨Z1413,(R (R Z7573 u21 21) u85 85),Z1413,Z1413⟩,(R u48 Z2409 48),Z3759,Z4530⟩⟩,⟨⟨⟨Z354,Z5202,Z354,Z354⟩,(R u100 (R u98 Z1845 98) 100),(R u113 Z2921 113),Z4039⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6963,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2026 u119 119),Z3135,Z4219⟩,⟨⟨Z1180,Z7415,Z1180,Z1180⟩,(R u48 Z2254 48),Z3452,Z4379⟩,⟨⟨(R u96 Z1457 96),(R (R (R (R Z7635 u21 21) u25 25) u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2481 112),Z3810,Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4630,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R (R Z7641 u21 21) u25 25) u85 85) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2517 113),Z3829⟩,⟨⟨Z382,Z5440,Z382,Z382⟩,(R u100 Z1853 100),(R u113 Z2936 113),Z4046⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6974 u21 21) u85 85),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u48 Z2032 48),Z3152,Z4235⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z7427 u21 21) u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2274 112),Z3488,Z4391⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4669,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1557 96),(R (R Z7670 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u55 (R u49 Z2692 49) 55),Z3874⟩,⟨⟨(R u11 Z522 11),Z6741,(R u11 Z522 11),(R u11 Z522 11)⟩,Z1897,(R Z2996 u114 114),Z4091⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7014,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,Z2084,(R (R Z3208 u110 110) u128 128),Z4270⟩,⟨⟨(R u96 Z1238 96),Z7465,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2333,Z3617,Z4426⟩⟩,⟨⟨⟨Z276,Z4711,Z276,Z276⟩,⟨(R u96 Z1601 96),(R (R Z7720 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2759 u50 50),Z3983⟩,⟨⟨Z651,(R (R Z6827 u21 21) u85 85),Z651,Z651⟩,(R Z1950 u34 34),(R Z3049 u115 115),Z4131⟩,⟨⟨Z1029,(R (R (R (R Z7107 u21 21) u25 25) u85 85) u89 89),Z1029,Z1029⟩,(R u10 Z2146 10),Z3321,Z4318⟩,⟨⟨(R Z1359 u74 74),Z7537,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2351 48),Z3677,Z4486⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4946,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7805,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u55 (R Z2809 u51 51) 55),Z4018⟩,⟨⟨(R u11 Z735 11),Z6868,(R u11 Z735 11),(R u11 Z735 11)⟩,(R u55 Z1996 55),(R Z3103 u128 128),Z4181⟩,⟨⟨Z1140,Z7149,Z1140,Z1140⟩,Z2229,Z3375,Z4359⟩,⟨⟨(R u32 Z1425 32),Z7598,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2430 112),Z3765,Z4543⟩⟩⟩,⟨⟨⟨⟨Z158,Z4637,Z158,Z158⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7654 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2646,Z3848⟩,⟨⟨(R Z401 u80 80),Z5492,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u100 (R u98 Z1858 98) 100),Z2962,Z4054⟩,⟨⟨(R Z931 u114 114),(R (R Z6981 u21 21) u85 85),(R Z931 u114 114),(R Z931 u114 114)⟩,(R u48 Z2050 48),Z3156,Z4242⟩,⟨⟨(R u32 Z1203 32),(R (R Z7435 u25 25) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2281 112),Z3498,Z4403⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1561 96),(R (R Z7680 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨(R u10 Z580 10),Z6799,(R u10 Z580 10),(R u10 Z580 10)⟩,Z1905,Z3006,Z4103⟩,⟨⟨Z993,(R (R Z7070 u21 21) u85 85),Z993,Z993⟩,Z2110,(R Z3234 u64 64),Z4282⟩,⟨⟨(R u96 Z1245 96),Z7499,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2337,Z3644,Z4446⟩⟩,⟨⟨⟨Z289,Z4717,Z289,Z289⟩,⟨(R u96 Z1605 96),(R (R Z7732 u25 25) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2775,Z3990⟩,⟨⟨Z666,(R (R Z6833 u25 25) u89 89),Z666,Z666⟩,(R u98 Z1956 98),Z3054,Z4142⟩,⟨⟨Z1038,(R (R Z7113 u21 21) u85 85),Z1038,Z1038⟩,(R u98 Z2176 98),Z3326,Z4333⟩,⟨⟨Z1395,Z7550,Z1395,Z1395⟩,(R u48 Z2363 48),Z3703,Z4498⟩⟩,⟨⟨⟨Z336,Z5061,Z336,Z336⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7821,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u55 Z2841 55),Z4026⟩,⟨⟨Z766,Z6937,Z766,Z766⟩,Z2010,Z3109,Z4190⟩,⟨⟨(R Z1144 u85 85),Z7157,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2238 u75 75),Z3393,Z4366⟩,⟨⟨(R u96 Z1444 96),Z7606,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2434 112),Z3773,Z4591⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z4643,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u32 Z1533 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u100 Z2671 100),Z3856⟩,⟨⟨(R u65 Z450 65),Z5746,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u100 Z1864 100),Z2973,Z4062⟩,⟨⟨Z936,Z7002,Z936,Z936⟩,(R u112 Z2065 112),(R Z3181 u64 64),Z4250⟩,⟨⟨(R u32 Z1216 32),Z7453,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2295,Z3506,Z4410⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4686,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1575 32),(R (R Z7702 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2743,Z3885⟩,⟨⟨Z618,Z6811,Z618,Z618⟩,(R Z1918 u97 97),(R (R Z3025 u51 51) u57 57),Z4111⟩,⟨⟨Z1014,(R (R Z7084 u25 25) u89 89),Z1014,Z1014⟩,Z2128,Z3256,Z4298⟩,⟨⟨(R u10 Z1327 10),(R (R Z7506 u21 21) u85 85),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2341,Z3651,Z4458⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4726,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7777,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R Z2783 u114 114),Z3998⟩,⟨⟨Z670,Z6849,Z670,Z670⟩,(R u98 Z1963 98),Z3081,Z4158⟩,⟨⟨Z1095,(R (R Z7120 u25 25) u89 89),Z1095,Z1095⟩,(R u11 Z2204 11),Z3335,Z4338⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z7569 u21 21) u85 85),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2404 48),Z3735,Z4511⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5147,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1791 u3 3) u51 51),Z7830,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2890 u119 119) u128 128),Z4034⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z6952,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z2021,(R Z3126 u57 57),Z4202⟩,⟨⟨(R u55 Z1158 55),Z7404,(R u55 Z1158 55),(R u55 Z1158 55)⟩,Z2242,Z3428,Z4374⟩,⟨⟨(R u96 Z1451 96),Z7617,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3795,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4650,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1547 96),(R (R Z7665 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2681,Z3864⟩,⟨⟨(R u10 Z475 10),Z6735,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1880,Z2988,Z4074⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7008,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 (R u100 Z2073 100) 112),Z3191,Z4258⟩,⟨⟨(R u96 Z1229 96),Z7459,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2315,Z3578,Z4417⟩⟩,⟨⟨⟨Z263,Z4702,Z263,Z263⟩,⟨(R u32 Z1580 32),(R (R Z7710 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2754,Z3975⟩,⟨⟨Z634,(R (R Z6821 u21 21) u85 85),Z634,Z634⟩,(R Z1923 u97 97),Z3037,Z4119⟩,⟨⟨Z1019,Z7099,Z1019,Z1019⟩,(R Z2134 u97 97),(R (R Z3262 u119 119) u128 128),Z4310⟩,⟨⟨(R Z1355 u89 89),(R (R Z7516 u25 25) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2345 u110 110),Z3668,Z4470⟩⟩,⟨⟨⟨Z309,Z4909,Z309,Z309⟩,⟨(R u96 Z1648 96),Z7797,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u55 Z2795 55),Z4007⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z6860,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,Z1977,Z3094,Z4167⟩,⟨⟨Z1134,Z7142,Z1134,Z1134⟩,Z2218,Z3352,Z4351⟩,⟨⟨(R u32 Z1414 32),(R (R Z7577 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2410 48),Z3761,Z4531⟩⟩,⟨⟨⟨Z359,Z5267,Z359,Z359⟩,(R u100 (R u98 Z1846 98) 100),(R u113 Z2924 113),Z4041⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6964,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2027 u119 119),Z3137,Z4222⟩,⟨⟨Z1191,Z7416,Z1191,Z1191⟩,(R u48 Z2255 48),Z3455,Z4386⟩,⟨⟨(R u96 Z1458 96),(R (R (R (R Z7636 u21 21) u25 25) u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3813,Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19705 ok19705)
