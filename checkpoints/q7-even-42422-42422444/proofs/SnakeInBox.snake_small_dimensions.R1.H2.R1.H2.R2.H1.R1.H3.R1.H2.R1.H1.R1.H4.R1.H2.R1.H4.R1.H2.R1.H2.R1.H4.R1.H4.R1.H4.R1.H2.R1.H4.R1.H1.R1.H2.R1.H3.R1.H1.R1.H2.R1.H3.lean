import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s19764 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9371783745845017919518) (lf 1204357) (lf 1204357)) (node (lf 3288702993) (lf 1157560357452955718) (lf 3288702993) (lf 3288702993)) (node (lf 135804653068487) (lf 7305658335394219212826) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 113811198713999) (lf 7896161326730020814902) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450035) (lf 9002650696090946486284) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523603999) (lf 1098987168514752554) (lf 8523603999) (lf 8523603999)) (lf 3178845)) (node (node (lf 7969822190145161576584) (lf 1157540562351046668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 8781596011980690964492) (lf 1450145) (lf 1450145)) (lf 131957436039342) (lf 6641539514444890226704)) (node (node (lf 12148088965) (lf 1157540563290570778) (lf 12148088965) (lf 12148088965)) (node (lf 13893165199) (lf 1125984577425457172) (lf 13893165199) (lf 13893165199)) (lf 1144052860663316666) (lf 8043492070646436053020))) (node (node (node (lf 84122371432581) (lf 9372026947921477763116) (lf 84122371432581) (lf 84122371432581)) (node (lf 168229171789875) (lf 1157562559563251828) (lf 168229171789875) (lf 168229171789875)) (node (lf 16711885015) (lf 1107970178647736346) (lf 16711885015) (lf 16711885015)) (lf 3195179)) (node (node (lf 97316510998665) (lf 8043735281518988918842) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 7305586270103599759372) (lf 8389107771) (lf 8389107771)) (node (lf 663585) (lf 9003083073541012045894) (lf 663585) (lf 663585)) (lf 3506545)) (node (node (lf 120407194820755) (lf 882794047180668942) (lf 120407194820755) (lf 120407194820755)) (node (lf 116561655931012) (lf 675618012786769934) (lf 116561655931012) (lf 116561655931012)) (lf 2007157) (lf 7822320286348798918672)) (node (node (lf 12215238823) (lf 1157562554328760358) (lf 12215238823) (lf 12215238823)) (node (lf 14027448521) (lf 130849266090004) (lf 14027448521) (lf 14027448521)) (lf 9445881521099734106334) (lf 7379508363183486566428))) (node (node (node (lf 221199) (lf 9150422825756193669166) (lf 221199) (lf 221199)) (node (lf 93696104730989123407757334) (lf 639585916695986184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 891803990382428198) (lf 121510733439131) (lf 121510733439131)) (lf 3506491)) (node (node (lf 1243039680132481045) (lf 9372081014206750490710) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341883) (lf 747674507313201164) (lf 8523341883) (lf 8523341883)) (lf 958533) (lf 3375485)) (node (node (lf 103914386186381) (lf 115459526115348) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101460473106039095304) (lf 7305658328797149446158) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69827109511255) (lf 9297861658262689251352)) (node (node (lf 1515689) (lf 134151224066090) (lf 1515689) (lf 1515689)) (node (lf 118211795902611) (lf 7305658333195195957270) (lf 118211795902611) (lf 118211795902611)) (lf 3350935) (lf 8043699236229295472668))) (node (node (node (lf 112710479093893) (lf 9298239972726016966702) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 1071931485487185928) (lf 8120639541) (lf 8120639541)) (node (lf 105181121517887267174711324) (lf 9076743931454231822374) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3490121)) (node (node (lf 100615985488019) (lf 1157559253780561928) (lf 100615985488019) (lf 100615985488019)) (node (lf 466993) (lf 945832893065084940) (lf 466993) (lf 466993)) (lf 16107798700) (lf 6862873421732043227152)) (node (node (lf 7010483411371519295630) (lf 1157555956185153558) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12249052440094493409292) (lf 9002956941965119864846) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 113643749955258445950812216) (lf 7822320290746845429784)) (node (node (lf 25841409253391) (lf 891820483057057825) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406084) (lf 1125982378402398230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178773) (lf 7895981169550786134046)))) (node (node (node (node (lf 13221568645) (lf 9298140884738121613342) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 1098993768604794962) (lf 7583703057) (lf 7583703057)) (node (lf 8191327264458147414166) (lf 9224119719063502241818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490079)) (node (node (lf 113261375783055) (lf 9371909859828724056118) (lf 113261375783055) (lf 113261375783055)) (node (lf 67623924883483) (lf 693631310173995020) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070879) (lf 1108000964973576234) (lf 14967070879) (lf 14967070879)) (lf 3473761)) (node (node (lf 50029859676187) (lf 1157560353560641548) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 9076897039547911536652) (lf 1613893) (lf 1613893)) (lf 13577380161132323012656) (lf 7526983229984559317008)) (node (node (lf 11544100996) (lf 1157560354500165658) (lf 11544100996) (lf 11544100996)) (node (lf 122609439662223) (lf 1098969576328445972) (lf 122609439662223) (lf 122609439662223)) (lf 114852675792889672658288700) (lf 9371657643955939688476))) (node (node (node (lf 110511187370117) (lf 9371756733043346669614) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538661834773) (lf 5534653800828964536328) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885001) (lf 9076689881661633511450) (lf 16711885001) (lf 16711885001)) (lf 3391789)) (node (node (lf 7674638256168252833928) (lf 9371927876426256826426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 9224047653772882788364) (lf 8389107757) (lf 8389107757)) (lf 1827025) (lf 3277175)) (node (node (lf 981886983818403986) (lf 1071934784021995534) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1468220762757857351) (lf 9076473702282449567758) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8121131061) (lf 9372080975723843518480)) (node (node (lf 10920724719606218145800) (lf 107756703268897) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027432081) (lf 1071965570347876372) (lf 14027432081) (lf 14027432081)) (lf 2105473) (lf 7379517370382741323804))) (node (node (node (lf 1946296333) (lf 9150512897748741242926) (lf 1946296333) (lf 1946296333)) (node (lf 105015642742935) (lf 6124994647185017716744) (lf 105015642742935) (lf 105015642742935)) (node (lf 16846119123) (lf 1125991174495354918) (lf 16846119123) (lf 16846119123)) (lf 3473729)) (node (node (lf 47830836387863) (lf 9372081028500401651824) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 9002758782482003574796) (lf 8523341855) (lf 8523341855)) (lf 16711753897) (lf 3473789)) (node (node (lf 8117414157133615939724) (lf 141303619682324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270279) (lf 9076545759876487626766) (lf 14564270279) (lf 14564270279)) (lf 1684415537923154006) (lf 6862900447727854010392)) (node (node (lf 3959791659) (lf 137447141097505) (lf 3959791659) (lf 3959791659)) (node (lf 1744981) (lf 9224119716864478986262) (lf 1744981) (lf 1744981)) (lf 3514795) (lf 8855419025868775440412))) (node (node (node (lf 918828891648401540) (lf 9371765743541136310324) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639157) (lf 1071931485487251464) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 130849266090026) (lf 14832853149) (lf 14832853149)) (lf 3440975)) (node (node (lf 963857191877664914) (lf 88520081440780) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 1125976880844259340) (lf 1564861) (lf 1564861)) (lf 69826572574799) (lf 8043465042451602014224)) (node (node (lf 8191210140627843072142) (lf 1157560354231730198) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758931085) (lf 891795194289242132) (lf 13758931085) (lf 13758931085)) (lf 16712130777) (lf 9372062965723380514840)) (node (node (lf 91277957943850287122169870) (lf 1157540566109143108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 9224263832052555104278) (lf 1761367) (lf 1761367)) (lf 3162391) (lf 7822203200455068467230)))) (node (node (node (node (lf 1122313) (lf 7379517376979811090472) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 1126015363751493665) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 945840589646413850) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 26939175854093) (lf 9298276005921082507318) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705696443) (lf 882782497342128140) (lf 137451705696443) (lf 137451705696443)) (node (lf 14966972575) (lf 1108019656671526954) (lf 14966972575) (lf 14966972575)) (lf 3424613)) (node (node (lf 50031738740763) (lf 1157507577135939598) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704884293) (lf 693632409685622798) (lf 5704884293) (lf 5704884293)) (lf 1974449) (lf 9297870661063897497616)) (node (node (lf 1324087980348211239) (lf 91270269976614) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7583965263) (lf 107756703268884) (lf 7583965263) (lf 7583965263)) (lf 16980599005) (lf 6862963500321660567580))) (node (node (node (lf 110512261243017) (lf 7896026214343152943150) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443187381) (lf 630578717978099720) (lf 16443187381) (lf 16443187381)) (node (lf 67626206978075) (lf 9076743924857162055706) (lf 67626206978075) (lf 67626206978075)) (lf 3162419)) (node (node (lf 115459056910483) (lf 9372081006510169096264) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107357) (lf 7231817308207136849932) (lf 12685107357) (lf 12685107357)) (lf 1810641) (lf 3449251)) (node (node (lf 33537051025429) (lf 141297579147284) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393167559) (lf 7305604285601620901902) (lf 118211393167559) (lf 118211393167559)) (lf 16712114357) (lf 6420169582758764707864)) (node (node (lf 11342766217) (lf 108862456250410) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1108019656671526932) (lf 1728595) (lf 1728595)) (lf 1056881) (lf 7822257242551085383708))) (node (node (node (lf 42333143965709) (lf 8855392014166615818286) (lf 42333143965709) (lf 42333143965709)) (node (lf 855785096552431766) (lf 747672307753074696) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869909) (lf 1125991174495420454) (lf 6241869909) (lf 6241869909)) (lf 3178821)) (node (node (lf 1252047979033067543) (lf 141296371138568) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292319) (lf 891789696731267084) (lf 12819292319) (lf 12819292319)) (lf 16644636840) (lf 3408255)) (node (node (lf 52228882915343) (lf 82466190925846) (lf 52228882915343) (lf 52228882915343)) (node (lf 7969930299079227113608) (lf 891790796242894862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114800375) (lf 8043492068447412797464)) (node (node (lf 11068316686594672508940) (lf 141300532297778) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 64327135158293) (lf 945838390623158294) (lf 64327135158293) (lf 64327135158293)) (lf 3211529) (lf 9372026939125384740892))) (node (node (node (lf 2080514063) (lf 9372026952319524274228) (lf 2080514063) (lf 2080514063)) (node (lf 12416622761) (lf 5682236762817187397644) (lf 12416622761) (lf 12416622761)) (node (lf 14832738461) (lf 891820483057057834) (lf 14832738461) (lf 14832738461)) (lf 3277139)) (node (node (lf 1253401) (lf 725164211797442572) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 9002893890470824935436) (lf 2105535) (lf 2105535)) (lf 1648386740367253582) (lf 6420169578360718196752)) (node (node (lf 270361) (lf 88521021145114) (lf 270361) (lf 270361)) (node (lf 13758931085) (lf 1125982378402168852) (lf 13758931085) (lf 13758931085)) (lf 69827377979483) (lf 6420178592157042720796)) (node (node (lf 131404458746023) (lf 1157560357318737988) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 9224317875248083648534) (lf 65426780905495) (lf 65426780905495)) (lf 3293463) (lf 6863008537417445982238)))) (node (node (node (node (lf 1188972293469110281) (lf 9372026945722454507560) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686353) (lf 1126030756914511905) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 1125984577425588250) (lf 5973286937) (lf 5973286937)) (lf 3424553)) (node (node (lf 82209907429036952849072136) (lf 8043681238323460374586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705688218) (lf 1107962482066096140) (lf 137451705688218) (lf 137451705688218)) (node (lf 778273) (lf 1071965570347876402) (lf 778273) (lf 778273)) (lf 3408241)) (node (node (lf 120407194837147) (lf 78068144414734) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853765) (lf 1098956382188765198) (lf 117111478853765) (lf 117111478853765)) (lf 2056439) (lf 9371765723749927010320)) (node (node (lf 100617059377319) (lf 1157540564095877158) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965257) (lf 134148203560980) (lf 7583965257) (lf 7583965257)) (lf 69827243729007) (lf 7379481341585722294300))) (node (node (node (lf 900812294652559497) (lf 7600896323561772761134) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 30239992635415) (lf 9002641686692668473352) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 9224470999834437779482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309875)) (node (node (lf 46732801187861) (lf 9372026969911710318676) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 9002704739286475030540) (lf 12684992669) (lf 12684992669)) (lf 1777825) (lf 3187075)) (node (node (lf 51131384569883) (lf 17247322132) (lf 51131384569883) (lf 51131384569883)) (node (lf 14362984647) (lf 9224065669270903930894) (lf 14362984647) (lf 14362984647)) (lf 136905641074869) (lf 7600761203478323494936)) (node (node (lf 12416524455) (lf 141301337702442) (lf 12416524455) (lf 12416524455)) (node (lf 185823505580115) (lf 8781343815899115896854) (lf 185823505580115) (lf 185823505580115)) (lf 2105585) (lf 9297996768450533867548))) (node (node (node (lf 95118293082253) (lf 9150566940944269787182) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 74770146476040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 9002902911963730853926) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 118207768879251) (lf 945844441561317384) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 1107962482066276364) (lf 17114325151) (lf 17114325151)) (lf 16174915757) (lf 5829855753602429288464)) (node (node (lf 87421577519247) (lf 882787994900373526) (lf 87421577519247) (lf 87421577519247)) (node (lf 1687756) (lf 1107963581577904142) (lf 1687756) (lf 1687756)) (lf 17114783927) (lf 7379517368183718068248)) (node (node (lf 12684992653) (lf 141303619682354) (lf 12684992653) (lf 12684992653)) (node (lf 119311307530437) (lf 891795194289471510) (lf 119311307530437) (lf 119311307530437)) (lf 3375377) (lf 6862963501421172195358))) (node (node (node (lf 5301854223) (lf 9371783759039157452854) (lf 5301854223) (lf 5301854223)) (node (lf 16711622809) (lf 7231763265011608305676) (lf 16711622809) (lf 16711622809)) (node (lf 8523604059) (lf 1107993268392067114) (lf 8523604059) (lf 8523604059)) (lf 3424597)) (node (node (lf 84628054252200188107210760) (lf 88520081686540) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 8781541968785162420236) (lf 2105533) (lf 2105533)) (lf 132507191861423) (lf 8043483056850111528976)) (node (node (lf 1319065) (lf 891797393312587802) (lf 1319065) (lf 1319065)) (node (lf 14027448519) (lf 891797393312530452) (lf 14027448519) (lf 14027448519)) (lf 1702429936701104186) (lf 7526983236581629083676)) (node (node (lf 1071961176731410574) (lf 945864784204152902) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804250415255) (lf 9224470997635414523926) (lf 135804250415255) (lf 135804250415255)) (lf 3490073) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1196164) (lf 8043699237328807100446) (lf 1196164) (lf 1196164)) (node (lf 7583703085) (lf 1126008769299300422) (lf 7583703085) (lf 7583703085)) (node (lf 122609976533143) (lf 7748380193164053757978) (lf 122609976533143) (lf 122609976533143)) (lf 3359007)) (node (node (lf 113811198828687) (lf 8855392018564662329398) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439015923739) (lf 9076437672385918910476) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070935) (lf 1107994367903711274) (lf 14967070935) (lf 14967070935)) (lf 3318163)) (node (node (lf 972878685320454280) (lf 1157555955514064908) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 9002956940865608237068) (lf 2105521) (lf 2105521)) (lf 1144046262788145326) (lf 6715326490739862650896)) (node (node (lf 12148121733) (lf 1098966830100152346) (lf 12148121733) (lf 12148121733)) (node (lf 16040845519) (lf 91262283989012) (lf 16040845519) (lf 16040845519)) (lf 2072701) (lf 8855148809891132719132))) (node (node (node (lf 92918464454789) (lf 9372080991117006307372) (lf 92918464454789) (lf 92918464454789)) (node (lf 168229171806259) (lf 1157562559697469558) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384921) (lf 1125984577425653786) (lf 14564384921) (lf 14564384921)) (lf 3244331)) (node (node (lf 114908697043081) (lf 8855419042361449857082) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 7748308127873434304524) (lf 4094074909) (lf 4094074909)) (node (lf 106390194915959185433296928) (lf 9076870049835984470086) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539313)) (node (node (lf 837756402579759250) (lf 1157532865903755278) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 116561924366468) (lf 7305586271203111387150) (lf 116561924366468) (lf 116561924366468)) (lf 8389599349) (lf 8043681215233716191248)) (node (node (lf 1384489) (lf 3355787297) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 134148203626516) (lf 16174948559) (lf 16174948559)) (lf 9445881521099733975230) (lf 8043591149838238384156))) (node (node (node (lf 352271) (lf 9297996778346138517550) (lf 352271) (lf 352271)) (node (lf 101717107859607) (lf 675614712372822024) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853147) (lf 945847186716180518) (lf 14832853147) (lf 14832853147)) (lf 3350935)) (node (node (lf 1243039680132513813) (lf 9372026973210245202010) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309023) (lf 7231871351402665394188) (lf 4228309023) (lf 4228309023)) (lf 23891705924) (lf 3391869)) (node (node (lf 846764701413228684) (lf 141301337702420) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12101460473106039078920) (lf 7748380186566983991310) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69827109511223) (lf 9371648634557661675544)) (node (node (lf 1384585) (lf 141303619682346) (lf 1384585) (lf 1384585)) (node (lf 14295916691) (lf 7748380190965030502422) (lf 14295916691) (lf 14295916691)) (lf 3416479) (lf 8043735265026314502172))) (node (node (node (lf 112711552966797) (lf 9372026949020989390894) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 1098953083654062088) (lf 3825541145) (lf 3825541145)) (node (lf 14832853205) (lf 107756703334442) (lf 14832853205) (lf 14832853205)) (lf 3539273)) (node (node (lf 118208171532435) (lf 1107974028146950152) (lf 118208171532435) (lf 118208171532435)) (node (lf 466977) (lf 1071933684510507020) (lf 466977) (lf 466977)) (lf 16913105068) (lf 7379382255796850196496)) (node (node (lf 8191075032088930599054) (lf 1098966829831716886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1495245659191222284) (lf 747680004065902612) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 13872528070710259286072) (lf 8043681219631762702360)) (node (node (lf 61026049810471) (lf 891820489163980868) (lf 61026049810471) (lf 61026049810471)) (node (lf 990910679573217476) (lf 8781541974282720559126) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195157) (lf 8043555122140730982430)))) (node (node (node (node (lf 1155205) (lf 9371927861033094037534) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 1157559258746617938) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 84665751126042) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522847)) (node (node (lf 113261375897743) (lf 9298140897932261146678) (lf 113261375897743) (lf 113261375897743)) (node (lf 94905178124558541550600218) (lf 747674506507747340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967038159) (lf 1126015363751493674) (lf 14967038159) (lf 14967038159)) (lf 3490145)) (node (node (lf 50031738724379) (lf 1125988426924900364) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 9224470992137856385036) (lf 46734412161093) (lf 46734412161093)) (lf 1657395039200477232) (lf 7822131135164449013776)) (node (node (lf 12080971908) (lf 1125988427864424474) (lf 12080971908) (lf 12080971908)) (node (lf 131405532684431) (lf 1107976775717404692) (lf 131405532684431) (lf 131405532684431)) (lf 14020102025499227422780) (lf 6862945485923151052828))) (node (node (node (lf 92919001391241) (lf 6863008546213539004462) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412501) (lf 5682227753418909384712) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564270233) (lf 9224263834251578359834) (lf 14564270233) (lf 14564270233)) (lf 3457325)) (node (node (lf 10403111059) (lf 9372026955618059157562) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 6125012663782550487052) (lf 8389107741) (lf 8389107741)) (lf 2105567) (lf 3309943)) (node (node (lf 981886983952621714) (lf 1157560353694859278) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 179225630408775) (lf 6125012664882062114830) (lf 179225630408775) (lf 179225630408775)) (lf 66528305913909) (lf 5829873772398985314328)) (node (node (lf 1333096279248805896) (lf 107762944606250) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 16174948553) (lf 1098987168514752532) (lf 16174948553) (lf 16174948553)) (lf 1056895) (lf 7896026204447548293148))) (node (node (node (lf 5167521805) (lf 9298086850338686091310) (lf 5167521805) (lf 5167521805)) (node (lf 135802505322663) (lf 675614713715015688) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569883) (lf 882796790993535014) (lf 14698569883) (lf 14698569883)) (lf 3506497)) (node (node (lf 47832447000599) (lf 9372081032898448162936) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 9076545758776975998988) (lf 12819325111) (lf 12819325111)) (lf 16644964552) (lf 3506557)) (node (node (lf 990895282853224588) (lf 137447141023764) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13490512009) (lf 9224119712466432475150) (lf 13490512009) (lf 13490512009)) (lf 1684415537923153974) (lf 7379409281792660979736)) (node (node (lf 3959808043) (lf 141304022384682) (lf 3959808043) (lf 3959808043)) (node (lf 51132995625029) (lf 82466727870486) (lf 51132995625029) (lf 51132995625029)) (lf 3547567) (lf 9150566931048665137180))) (node (node (node (lf 918828892453732493) (lf 7822257255745224917044) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639145) (lf 1098953083654127624) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 134148203626538) (lf 14832804045) (lf 14832804045)) (lf 3162451)) (node (node (lf 963870386017198226) (lf 141296639574028) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564857) (lf 7305793435686459179020) (lf 1564857) (lf 1564857)) (lf 69826572574767) (lf 9297843639466133225488)) (node (node (lf 1318945) (lf 1125988427595989014) (lf 1318945) (lf 1318945)) (node (lf 1810637) (lf 1071939182068416532) (lf 1810637) (lf 1810637)) (lf 16712114393) (lf 9372080980121890029592)) (node (node (lf 97318524477583) (lf 1157555959272161348) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003847) (lf 8781596017478249103382) (lf 65426781003847) (lf 65426781003847)) (lf 3211543) (lf 6862999530218191224862)))) (node (node (node (node (lf 22541666230281) (lf 9371765736944066543656) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 1099009161767583854) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 1071941381091835930) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 26939175854089) (lf 9372062982216054931510) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 891789696731086860) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587295) (lf 1126034055449444394) (lf 17114587295) (lf 17114587295)) (lf 3211631)) (node (node (lf 6107389979) (lf 725164211931660302) (lf 6107389979) (lf 6107389979)) (node (lf 1459212463857270853) (lf 747675606019375118) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2023669) (lf 7822203192758487072784)) (node (node (lf 161631296618535) (lf 141298384584742) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465169) (lf 108856349114388) (lf 5436465169) (lf 5436465169)) (lf 16980549821) (lf 8043555121041219354652))) (node (node (node (lf 756688309946753156) (lf 8855256906177794457646) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16443220149) (lf 7231754255613330292744) (lf 16443220149) (lf 16443220149)) (node (lf 67626341195803) (lf 9224317877447106904090) (lf 67626341195803) (lf 67626341195803)) (lf 3195187)) (node (node (lf 29139004497941) (lf 9372081008709192351820) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 7305604284502109274124) (lf 12685058221) (lf 12685058221)) (lf 2105565) (lf 3473785)) (node (node (lf 51129237069845) (lf 2818842644) (lf 51129237069845) (lf 51129237069845)) (node (lf 117661570236615) (lf 8781343811501069385742) (lf 117661570236615) (lf 117661570236615)) (lf 16980549813) (lf 6641530511643681980440)) (node (node (lf 1384615) (lf 141300532297770) (lf 1384615) (lf 1384615)) (node (lf 50033618231379) (lf 1126034055449444372) (lf 50033618231379) (lf 50033618231379)) (lf 2105599) (lf 8043618171436002656284))) (node (node (node (lf 42334217707533) (lf 9371900848231422787630) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 747672308289945608) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869901) (lf 7305793449980110340134) (lf 6241869901) (lf 6241869901)) (lf 3293509)) (node (node (lf 1252047979033116695) (lf 725164211529007112) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325175) (lf 945832893065019404) (lf 17114325175) (lf 17114325175)) (lf 136355549610152) (lf 3441023)) (node (node (lf 52231030431771) (lf 88520752709654) (lf 52231030431771) (lf 52231030431771)) (node (lf 14698537165) (lf 945833992576647182) (lf 14698537165) (lf 14698537165)) (lf 140204444672183) (lf 8855148807692109463576)) (node (node (lf 1351112876781576204) (lf 115459526115378) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 64327135043605) (lf 1071939182068580374) (lf 64327135043605) (lf 64327135043605)) (lf 3260681) (lf 9372080982320913285148))) (node (node (node (lf 25840603766799) (lf 9372080995515052818484) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 6124958620587021942796) (lf 12416622745) (lf 12416622745)) (node (lf 16980353181) (lf 945863679390810154) (lf 16980353181) (lf 16980353181)) (lf 3293523)) (node (node (lf 13745439023113) (lf 747686058225090572) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 9076680866765797359628) (lf 1548473) (lf 1548473)) (lf 1648386740367253550) (lf 6862891436130552741904)) (node (node (lf 270353) (lf 141297579278362) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 747682203089190932) (lf 1695823) (lf 1695823)) (lf 69827377979451) (lf 6641539521041959993372)) (node (node (lf 131403384938639) (lf 1126007667169984545) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 9003083047152732979222) (lf 119311441748167) (lf 119311441748167)) (lf 3326231) (lf 7379535385880762466334)))) (node (node (node (node (lf 1188989885655154697) (lf 9372080988917983051816) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 32439284441139) (lf 1108019659557224564) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901657) (lf 891797393312727066) (lf 8120901657) (lf 8120901657)) (lf 3457321)) (node (node (lf 82209907429036952849055752) (lf 8043699252721969889338) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 1125976880844013580) (lf 4094124085) (lf 4094124085)) (node (lf 761937) (lf 1098987168514752562) (lf 761937) (lf 761937)) (lf 3441009)) (node (node (lf 102814874558611) (lf 88520215838734) (lf 102814874558611) (lf 102814874558611)) (node (lf 116561924391109) (lf 5682272792713718054926) (lf 116561924391109) (lf 116561924391109)) (lf 2023635) (lf 8043618164838932889616)) (node (node (lf 100067236446375) (lf 1098969579348983846) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436416017) (lf 135247849406484) (lf 5436416017) (lf 5436416017)) (lf 69827243728991) (lf 7822203199355556839452))) (node (node (node (lf 122893) (lf 7822257252446690033710) (lf 122893) (lf 122893)) (node (lf 65424633258023) (lf 9076428662987640897544) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844770185242) (lf 9224480007033692536858) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3326259)) (node (node (lf 1243022086335823893) (lf 9372081013107238862932) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091053) (lf 9076491715581447454732) (lf 16980091053) (lf 16980091053)) (lf 2105553) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 107756703195156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 747675606287958030) (lf 1646665) (lf 1646665)) (lf 139104664330421) (lf 7895909108658213191704)) (node (node (lf 11342766217) (lf 130849266024481) (lf 11342766217) (lf 11342766217)) (node (lf 185823505596499) (lf 747680004334469142) (lf 185823505596499) (lf 185823505596499)) (lf 3219847) (lf 9371783744745506291740))) (node (node (node (lf 112710479126669) (lf 9298140893534214635566) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974220062870) (lf 882780298319052808) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369933) (lf 9076689888258703278118) (lf 8389369933) (lf 8389369933)) (lf 3260743)) (node (node (lf 100615985504407) (lf 1157540562082611208) (lf 100615985504407) (lf 100615985504407)) (node (lf 516145) (lf 1125976880844193804) (lf 516145) (lf 516145)) (lf 16980222125) (lf 6346364587667236257808)) (node (node (lf 105014032031895) (lf 891801246972297238) (lf 105014032031895) (lf 105014032031895)) (node (lf 1786060) (lf 1125977980355821582) (lf 1786060) (lf 1786060)) (lf 16577650871) (lf 7896026202248525037592)) (node (node (lf 1548461) (lf 141303753916466) (lf 1548461) (lf 1548461)) (node (lf 121510330785989) (lf 1071939182068645910) (lf 121510330785989) (lf 121510330785989)) (lf 3440913) (lf 7379472335485979164702))) (node (node (node (lf 9961593105864873607183) (lf 9371846809433940754486) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1531963) (lf 7305550241306580729868) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 1126007667169984554) (lf 6376087583) (lf 6376087583)) (lf 3539285)) (node (node (lf 84628054252200188107194376) (lf 882794047046451212) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 9002902897670079692812) (lf 1515697) (lf 1515697)) (lf 140203773255855) (lf 9150287701274697891856)) (node (node (lf 1319057) (lf 891801247240732698) (lf 1319057) (lf 1319057)) (node (lf 14027448463) (lf 1071941381091704852) (lf 14027448463) (lf 14027448463)) (lf 1702428837122097210) (lf 7600770212876601507868)) (node (node (lf 3288719401) (lf 1157540566243360838) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631495) (lf 9224480004834669281302) (lf 122609976631495) (lf 122609976631495)) (lf 3522841) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 9463472261) (lf 8855419026968287068190) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 1157555960211685458) (lf 3288670225) (lf 3288670225)) (node (lf 135804116066455) (lf 9002758790178584969242) (lf 135804116066455) (lf 135804116066455)) (lf 3408159)) (node (node (lf 95668115996815) (lf 9371900852629469298742) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949035) (lf 9224011624975863758860) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967070927) (lf 1126008766681628714) (lf 14967070927) (lf 14967070927)) (lf 3408225)) (node (node (lf 1269787) (lf 1098966829160628236) (lf 1269787) (lf 1269787)) (node (lf 2105505) (lf 9076743917160580661260) (lf 2105505) (lf 2105505)) (lf 139654017433774) (lf 6862900443329807499280)) (node (node (lf 98967590600836) (lf 1157559254988521498) (lf 98967590600836) (lf 98967590600836)) (node (lf 14966972559) (lf 91262820859924) (lf 14966972559) (lf 14966972559)) (lf 14020102025499227619420) (lf 9150296715071022415900))) (node (node (node (lf 110510650499205) (lf 6862999539014284247086) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 8781541976481743814682) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 7674638256168252850316) (lf 9150566947541339553850) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 9002686724887965515788) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 9076897071433748742214) (lf 1827037) (lf 1827037)) (lf 3211639)) (node (node (lf 981871590655615122) (lf 891790796242821134) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1630279) (lf 8781325797102559870990) (lf 1630279) (lf 1630279)) (lf 68727597867093) (lf 8043744265628499492880)) (node (node (lf 26940786663433) (lf 10804936746) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448465) (lf 135247849472020) (lf 14027448465) (lf 14027448465)) (lf 9445881521099197104318) (lf 9371756723147742019612))) (node (node (node (lf 352283) (lf 9371783754641110941742) (lf 352283) (lf 352283)) (node (lf 135802102669479) (lf 693629111150739464) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070931) (lf 1098969576328478758) (lf 14967070931) (lf 14967070931)) (lf 3408193)) (node (node (lf 1237015) (lf 9372081016405773746266) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 7305658327697637818380) (lf 4228243487) (lf 4228243487)) (lf 16712081609) (lf 3416479)) (node (node (lf 990879889489084556) (lf 141303216979988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490512069) (lf 8781397854696597929998) (lf 13490512069) (lf 13490512069)) (lf 66528440148023) (lf 6346391613663047041048)) (node (node (lf 32438747504683) (lf 135247849406497) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134419) (lf 9002758787979561713686) (lf 14430134419) (lf 14430134419)) (lf 3449251) (lf 8043744272225569259548))) (node (node (node (lf 774704907479523460) (lf 9372062977818008420398) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639529) (lf 1107960283043020808) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 108856349179946) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 118209782210711) (lf 1125988426656464904) (lf 118209782210711) (lf 118209782210711)) (node (lf 401441) (lf 1098955282677383180) (lf 401441) (lf 401441)) (lf 138554572898476) (lf 7822104113566684741648)) (node (node (lf 8191210140627843104918) (lf 1157559254720086038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1712333) (lf 82466190835732) (lf 1712333) (lf 1712333)) (lf 13872528070710125068344) (lf 9371909843336049639448)) (node (node (lf 61026049810447) (lf 945863679390810145) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269854716114) (lf 9002902903167637831702) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3227925) (lf 7379481342685233922078)))) (node (node (node (node (lf 13221601413) (lf 9372026940224896368670) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 1108000967859552338) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 882790193923702810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 1187857) (lf 9150666024534118629430) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 76968632680460) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038111) (lf 1099009158747635754) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 3959676955) (lf 1157562552583929868) (lf 3959676955) (lf 3959676955)) (node (lf 5167980613) (lf 9224479999337111142412) (lf 5167980613) (lf 5167980613)) (lf 1974511) (lf 7895918111459421437968)) (node (node (lf 12081004676) (lf 1157562553523453978) (lf 12081004676) (lf 12081004676)) (node (lf 8781650092566125265038) (lf 1125991174495322132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025498824769596) (lf 7379454319987958022172))) (node (node (node (lf 110511187435657) (lf 7600878309163263246382) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593337364) (lf 6124949611188743929864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711884953) (lf 8781596019677272358938) (lf 16711884953) (lf 16711884953)) (lf 3522861)) (node (node (lf 14161207443) (lf 9372080998813587701818) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 693631311247785996) (lf 12685107381) (lf 12685107381)) (lf 1826977) (lf 3408249)) (node (node (lf 1286173) (lf 141297310679060) (lf 1286173) (lf 1286173)) (node (lf 179226167279687) (lf 693632410759413774) (lf 179226167279687) (lf 179226167279687)) (lf 8389566517) (lf 6198808653873847435288)) (node (node (lf 11879653543) (lf 141300398063658) (lf 11879653543) (lf 11879653543)) (node (lf 14027399313) (lf 1107994367903711252) (lf 14027399313) (lf 14027399313)) (lf 1056893) (lf 9371765730346996776988))) (node (node (node (lf 5167620109) (lf 9371873826633658515502) (lf 5167620109) (lf 5167620109)) (node (lf 135802505322647) (lf 6125012661583527231496) (lf 135802505322647) (lf 135802505322647)) (node (lf 16846119067) (lf 891803990382493734) (lf 16846119067) (lf 16846119067)) (lf 3522881)) (node (node (lf 1252030385236410391) (lf 725156514947497992) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325103) (lf 76969169731596) (lf 12819325103) (lf 12819325103)) (lf 16644964520) (lf 3359103)) (node (node (lf 17044242358287) (lf 137449758998548) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270277) (lf 78068681359374) (lf 14564270277) (lf 14564270277)) (lf 1684412239320891446) (lf 7526983234382605828120)) (node (node (lf 1342104577880981547) (lf 107762944606258) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 64327135158341) (lf 882787994900447254) (lf 64327135158341) (lf 64327135158341)) (lf 3383707) (lf 9298140883638609985564))) (node (node (node (lf 918828892453707908) (lf 8043618184630142189620) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639129) (lf 639588114242846732) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 135247849472042) (lf 14832803997) (lf 14832803997)) (lf 3195219)) (node (node (lf 963870386419859607) (lf 725162012774154252) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 7748515293456293724172) (lf 1564849) (lf 1564849)) (lf 62129856700463) (lf 5829873768000938803216)) (node (node (lf 270367) (lf 1157562553255018518) (lf 270367) (lf 270367)) (node (lf 1679501) (lf 1098960780235292692) (lf 1679501) (lf 1679501)) (lf 9445854497302812229816) (lf 6198817663272125448220)) (node (node (lf 131403519221927) (lf 1098986069003108385) (lf 131403519221927) (lf 131403519221927)) (node (lf 47834326425623) (lf 9002956946363166375958) (lf 47834326425623) (lf 47834326425623)) (lf 3227927) (lf 7379508364282998194206)))) (node (node (node (node (lf 40133852274697) (lf 8043618178033072422952) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 1157559260625666158) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 1098962979258712090) (lf 5973385241) (lf 5973385241)) (lf 3326247)) (node (node (lf 44531361882121) (lf 9372080996614564446262) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004373065261210) (lf 945832893064839180) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778329) (lf 1126035154961088554) (lf 778329) (lf 778329)) (lf 3285391)) (node (node (lf 87421711769747) (lf 1157509776159227918) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747322053) (lf 78068144308238) (lf 117111747322053) (lf 117111747322053)) (lf 2056437) (lf 7379508356586416799760)) (node (node (lf 161631833489447) (lf 141298384650278) (lf 161631833489447) (lf 161631833489447)) (node (lf 7583965261) (lf 115454224187412) (lf 7583965261) (lf 7583965261)) (lf 9445872513900345000124) (lf 9297933718055750565916))) (node (node (node (lf 900812294115631236) (lf 9150404811357684154414) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134153036562613) (lf 7748263089678137262088) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072694811) (lf 9003083049351756234778) (lf 67626072694811) (lf 67626072694811)) (lf 3227955)) (node (node (lf 46731190542357) (lf 9372026966613175435342) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 7748326142271943819276) (lf 12685058205) (lf 12685058205)) (lf 1810593) (lf 3506553)) (node (node (lf 33537051025421) (lf 10804871188) (lf 33537051025421) (lf 33537051025421)) (node (lf 13826064583) (lf 9002704740385986658318) (lf 13826064583) (lf 13826064583)) (lf 139104933028053) (lf 6862891440528599253016)) (node (node (lf 97318121824393) (lf 115454224187425) (lf 97318121824393) (lf 97318121824393)) (node (lf 1522266157846528083) (lf 1126035154961088532) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105597) (lf 8855274910680699322396))) (node (node (node (lf 9887797121271134814221) (lf 9150548926545760272430) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1107989974287310998) (lf 9076545756577952743432) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369947) (lf 7748515307749944885286) (lf 8389369947) (lf 8389369947)) (lf 3342661)) (node (node (lf 87421443301523) (lf 74769609531400) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 1071933684510441484) (lf 12819226783) (lf 12819226783)) (lf 16980517069) (lf 3473791)) (node (node (lf 86441664369572614550798350) (lf 141297310842902) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14631420108) (lf 1071934784022069262) (lf 14631420108) (lf 14631420108)) (lf 136905775308983) (lf 9371657641756916432920)) (node (node (lf 11879686285) (lf 141301337702450) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400632852) (lf 1098960780235456534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301) (lf 7379454321087469649950))) (node (node (node (lf 43432789811215) (lf 8043618185729653817398) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 639588115719241740) (lf 16711622837) (lf 16711622837)) (node (lf 6376087639) (lf 1071964470836232234) (lf 6376087639) (lf 6376087639)) (lf 3342675)) (node (node (lf 31337759301653) (lf 76968632786956) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548465) (lf 9224254819355742208012) (lf 1548465) (lf 1548465)) (lf 1648386740299874350) (lf 7379400270195359711248)) (node (node (lf 1319071) (lf 141297579343898) (lf 1319071) (lf 1319071)) (node (lf 61028197523471) (lf 84665214124052) (lf 61028197523471) (lf 61028197523471)) (lf 68727731871803) (lf 6862900449926877265948)) (node (node (lf 855780697969049742) (lf 1126007669787672644) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804250415303) (lf 9076870023447705403414) (lf 135804250415303) (lf 135804250415303)) (lf 3408153) (lf 7527109338470707314718)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618180232095678508) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1378133375436881971) (lf 1157560360539963508) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564384981) (lf 1071941381091901466) (lf 14564384981) (lf 14564384981)) (lf 3506473)) (node (node (lf 79724190736521) (lf 9298077849736501100602) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124077) (lf 675616912738271244) (lf 4094124077) (lf 4094124077)) (node (lf 761889) (lf 1107994367903711282) (lf 761889) (lf 761889)) (lf 3457393)) (node (node (lf 120407060603027) (lf 141296773971982) (lf 120407060603027) (lf 120407060603027)) (node (lf 954875284611965060) (lf 6124994650483552600078) (lf 954875284611965060) (lf 954875284611965060)) (lf 2056403) (lf 9371783738148436525072)) (node (node (lf 11678318759) (lf 1157559255793827878) (lf 11678318759) (lf 11678318759)) (node (lf 7583965201) (lf 137447141097492) (lf 7583965201) (lf 7583965201)) (lf 115457138711704186634616894) (lf 9371729701549977747484))) (node (node (node (lf 221197) (lf 8043618181331607306286) (lf 221197) (lf 221197)) (node (lf 65424633258007) (lf 9224002615577585745928) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696388745191374874) (lf 91262820892710) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3391797)) (node (node (lf 1243039678521868309) (lf 9372026971011221946454) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091037) (lf 9224065668171392303116) (lf 16980091037) (lf 16980091037)) (lf 1712289) (lf 3244411)) (node (node (lf 85837127663781805736280076) (lf 141300532297748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 747675606824828942) (lf 48933166964805) (lf 48933166964805)) (lf 1135043461982617780) (lf 8043483061248158040088)) (node (node (lf 1450153) (lf 141303216980010) (lf 1450153) (lf 1450153)) (node (lf 120410953392339) (lf 747680004871340054) (lf 120410953392339) (lf 120410953392339)) (lf 3285391) (lf 7527172387765978988572))) (node (node (node (lf 112711552868493) (lf 9371927869829187059758) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 891787497708011528) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 9224263840848648126502) (lf 6241755165) (lf 6241755165)) (lf 3293511)) (node (node (lf 118208171548823) (lf 1071945231127920648) (lf 118208171548823) (lf 118208171548823)) (node (lf 516129) (lf 882782497342373900) (lf 516129) (lf 516129)) (lf 16913400012) (lf 6420151563962208682000)) (node (node (lf 122606218076311) (lf 1157533965952270358) (lf 122606218076311) (lf 122606218076311)) (node (lf 1786062) (lf 1071934784022134798) (lf 1786062) (lf 1786062)) (lf 1144050661371592886) (lf 9371765728147973521432)) (node (node (lf 1417357) (lf 137449758998578) (lf 1417357) (lf 1417357)) (node (lf 134704738771141) (lf 1098960780235522070) (lf 134704738771141) (lf 134704738771141)) (lf 3490065) (lf 7527046288075924013086))) (node (node (node (lf 96217938927759) (lf 7896134305132256542774) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624059232307) (lf 7748272099076415275020) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376054815) (lf 945864778902454314) (lf 6376054815) (lf 6376054815)) (lf 3359067)) (node (node (lf 828750302635278472) (lf 891801246301208588) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515681) (lf 9076689873965052117004) (lf 1515681) (lf 1515681)) (lf 139654084813006) (lf 6346391609265000529936)) (node (node (lf 12148121769) (lf 1157533966220705818) (lf 12148121769) (lf 12148121769)) (node (lf 14966972615) (lf 1098962979258581012) (lf 14966972615) (lf 14966972615)) (lf 1702429936633724986) (lf 7822131141761518780444)) (node (node (lf 3288719377) (lf 1098987171535028294) (lf 3288719377) (lf 3288719377)) (node (lf 118211661586583) (lf 747682203357724698) (lf 118211661586583) (lf 118211661586583)) (lf 3375389) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 1122437) (lf 9150566932148176764958) (lf 1122437) (lf 1122437)) (node (lf 7583703081) (lf 1098993765584617505) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571270) (lf 9076545766473557393434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440927)) (node (node (lf 113260302041231) (lf 8855401025763917086774) (lf 113260302041231) (lf 113260302041231)) (node (lf 67623924949019) (lf 675616911396077580) (lf 67623924949019) (lf 67623924949019)) (node (lf 17114587355) (lf 1098993765584617514) (lf 17114587355) (lf 17114587355)) (lf 3440993)) (node (node (lf 32437673631771) (lf 1107974028415385612) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 9224317869750525509644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1974385) (lf 7379409277394614468624)) (node (node (lf 12081004712) (lf 1107974029354909722) (lf 12081004712) (lf 12081004712)) (node (lf 16040714383) (lf 891803990382395412) (lf 16040714383) (lf 16040714383)) (lf 14020102025499227619388) (lf 9297870667660967264284))) (node (node (node (lf 92919001325701) (lf 8855247898978539700270) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579221) (lf 630578715964833800) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368537) (lf 9002902905366661087258) (lf 14564368537) (lf 14564368537)) (lf 3326251)) (node (node (lf 7674638256168252850312) (lf 9298140900131284402234) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 9076473701182937939980) (lf 4094009373) (lf 4094009373)) (node (lf 1827033) (lf 9224480031222948347974) (lf 1827033) (lf 1827033)) (lf 3252619)) (node (node (lf 981886983952629915) (lf 945844441963970574) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 47834058006599) (lf 9002686725987477143566) (lf 47834058006599) (lf 47834058006599)) (lf 68727597867061) (lf 9372026932528314974224)) (node (node (lf 31338833174537) (lf 17247387690) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432137) (lf 137447141163028) (lf 14027432137) (lf 14027432137)) (lf 9445881518900173848766) (lf 6863008536317934354460))) (node (node (node (lf 1155085) (lf 7822347324439237607470) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 74769609424904) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070875) (lf 1107976775717437478) (lf 14967070875) (lf 14967070875)) (lf 3440961)) (node (node (lf 30238650343447) (lf 9372063014101892137072) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 7748380185467472363532) (lf 8523341871) (lf 8523341871)) (lf 16712081577) (lf 3441021)) (node (node (lf 990895282853224602) (lf 134148203487252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 110514274869385) (lf 9002758783581515202574) (lf 110514274869385) (lf 110514274869385)) (lf 69826975031351) (lf 6420178589958019465240)) (node (node (lf 3154485291) (lf 141303753916458) (lf 3154485291) (lf 3154485291)) (node (lf 981902380739747986) (lf 9076545764274534137878) (lf 981902380739747986) (lf 981902380739747986)) (lf 3482023) (lf 9371909845535072895004))) (node (node (node (lf 918820095555379332) (lf 9372080992216517935150) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639513) (lf 1125974681820938248) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 115454224252970) (lf 16980353243) (lf 16980353243)) (lf 3408207)) (node (node (lf 819742003801809042) (lf 725157614727577612) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96718788214909369626001440) (lf 1107962482066341900) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1957999) (lf 7895891089861657165840)) (node (node (lf 8191210140627843104910) (lf 1107974029086474262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679557) (lf 82466727706644) (lf 1679557) (lf 1679557)) (lf 16712130805) (lf 9372026936926361485336)) (node (node (lf 61026049777679) (lf 945863684692525124) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716100) (lf 9076689879462610255894) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3293461) (lf 7527055295275178770462)))) (node (node (node (node (lf 1613957) (lf 9372080983420424912926) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 1157560358258262098) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 891797393312661530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211559)) (node (node (lf 9346855575561) (lf 9372026953419035902006) (lf 9346855575561) (lf 9346855575561)) (node (lf 104466222637210) (lf 76969169551372) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587343) (lf 1108016358136594474) (lf 17114587343) (lf 17114587343)) (lf 3539297)) (node (node (lf 6107160603) (lf 141296773791758) (lf 6107160603) (lf 6107160603)) (node (lf 5704851525) (lf 675618010907705358) (lf 5704851525) (lf 5704851525)) (lf 1974481) (lf 8043492064049366286352)) (node (node (lf 1368103) (lf 91262283989025) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 3355787284) (lf 5436465225) (lf 5436465225)) (lf 16980599029) (lf 8043537106642709839900))) (node (node (node (lf 110512261177481) (lf 7822239238048180518958) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136852) (lf 630578717441228808) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1794139) (lf 9002956948562189631514) (lf 1794139) (lf 1794139)) (lf 3506479)) (node (node (lf 14161240211) (lf 9372026963314640552008) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 693631311784656908) (lf 12685107373) (lf 12685107373)) (lf 1810649) (lf 3424633)) (node (node (lf 15944730714125) (lf 88521021014036) (lf 15944730714125) (lf 15944730714125)) (node (lf 179226167328839) (lf 693632411296284686) (lf 179226167328839) (lf 179226167328839)) (lf 68727329169461) (lf 6346382606463792283672)) (node (node (lf 12416524455) (lf 108856349114401) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 1108016358136594452) (lf 16174948497) (lf 16174948497)) (lf 1056889) (lf 7527109337371195686940))) (node (node (node (lf 24740957921293) (lf 8043735274921919152174) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 693629112224530440) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1098969576328544294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 1252047977422454807) (lf 1157502079175065608) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292335) (lf 882782497342308364) (lf 12819292335) (lf 12819292335)) (lf 16107765928) (lf 3383707)) (node (node (lf 52228882915351) (lf 1157516373765963798) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490495625) (lf 882783596853936142) (lf 13490495625) (lf 13490495625)) (lf 1684415537855774774) (lf 7822131139562495524888)) (node (node (lf 1417261) (lf 141300398063666) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 891795194289405974) (lf 46734814781461) (lf 46734814781461)) (lf 3178761) (lf 9371927859933582409756))) (node (node (node (lf 1171471) (lf 7822320306140008218676) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 5534662810227242549260) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 137447141163050) (lf 16980353229) (lf 16980353229)) (lf 3227987)) (node (node (lf 963870386419851410) (lf 1157507577001721868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564833) (lf 8781532961585907662860) (lf 1564833) (lf 1564833)) (lf 69826438094895) (lf 6198808649475800924176)) (node (node (lf 270365) (lf 84665214181402) (lf 270365) (lf 270365)) (node (lf 114912724033677) (lf 1107967979624251412) (lf 114912724033677) (lf 114912724033677)) (lf 2056315) (lf 6346391615862070296604)) (node (node (lf 105015105872015) (lf 1157559257807093828) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 9076743922658138800150) (lf 65426781003799) (lf 65426781003799)) (lf 3277079) (lf 8043591150937750011934)))) (node (node (node (node (lf 40134926082057) (lf 7822320299542938452008) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 1157560360137310318) (lf 11879653521) (lf 11879653521)) (node (lf 8120901705) (lf 1107970178647670810) (lf 8120901705) (lf 8120901705)) (lf 3375401)) (node (node (lf 82209907429036952849072140) (lf 7822320309438543102010) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451571470490) (lf 1098955282677137420) (lf 137451571470490) (lf 137451571470490)) (node (lf 778321) (lf 945864778902454322) (lf 778321) (lf 778321)) (lf 3342703)) (node (node (lf 102815008792731) (lf 1157516373229092878) (lf 102815008792731) (lf 102815008792731)) (node (lf 112713432342661) (lf 1071934784021889038) (lf 112713432342661) (lf 112713432342661)) (lf 2007251) (lf 7379517363785671557136)) (node (node (lf 161631833538599) (lf 1157532867514368038) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436448785) (lf 130849266024468) (lf 5436448785) (lf 5436448785)) (lf 2089087) (lf 6862972507520915324956))) (node (node (node (lf 900812294652502148) (lf 9297978763947629002798) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 8781280757807751200776) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625000986) (lf 9076870025646728658970) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277107)) (node (node (lf 46732801155093) (lf 9372081009808703979598) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 8781343810401557757964) (lf 16980091061) (lf 16980091061)) (lf 2105561) (lf 3539321)) (node (node (lf 51129237069837) (lf 8657387540) (lf 51129237069837) (lf 51129237069837)) (node (lf 14362935495) (lf 9076491716680959082510) (lf 14362935495) (lf 14362935495)) (lf 139104933028021) (lf 7379400274593406222360)) (node (node (lf 11879653543) (lf 115459526115370) (lf 11879653543) (lf 11879653543)) (node (lf 185823237144659) (lf 693636808805924886) (lf 185823237144659) (lf 185823237144659)) (lf 2105593) (lf 9150422815860589019164))) (node (node (node (lf 112709673787525) (lf 9371909855430677545006) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107986675685179542) (lf 9224119709167897591816) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869853) (lf 9076680881059448520742) (lf 6241869853) (lf 6241869853)) (lf 3162439)) (node (node (lf 100615582834835) (lf 88519813185544) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325167) (lf 1098955282677317644) (lf 17114325167) (lf 17114325167)) (lf 16980517037) (lf 5756068777307456864272)) (node (node (lf 86441664369572614550765582) (lf 141297310908438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14631420108) (lf 1098956382188945422) (lf 14631420108) (lf 14631420108)) (lf 17114783959) (lf 7379454317788934766616)) (node (node (lf 1450157) (lf 134151224066098) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400518164) (lf 1107967979624415254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244303) (lf 8043537107742221467678))) (node (node (node (lf 3154370575) (lf 9297996782744185028662) (lf 3154370575) (lf 3154370575)) (node (lf 12416524441) (lf 639588116256112652) (lf 12416524441) (lf 12416524441)) (node (lf 6376087631) (lf 1098986069003108394) (lf 6376087631) (lf 6376087631)) (lf 3391829)) (node (node (lf 84628054252200188107210772) (lf 88520081621004) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548449) (lf 7748524300655548481548) (lf 1548449) (lf 1548449)) (lf 140203907735759) (lf 7600761199080276983824)) (node (node (lf 1319069) (lf 882794047985975322) (lf 1319069) (lf 1319069)) (node (lf 12322920488879407095822) (lf 84665750994964) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 69827243499579) (lf 7379409283991684235292)) (node (node (lf 1071961176731410598) (lf 1157562556342026308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119311441649815) (lf 9076897045045469675542) (lf 119311441649815) (lf 119311441649815)) (lf 3424537) (lf 7822257243650597011486)))) (node (node (node (node (lf 9740205152083657228297) (lf 9298140892434703007788) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 168228903354419) (lf 1126034058066739316) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564384969) (lf 1098962979258777626) (lf 14564384969) (lf 14564384969)) (lf 3522857)) (node (node (lf 97316511015049) (lf 9371873833230728282170) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124061) (lf 7231799293808627335180) (lf 4094124061) (lf 4094124061)) (node (lf 729121) (lf 1126008766681628722) (lf 729121) (lf 729121)) (lf 3482023)) (node (node (lf 102815008776339) (lf 882783596853862414) (lf 102815008776339) (lf 102815008776339)) (node (lf 112163609419908) (lf 675618012249899022) (lf 112163609419908) (lf 112163609419908)) (lf 137455464251602) (lf 7527172381168909221904)) (node (node (lf 12215189671) (lf 1157560355305472038) (lf 12215189671) (lf 12215189671)) (node (lf 14027448525) (lf 108856349179924) (lf 14027448525) (lf 14027448525)) (lf 115457138711704186097745982) (lf 6862999529118679597084))) (node (node (node (lf 352269) (lf 8855274920576303972398) (lf 352269) (lf 352269)) (node (lf 65424633159703) (lf 6124958618387998687240) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853203) (lf 882796790993469478) (lf 14832853203) (lf 14832853203)) (lf 3522871)) (node (node (lf 10182981059645553180693) (lf 9372062999808240975958) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4228341791) (lf 747674506776330252) (lf 4228341791) (lf 4228341791)) (lf 9445732885817342951584) (lf 3342715)) (node (node (lf 85837127663781805736230924) (lf 115454224113684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 7231871352502177021966) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 9150287705672744402968)) (node (node (lf 12416524425) (lf 134148203560993) (lf 12416524425) (lf 12416524425)) (node (lf 14430150867) (lf 7231871356900223533078) (lf 14430150867) (lf 14430150867)) (lf 3318163) (lf 7822320292945868685340))) (node (node (node (lf 95118293049477) (lf 9150666020136072118318) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639449) (lf 945830694041763848) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 9002956955159259398182) (lf 8389369885) (lf 8389369885)) (lf 3342663)) (node (node (lf 118209782161559) (lf 1098966828892192776) (lf 118209782161559) (lf 118209782161559)) (node (lf 499745) (lf 891789696731332620) (lf 499745) (lf 499745)) (lf 16913399980) (lf 6715299469142098378768)) (node (node (lf 105014032031887) (lf 1157540563022135318) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679437) (lf 7748524301755060109326) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 8043618169236979400728)) (node (node (lf 1433647) (lf 141304022384690) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 1107967979624480790) (lf 134705007206597) (lf 134705007206597)) (lf 3522833) (lf 7822194193255813709854))) (node (node (node (lf 113810124972175) (lf 9150512902146787754038) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232283) (lf 8781289767206029213708) (lf 67624059232283) (lf 67624059232283)) (node (lf 6375989279) (lf 1071965570347876394) (lf 6375989279) (lf 6375989279)) (lf 3490139)) (node (node (lf 972878685320454294) (lf 945844441829752844) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105529) (lf 9224263826554996965388) (lf 2105529) (lf 2105529)) (lf 139654084812974) (lf 6420178585559972954128)) (node (node (lf 11611218053) (lf 945844442769276954) (lf 11611218053) (lf 11611218053)) (node (lf 16040714439) (lf 1107970178647539732) (lf 16040714439) (lf 16040714439)) (lf 16846119099) (lf 7895918118056491204636)) (node (node (lf 7583703087) (lf 1157559257941311558) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164759) (lf 747682203894595610) (lf 135804116164759) (lf 135804116164759)) (lf 3391773) (lf 9297996769550045495326))))))
set_option maxRecDepth 524288 in
private def p19764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc25d8ce90a0518fe45e80cb040d09066978d33018a16e42d985b5119216dc46385a901aa34c406c80d7015a02ac40687d1117a081c2ae84110a8a09741618989141e276c084810710fe22ac2b08d050d6e09042e5863e9a67000c25b830505fe00140814d3189660c1417c8d2f0156051a697c30505fe12dc07f4d2d8d6a34ae34685f893d726b44f581e3132d0a9629382a49a53068c2694a0193b2267417f82f112ca09445004d278b7216d426f4d258a9e18cc352c6bb0d49348e0d8818a9a430edc667821e9a3f0bfc178851304a534763088cbd043d346e0e1818a9a331da42a287649a2f16dc2da85b3119615144604d15894615946718686997f276c65f899e9a2716e42db84d2940308e410346298b6e16d425b84b30a7a145c1f142a984060aa40e9850b140218a22e2c2e70c8e171435785649a2316a4687c6ad0ac9341e25d8305060600bc0544cb58b7216dc0d984cc942b094c449c23b040d223e2ff86c50be9171e2e3869c910b106c38c48698b7216dc266803109951e9605b80b50f49204e00580028c3f172c30f47ad801e0c8a328c6510cad1d762b2852107cd0b86104839d0135081e2d985b7112616e42da84b70966137410382e10826105c442887b062a0f8a1ccc209073a142a152c2a50b190b8610385b90b6a137426f85b309660c1417c886905c21eb4031814a85c316cc2db88930b72223c2da88950b5212dc18282ff08be0aac2c687190d860b8413282670b86204c3ae86990206142c018839910f521a62d985b7112616d444a84b7096614842928a148e330aac22f85650b1a126e35683c18d8a1b0a103c5b90b6a137426f85b30b6e224c44788950b5212cc18282f910d2204c13282071a1e0f042b286ad0d5e170c2e286c30d36142c24d839d0b1a1c64155805d1a0d0f062d985b7112612dc18282ff0822104c20b841b1112221443d875d078232d2687c5b50b6616dc44985231129194e341865290d316e42da84df0b6616dc449889505f20bc428b851d02fa21a42938d0b1a1d17ee2e585fa9a1f0a4443c4d0d821615d44c64d0b9442270c14289d89a1312cc18282f90295341e0a587ac9a0b0be417884070525340e2dc85b509b924ae0ac81248c1b18342e7c6b90b9d185630a892b065934061fe83388f2b02bc00147918f220a8414e87948f231e4415487b899ef0e9c67b4ce9895616cc6744cff85e212ac0b3411b8236000a67ec177028d33ee15a8177023a051a67cc17705620b2c1834cf7862a0d4267ac42507c933ce1d0848519da12fc1a98cf1884a0c8a677c51904a933b62318465064533ae32282e699d313fc1c64ce7850a088a672c5cb0d1d33260cc82508bd733242f54ce38b8a1aba345c17708e2018c0a446778d8a19da2e4c5c90d16128a366c6cf0d99338635d85ea8c7b1b1431e4cdf845e0b9c31e86c50c8926960bc8101096e0c1a07ec17901f905860ba81609327269c4d28306932326444c9830699bb0b2c1474cd58776331e66a85ea927324d449c8306820305e408045d78d4e175a657c2e70d3a1a7c3244a018d8a1a6235ec66f0bdf1a9c35e45bd8bde16f4308819493a31a542f7491d83c6079c48e49b3896612ac18282f10242113c05681648cbb12ec182830300ba0292313c6830cb917062e0862692fb170430a492b8b82197a203c519080d16ee6638196880f101c2dc85b30b7613f2307c23b198628722dfc5b90b6e132c266833b03460cac0c9865d0d06184a2ddc37313a2101c1c3837f0b7616fc4c48041125516fe2dc85b70b6608ec27f81df032e184c2df865d195e0caa2ddc5b90b6e28044be823b1366287431985bb099a183c44849b3850626ca659ccd7065d27464e8851d13a927464ed840719ba32cc21789d099bb16e42d984fc93a30dcc1bf89d119b70fac66cc32f0776335e32c8cd58d7619b2659c5b50b6632ca203c5b50b66101c659c6710b01287611d8222942b0f944424407940a101c28a89d90982273a502c5b90b6a334a4ffc00d06d20c8a4fdc5b90b6a0da426e488d8ca219aa2f0c6b90bc1221e11d83eb19a121fe293852510fb088466783b88ce71a0c339467185f20bc414746378d2a19c2203c449031e16e42db85b50b660bfc17885150a32094c2038a0f140a282c11d863713f621fc43e84cb099a0cec0d181950c1e184c2dd85bf0c66197410f832d0a4e150444a487f8b7216d41a984dc90fb16e42db85b311262234274887e8c6f16e42db84c113d20d142654407831e0bc417f8253085e16e42da8cd50c6e261450a84dd06a6101c6598cd10506270a203ca1d0b7216cc25b84ab080e27fc1f58887111213a443e4cb387d20ce231bccd5031e0bc417f8253085e16e42db86370b7a184465948918346065231bc5b70b6a18dc338821f11220ee266ac23b143a16e42da84c113e2334e1b384dc99a30eec1118ccf8ce61a0c31c4ccd83ce065a665c23b197d332635d8632912314ac2978890998f183c2dd86330445331609780c29987065c65686329983087c31985bb0c1e065265fc23912d132f634a86369977027404445478a8e2192328c6b90ca132e60d18192996f16e42db84ca996b000c0148102996706540d184cc99631aec32c46238d4e188a657c33b099518863108cad8d76183a4b0c96103c62552655c1e3032d32a61cc82070a11) (ReplayFast.packedGroup 6 0xbe418281490b6612ec18182f105b604ec4548295014a33fc38e88010212245403a8073113e024c1bf81f8852b0e041ae413b82760a541438289134d0b6e2da85b30fa61f3c3dd857502760a564e5828313bd055e2da85b30b0104f62e5860a827725cc4c6828512e9038e657850a8193042c083880a812716cc3ce85b50b66219c42e8d0d108902462dc85b309660c1417c80e30122052c3e84091812203142da85b30b722324155845f0b6e231c25b830505fe03240828093002204f445c82db082605bc13380b501f6223c09d413d812603242dc85b3027a230c2258091096e12cc0ab83e303fb00240014157889a03142dc85b3096e0c1417f82f1136603fc40685f70ecd024e06485b90b6604f4461844d0122031418182ff05f20bc44d28767012626cc2fb880c812716e42d9809302ae22e2049c5b30b6e16e4463830305e20be417f8091018a26943b38267083616d446485a90a4a17fc0494157800616cc2dc830305e20be417f8091018a26943b384bb060a038c0548727019204f4461844b02ae22bc6898015119e013c0bf882082af12dc259831907c504f62dc85b3027a11d445e8091018a12dc2558477116a0bc4182847b101a05a41c08409076216d4464845f0192041424b806f00fe1c9c041886303fa055c2e6867d087a15bc21780af025a04a417c829082af024406285b50b6616e446482ab08be05bc18182ff05f20bc42ec85fd013204ec00880f3134a1d9a09ec5b50b6616e4464813d115615d40ab413d827a0be4178829082af032408285b50b6616e446482ab08be16dc46385a905fe0be421d867d0b9a1b042c485210a4e08d4438413d812203142d985b9096e12ac18282ff05e2146428e82550816081c45e80cb05b5032604880c50b7216cc255830505fe0bc40b2880d0192230c08483bd0ece031c103813d19de263209ec5b50b6616e446482f905e215bc2ba813c8193024406285b30b7212dc18282ff05b616cc2dc8157019222e405a893082af16cc2dc82f109560244062830502ca203417c814f020e22ac1c988b9077a1d9c05a81570ade0a521dec091018a34ba1c9c5b30b7202440628305096e0bfc06482db81fe1d9a064c5b30b720bc42558091018a0c140b2880d096e032406388bd040e0ef42ad840a854b0aac22f8589093615820abc5b50b6616e446482ab08be05bc07185b7118e16a425d83050606149420985890d86170c2fa86850946340c1a988b507260e3c39388af0152341c016801110321d9c13280fa82030ef41f140dd8b7216d427240918122170c36185b50b6616e446482ab08be16dc46385a905fe0be4152858d10e2148411a40938b6616e436185b511920aac22f85b7118e16a4292858c812316cc2dc816f01c616dc46385a9097612dc2598305060617d435680910ece106c13380f901ee004405a80a911721c9c00a88af0eba0c546814091896e0c1417f80ff01c616cc2db85b909760c1418180910e4e02a4015802d09a502462d985b70b72231c04988bd0122099406e8818812316cc2dc809110e2024c45e86ad096e0c1417f8103000e0bfc2d985b70b72231c20885a905f2000c31f82350a42158206ec30505fe12dc08185b30b6e16e446384110d0a16d4464845f02de16a40188027115e0e6c251847d101a035400140938b6616e432285b511920aac0b785b7118e16a406e80d901be2034103825d05860b9c2d985b90b6e12dc18282ff0206024c08087270056134a080c5b90b66081440c80270005024e2dc85b3005a00c439382051031024632286050bea16d42d985b911920aac0b780e30b6e231c2d484bb060a0c0c130861b0ece191c24a8411082e22f44578d2f01ba037c406820705860b9c0ab806f014a1c9c04985b90b6612dc17f82db040a024440c81570062203406e8100812716cc2dc85b7118e191c20b88af082222f424a85f50c361d9c13086450c0a16d446482ab02de038c2d488ef01ba037c406820705860b9c0ab82050126206401888ce8c8f16cc2dc85b7118e09842da88c90a4e344231fc5b30b6e16e446380d901ae22f42a282068c3709840b7841b016603da2fbc0c9018e22f4103855b04a916fe34f861a81c732d407144078156000a1c5c6b10bed0a4e32382e6848312cc18282f9022a051a09ec2931155038e2dc85b30b6e231c005838b000602ac09e880d01c2038c10388bd0aba15144c4899f13b6101c6828a23050e22aa09ec5b30b720e2c005800304821d9c2df85210b6e231c133841b0b5204f42ffc5c31a1d04f62da85b30b72232417c838b0016000c05584b3060a051c3e882ab08be09043b385bf0a4202b40b880470b5212ac2ff86c3027a1624084856f089e230a2dfc5b50b6616e446485b7118e12dc259830505fe0be405680ab046a0f940a3887111721e942938948871716cc2dc82410ece0bfc17c838b0c7e16fc11a463f8b7216cc43885bf0b6a16cc2dc88c90b6e231c2938a008b7f16e42d984b709560bfc17885130a2e0964205863e87170e2c2df45038696132a1c5c94f0b7216cc4aa895d122233a443189610716140a674c94f12aa257448885b30b720c0c17881f7071613f24aec5b90b660c0c178806f03c207d443145bf99d20bc418181f703be253c4ae85b90b6616fc1b984fc99d3253c2d985b910c613fc4b04a0f8b72)) (q (ReplayFast.packedGroup 6 0x11764e3830305e20bfc17c8991142a264a18cc5b70b660c6422e85430a8220c222ec5b30b6e0c64103854510ad10f60ac808a88231aec34943c38b6a081c43a857110ed0ef62bb8575005d0e562b8857711390e4e40e8573103d024627784ed01210dd615c813e829712e425782b502950d8610a80a4863320d42a38854862f18840e642db800a0512132c3a708ca12fa120c5b10a11051e1d680a4827f05dc0a540df8556162a046c0df04da023205cc17300a2117409f409982de0a9c027813e811b108c07f402f85b6002c046806f0b6a16cc048830509660be40178011013a000c39480b902e608241ce80990fa617640a3811b048204743678105115a203c4628603057e11ec0aa402f805e0bfc17c85b30b6a12dc13284b307ce22ec2db88cb06c216cc2da830505fe12dc081876b005e099425983e71176002c17c88e1129202d407987d312ca101c0a342db8b6a16cc68487d30173099401785b50b6612dc25982ff05f20f9c45d82db01720c5a16dc5b50b6600bc25b826509660f9c45d85b711960bfc17c836112910996007826500050a5630a819484cb0a5401785b50b6616dc46582ff05f225241328374852b16d42d98305096e0bfc65b834f02061dac13288bb016a0c643e94265805e12dc25983c307c903761a28cb6811f09940d5408d85b616d42d985b70b720c1425d8303011a1ca428180a6811b0b6c047834b011e001c04681c30069023e16d802f0b6a16cc2db88cb096e12cc17f82f9011e011c00580dd11620a544a4834507ce0dd645d83618a560c5e11a8872852b16d42d9804701ba22c418282ff096e040c3b582db005e12cc18c87d3016a22ec1a283e681bb16cc2da830505fe12dc081876b005e16dc4658091002a0d84470829511a1023e2d985b5060a0bfc25b81030ed600bc25982f90296023c3e980b5016622ec43983e701ba013c411817d08e9037618485b50b6616dc4658091119e0d8400988b110360c5406e42db8b6a16cc18284bb096e12cc18182ff05f20c5c053872905b6040c0a5876b0fa6023c05a88bb196e33dc681408f91d62344047890e85c30da403342db8b6a16cc16d87d309760c0c1828317014e1ca44fd82e086c3106c1ce820902e6005404d83430bbe193c33142e18b6616d418282ff096e040c3b5802f097612cc1a883e7116222ec00a80b511a10b6e2da85b305b6000c030805f05c2208a16dc5b50b660b6c45884bb06060c1418b80a70e52000401785b50b660c1425b84b309560bfc17c8103028e1dac20380af023a00541f28409118a236c45d83b311810b6e18b84b709760d4400683190b6616d41818305014e1ca425984ab05fe0be4178810311a2243c49e81470ed6004c16d8407103625140b4892d141e203c0638cc911290c6601785b50b660c1425b84b305fe0be408181470ed6000c0578cf5046a22ec05b8872862f16cc2da83170386206a18bc1a308e90b862da85b9039e139216dc5b50b6612ec25584e706ea0e3445b4295805e16d42d984b709660c241e983e71175097634685dc812f08241ce8096805f14842da85b30b6e232c2dc85a9196e00bc12e876b04ce106c2b286af0d621a6c14a8d0709990a5604885b50b6616a41cc872884bb21a412e402f84ba16d42d9802f10d21daa017c04704ba004429085b50b6616dc46580910b5205c4133841b0aca1abc35885db005e0b84394402f8b6e097465b85b9005e133212ec5210b6a16cc2db88cb0b520c1425d84b705fe040c3b58cb704ba0314269829506a2032c00585b30b6a1dac18284b709660be420381470fa602d445d83e3015a000a14ac5b50b6616dc465830505fe12dc081876b0836099c29085a90aca1ad434685f902e2097406280f9196e1ab43628665097612cc18182f906120b6c14a831511660c5c0a580a90fa61ca430d801310e6206c06ec17d01b90c5e04883950b6a16cc18284b305f2011c20381470fa611741b042958b6a16cc2d48521060a0bfc25b81030ed616dc465825d018a134c25982f9117602d43e9814701560a5216dc31706321eb212eccb70b6a16cc2db88cb0a420c1417f84b702061dac13385a90836159435786b10d360b6c1a2847504ba0cc445b8091072218a42da85b30b5205f441182030a1509762d985b5060a0bfc25b810304ba1daa16dc5b50b660c1417f84b702061dac28b84b70956102412ec5130b6a16cc17f82f104aa097444a4295801e000a065c0cb1a4d09762da85b31a2e0b6c46040cb852a14842db85b50b6616a425b84b309560c1417f82f902960e4c00180ab015e0ef407f80cb0e861da43b5845f0556163436185c30d5a11dc103851304ba102c3b2843d0822158223bc2ff052a0e4c00180ab0b950ef614a8393000602bc05582ff05e217344ab84b7095608dc289840b1996253c0cf817d1a060ef431440cb85f20a541c98003015602bc2598305029614842db85b50b6616a425b84ab0bea081c28980cb0816230445f84770f8d17d617f85cb85e2172a2e6c2070b97144c12a44d382e2099c20d80f71a5a159224dc68d0c0111de133888488eb16e42db84cc887b16dc2d98d18877b16dc2da853d062a0cda1c9c183001e18a216dc0cb12d10a563388294819303243e787bb02221e22064c0c9100204244544295896612ac14a85150a2e113a14ac5150966) (ReplayFast.packedGroup 6 0x20d42928836819702442da85b909ba20ac17f82f1019608dc68f886704a6146c19c82a5140a265c4e789e913de0d4c42d83bd0b75032e048882b0196081c2028157054b03744fb4207905602442db85b30632157409d415790ba02444158599027703744f840cb812221742da85b909ba20ac2db85b30196146c289855d0276081c2a182a510c2217c0ab8367139d0a962a185b90b6e16d427482a510c6212a152c4e90b6e15c4291885906a62122103c9d912ca08e44ce41578ae221a44af8239133104ee2dc85b7106613a4431882c819716e42db85b5096e12ac23b8835106e032c2cc831908160efc28b88550125032e23b8a2313b615044cf4093910613ac417409181960c242dc85b509be137441585b3096e12cc17c82f106da20fc048856f0a3a0f8404983530702160432e828f020a04fc09d885310a21e6c427871308ae208423c8645087504ee09d8a0b079e252209dc3cd07a6250a049c0910a3a20fc065885d012615fc1ae409389660c2425b83e1040e055c2268093027620e2049c093079a26e44ea82831301081e2dc85b310a6214427488468127270c4ec82831309024641f85b50b7213741b680cb0612217426f882b104616cc25b84b305f20bc4148847502fa215c0bf82070a7e146c1f080930672156c20281a10b96024409d8d0b054a00bc2938828854b16e42da84e910c214b4413413b8b7216cc22e884481270be417882910b6e16d41a980031a120c140938093027620f4412883b108621043cb82610a56104c2b882a4840f147c1038337078a000a103ccb505f20bc414882ff04a60f0c1a9833100060c640568a2308ee081a1e1c2f905e20a442e183c2907f16d42dc84dd06da2174415847510ae32d441f48678ab6219c1fe851e90af0e040448d07066920fe18182ff05f20bc448e885713211176274883e819716d42dc84dd06da144c28a885d1056032c486803f1395032e22e803f12121664065445d938e166465a845c90bb16e42da84dd10460db4481803f1379216e2db85b50b66217442c885b10d315cc43f486785fe0bc412a48638662132a42bc1e503c6245a42ac525144121360d8819c812302442dc85b70b66217c274886490630db41ac482b940a16e42db84bb096e132c26681c306a1208e2dc85b309fd2086104839d0d42142a40fc00f063d09de01882770205206e4908923097d20660458087101f083c05445db8bb6087a406c0d101e200da405c1b30e4e067c0c5826910030b3c12a47d381de039c21181028c83191432047d1847a088a345c1cf0d151f3e159820b060d1f1e112879c8f772a541e98b028f4b240447f83068f3b08ec10f476b884e03fa3b4c22503151d9e26986108ecb338c2b2475d87de08fc069472987d60cb2393c1b303391c761f483b68e330fa419b46cf800a000a34fc34f0d3d1b1616781f884b709bc2b6425784b60bac12b46c386760c7a35dc00d063d1ae60dc8243033d1ac665e82228d5f0f441db46a9868a0cd2353c637076d1a7e00483208d3b08fc0cb469599c2034a304c60905cd1a4e1a283368d230034190831f083a11ac25f468f87821a62346c33b07920c82345c1a303111a260d1819e8d0f06c40c24685863e0c8c19d83c90d070cb4340ccd7076d19fe11881af031519f610f80b7076d19e623982bd027d19c60f68665835a0672331c1f3033919861e8822b1a4119660d180368c9f06d40ce464d801e0632325c5db065917ae10f85eb01a10a962d682a48c9316b438c42a98b5a0aa206fc5ad01bd191e1358cc88acb16bc2b245638b5e158a2cec5ab0b39167e2d5859e8ac316bc2b045878b5a161a04dc1730135142e2d8850a81f705c407d40f782e203da07cc17101f116262d685888b1b16b42c645858b5a16122c5c5ad0b1518b6327862c8c8b1a3433f46438d1a1982304c68d0c1118ee321863a8be7190c2f945f18d0617c22f3c6830bcd18ae34f862a89871ac4261463f8d6219e2317c6c50cc918a6367867c8bab1a9c2ea45d18d761742230c6b908c1130e34884c289471a3c25146218d0e128a30dc68509451186340846085cf192c17343758c920b9a0aac16d02a90b6e0bb82da80bf017c1ba436182f60d820a3c17b028d0b8600682e08c33003c190409782e6025a1ccc5b1073118560038d22815305ec05440a782f6029a052c17b014905160bb8144828705dc0a1414982ee05220b4c17502d105960ba81648c1716c4654410382f2040a07fc17901fd169e2d985a68adb16dc2b6416382ea058a0b3c17502cd16962d985a48b4716cc2d145a18b6616822cac5b50b2902360bc808c8c0b11a467d460385721a2a300c6b10c3117fe17384a319ca19322fec2e70c9e19322fcc159010d17de04e80688beb0e7425186890d3e1a741cc45df83be10f22eec0e70ab603a22edccb10c65176621a83b88b9b0fc419745cb8b6a16cc41c884d109620b42b985438a8626822e1c44b06b916a629288528a8f196435d863314391516197854d0cb6134e34a86a8878704ec2694305860a12ac1788167015605a2103c3c3077a16d410383c30ae6222a2a1c9df047225b22a0c5730b7507a60f486090d1a18ba23bc477129e32fc11e89948a1302ac0ac80ee8a0702ac0ac812a89a716e42db85b310722114420883f1056150c2748a1688ef32fc11d823f12ad))) (q (q (ReplayFast.packedGroup 6 0x1ac41948387003a12f466c817b02ea0c04177817907d20fb41f588ed120e0214076824f03ed12f601e803f097a101c4b844bd80960f9c1b98075085e01ce66c83ed0c1900763588325097212f40038351003a1c5401f807313551c5647d833f11991b8e1f48cd880971b8c19480c700951b8e1f383530d6305ec0bb800b00cd1a2618082ef03f1012e4d8803f11f90076025801c8c1b23b401f895287cf20c41f343ff87de33421f3c17b02ea021c194c3290076010c47b432991ce00fc48d425987d60fb44b3421d897212b425e84b51036010c4d5419187da08e4330404b82f605dc025871f00921ef2063c17b02ea0e040434075818e01d40c88045007e087417e82f706020bbc3d2844b11e1087625c817b02ee12f4170836d00ce209c0028351003a08744bb844b13cd087610e844b13f20cfc46c421d92f60cfc4694191936e112c4b8803d11ee04060bd87d8818f01040218971089626da03ac9271236112c022891280e70cfc46b401d80160072038c38b0525013624082c902a900760bd817502ee01c400e87070eee01d43ea88e9016606043f6401d91d201c400784b902f605dc25a804d0dea007405a80b30e421c541f385390b690136039801d009a0642039c0730b662332039c8e900e601c4000817502f203cc47680e907d20402039c65b197a01c44748007119a0134039825911f202cc10e407582f605e40d1801300722332038c17b02ea05dc0bc86e30e6e1d2c00e807311f21d6412c83ff049e23b403883e9066e23f4194832b02f605d41b98075010e239a038c0d100e22744473865b018d0ffe0bc81770e6e05d43a5825900e61d6447c8763085e000417e82ef04aa03a41f48cd111fe0ff447e832d06531ac432d4259800205d40bb827b020e048c4784073803a08dc344800102f205d411b80e711da01cc0d9801c820301c447380c782f605d4043837306520e0447e407382ea05e43ea80c70ead0076474817b02f2007401c88cd11e6003c47d84b905fa12d417780730e2e0ffc080825909a2159c306410187fe1d8c00e817b02f200e446688f3001e01cc38b88fb00020bf40ba82ef01d204043b083cf11fe146c1294101897212d4080476382f205d43a5800102ee04943b1810911e10ffe00e817b02f200e446688f3001e01cc38b8001097205d425a80b501e623b407483e907fe004c40b829507c60ff447e43ff89720bf40bd84b505de1c841f183ff04a51c5e0bd817910221d64009871680e700040ba817900e518361f3890507a61d8200ec8f3000205d40bc88e9003a01ce11b80e711da08e447c401d834605ec0ba81790f1a1b8c3a5801d03be01cc04288e6803b00740c8c0071199007600e860d03211e360d1800f000212e40ba84b502f202d405980070302233443780f307c623b407483e907fa0a5447e404d801e000425c817b02ea05dc25a81790dea1cdc009878d009a077c3cc8237033223cc0c0819111d21e8430980f3016e189c47687bf01d20f8c1f483fd065a23f23ccc17902ee1cdc0ba87770002039c3d480c711d901360bb81750eee05ec37a80850f3201cc473404b82f605dc025804d0de902061d2808084e309c4134819e9067002c0ee818c905f056428180ab105b048c310c469027d14c626682750a6208d2207c2690315103620784a7081911661cb84590c4120ae24981689053109420e833683b3076c0eb829883ab07540ec8298904f0e041ac4825870e0d62411c249034120861f683b68fb3002c1b681dd00d11f3e0d880070e4e062c0f287b9833e0b3c134802e8f3706cc137819e8103083c04080a48f2f123c3b7c2d30b451da65de80ab17fd1c4e19a83390b73120c2dc46bb88e204fa0dfc007037e062a348c00703621972345c1f303411a1e23583068cbb0624159818a8bef06cc0cf45cb800e1a1a2e0c48f0b4916e620f8264891b0b44072848d02d116de24884930a0916d60d984d08b6705ec0bc8007036200ca237c4df09c20adc23785948b53034c197857f8be6197a2b0c48b060d156e04e800505fe019c15c8cfc8a93036c07f452784c2149c2b04203840609022a1c36706b115062168279020513a610c80a8897f10b407f44bb800a04fa1b8c3710d7512de2868500896701b40338215014d06e60dc84ab848a067a017c02f0f9d128e017869084cb00bc1324477805e33ca23ac02f19f10c1e01784be853300bc1834297852e0ba414c445d885e0f861b9835c86070c0c40443c582121ee21e1c68b03990efe2e081cc877b1f04401810711350c663b787e302161f62182c00f03110c0e45381070f990bfe00285f685f3112c1ad42f186d20d62152c5190815079600381e4827b04f425142078b3215220f2c1b10311055e31181cc8277068c3b440cb839e0732017c82b005e0c0c17880cb0b7216cc1bf84fc81bb09540cf40cb996a07da049c0e102c902461e0861a805f20ac06e882b01260674017809110ba16e42da84dd097612dc25984ab06da215c40d81e51359024e0178091104628144f5402f996a02442db85b3096e12cc049802f10ca032c28d8513140a055a065c091105604ec049809110560374065415793de0f842d440cb932e0bfc17882531126273a049c09110ba16e42db85b5096e12cc17f82f10196145428e851904a628144cb89cf13e20f844f7823b0126) (ReplayFast.packedGroup 6 0x5ac0bb86f30eea053c23d80c90b5600e429a85370f621e7c228841504be02dc04ac94d086a0f540a6867b0cee23a42fd861b012a03ea01cc17502ee1dd4164847b02f61bcc3d28179078a1d8422a85850d821b2436685c70b3a167c29f84e707321ed426384c505521e2a00ac5150a42049c0bd817502ee05e408581110dda1cac0a780c90aee11e416080150f0e0a842c386c10d921b342e3859d0b3e14fc27383990f06131c26282a90ed900560ba817902ee1cac29a85370efa1dcc05b894c8027013c28a8127095a05ec0ba817705de00543bb8013002e16c404c85a301920b0409a86f904120e6401c86a30d320f0409782a10536026c3e641358b62049c3bb852102f605d40b58107053e1c3c10483990d461a642fe83c104be1fbc29b80df0f1a1632097c52102d605dc2c385fd0f9a097c04dc5370f4500e60ba8177024e14540a780c90f020afc3bb852102d609fc3b182870a6a14dc3e187a304be02dc675863d0459004e00a804f0a2a159c009401782ea05dc3e481071009004e0ba8177024e12b417785a301921ddc0bd81790a1a131c26280390136081400980170e45026e0ba81770f1e041c3eb4015809e1454093817502ee053c06480151146159c161401582ea1fe40bb8127009e14540a780c9090216ac097817b0e3605e43af87b302d608241ce83990d421a8c12e8135102a132444c80150832026c09b85c8826b004c131809b026a17f2161c17b0e3605e43af850d098e131440a82a98072004c102c8e511c6166446e414f895a0bbc05cc5130b4502662b3804f85ee12d40a78595013202e406f8523009e01c609382e71149013e04c82f7096a053c2ca80b901be14b42d6812702f605d40b5817702f20b0c06480710f661d7c38d812f10da0aac10288150992070c0278899002a2392102c2050026098c1ba85bf0355013e0bd871b02ee1ecc06f84c9098e05f444c88a307260e6c02782a880e305d40bb8127029e0bdc25a8595058603243b1807085870bf425c85510ad901c617e84b90ada14fc17b84b5029e165405c80df0b5a02642608127095a05d40bb82ef13ea0b0c00785a500e2032206fc12702ea05dc18140718582049c3bb817b02ea05ac1508395020e1e3406f870f0d821b2436685c70b3a0e6424a8497100a01c426387d6872b049c0bd817502ee1be43c084810b3a1b4436a83c10b8e162c1cc845b0f920ef426384d9031102e604c84c105ee12d40a78595024e12e425682fd02ea05dc17780b90f6e042c08889f50f0e0a8422a85230b161e14360856d0d9a14fc16185a5019211e4160859c8173026426082f7096a053c2ca812709720bf41e285230f5215b405c89f5001e0e5426384c50312136440f439585ee12d42ca8cd28587143466940b9824e05d40bb87610aa2032204cc14f143e0bdc25a8595024e12b40ba817705de275c143809909ce143405c84350ec22824064851b0b4502e60bd81770f661c6c45388a30556117c2c68209073a1a3c1204099943e049c4eb828705ee12d42ca84ad02f605d40bb82ef02f2169450980c90b321d8450d87b30ebe1c6c45382ab08be163428d86c90d96171c24d839911460b0c04c80b9103a13641ca42c389720bf417b84b5016a02cc11a83e510d5053e09382c313ae146450d82fd097215b417784ff0a1a13340d9814e89ff0bf425c856d095a0bdc17785a70b0213fc0d984cd09ae08d40c344ff93ae286c09382fd05de053e129899b0476053c14189c085870bf425c85190ada0bdc11a812702ea05dc16184ff021604443b985290f0913fe0ba817705ce14a43f781070f450b9e0ba81770f310b0e09382c3114a14a443642c382ea05dc3d485290fd604243cf414f824e05d40bb88750fe204243d3412782ea05dc093814f12e1096e28684fe82a70e1c1ae41518b32153a0a7c03f02ea05dc09388f1029b0db41ad41338386062207bc681065d025e0a7839d041217fc1738133026e09746958097029a03da0a7c20902a605440a782e704ba34ac3d0412f82ea1fe40bb82c90586032412d887480e3098c102801305ce01c412e812e84b712e425682ef0aa61c5412d47bd8a421592097c12f013501c6009820500e203ea3dbc17502ee044408585750f0d1ea60ba81770ffa04243db43c582ea05dc1e247a582ea05dc0bc873502121d223d0c097025e03da3ccc7cb020e201a3c6c10708be20223bbc17502ee05e43a881070e791d8e0ba81770aee15cc181476182ea05dc2b883c5878a1ffa1cac17502ee0e541de42f186d20034178835b08ee0c7a3acc1bb033e00dc268826d097d1d5e41483068e9705bc0b9816d0dda00b43bb472182e205b41f680ce8e3f09cc21381028e2f046423481488e2b14542d146e380c61aea1efc21501510f761ee83df060d1b0e1b3835a8d7b0cdc1d083388d630d6c1cf835c8af7002418e44bd800224aa170c4930b4509661e783b880eb0ee435e857a80e7150c242835a809706cc267401d80ea0ec425c84b5085e0f9c1b98353009600741e48073077219b465883e30d860caa039c42f00ea0f9c025801d096a12e41d883c906e6000435883e5076a144c12c401d87ce00740bd817705c2012c1b98075085e12f400080730d6305d40bc86e301d112f61f38353064600721dac32f19ae0ed200ec04b07ce0d4c1b98075085e)) (q (ReplayFast.packedGroup 6 0x155c28242a586fe04e419c825d095a12e415244c5832a04ec10f434b83860d2c24b8240897f30cc0558bf08967310c4db8480893725fc2408c02892f025426844958d2221340d881e5033e062c10582cf04e20a62240c7270366062c3dc8188819706340ef80ca88f330440558bd088c702ac618445d8572050a22dc2d709f6170222cc459015602b46164459977202bc5f544578456087a22ac2b10285114e1e98b9488a304e41bf83e687130e2419c444f889a0532219c44d06b510c616781f48213031c084441b83c616ea1fac23d02a10d261a483f5066d04264138381066a042419c4419979602ac605441596ca02ac5ba431986322d8a207cbd5015a321a1fbc2e704450f5e0b7817101750f5601f8045155d0f160558c02877b2fb40558c2e873b03c419d80368737179c662439997ba02ac60f439784fe335c41043958bc218c20a3c033028e00da188c3cf06210e4e32286ca86eb0f3c1e68a9686c710bc1ad431981562dca188c3cd17310c0e226835c85cf1a5431942e196ce02ac5bb42d581562df2164c65f0cea04c214ac23b05290b0e0558b7a858330740558bda85530cfc19542798cda3344670810d01a509de11e8d2480cf00041ad835900ce0e9405384b305ea047413c406780020aa40348067057209da155c22b01810aa6000835b023a019a153c63b0d7d0a8e19d85071a510a861f68cb310410a7e04e8cbb010e0a7616a816484ff0fb4196427799fa018c13b427999fa016c13bc46906b503f607e80ff085600d2133c41d07c5098e1fe833684bb0d741ac848308ca113a120c001069600da116cccf076d01b6302806c81bb0bb417d81b701b908261658298840b0df41fd833884030cfc19641bb8376067a0ffc2b119f907461ae86b10ac1053e13680fe82730dfc1ae871306b104de1a483f7066d04d6231846b06b504c6197845d077504be0ef8192824f0d2c19b4111850e10d4668410b850e10d443e41098b720d72083c3cd079e2c62029c39f00a5005e0ff801681f709ac207407386ce01ca071c005080d037e136854881930b3c32340b985721b8a05bc2d905c1026e16c882a813316cc3e74097875e13a204ac279097d0246215827680bf11b402f40718a1a1332035c233030d014e1d0831e80a30fc4196404f88ce165201cc00b03ba062200bc4ed0481005610682cf033207d2009c12702f605d40b5817702f2013c29085150026005403885af0072005c3fc875f0e36053c20d80c90902014415382a3027204c4155881d10da229c29d84db1142226c18884590c7e0f5a028c01502ea005c3fc8177024e013c28a814f01920b24009807102f21d7c133841b02f61c6c2d7852102d6014440e82010b89014600a801702d6049c0ba87f902f61c6c01c81790ebe004c03885af04ce05dc0278515029e0324164841b012e228c240852109ae136406f889b08be16341cb8090802f00e4009801500e2013c29081270eee106c13380170c92037a00bc127002a05ac009807100720a7c3bb826702f605d4083870f02ee013c28a814f01920b0402980170b5e135426b8803063201ac028820112160dd4144862b03a1014e2d78209073a038a01cc013002a01c42d7804f0a2a1484093817b02ea05ac0bb81790f661be439e87810836099c0a780c9090200e414e82a105361e4c3e687a309b614ec3e087c30eca116201cc05302ea05dc00a8781024e013c28a814f019212043d982bf002601c40bc873d04ce106c0bd86f90b5e14840b580950402082401c8793002e037c26c85870f820f041cb845b0c3502562d7816b0b89014e0ba8177024e013c28a8015029e03243d98781057e004c03881790e7a099c20d85af0a4205ac13f87630b8a00e60bb817b0df21ecc093820104121e4c26b8016802b013c28a8127095a05d40bb82ef002a00e42bb80b9019100e60938015021605d40bc817702221cac009878504ce106c2d7817b0dda013c28a8521095a05ac17780390ef20e5c22985650d661ad42e385c9073211e43c180c90a1a169201cc17502f205dc395878504ce106c290856502ee05ec0ba86ed0d5a1acc1e085c7012a1e1c26a83990f050056009804f0a42049c0bd81770f4a1ea420d8267002a1bcc01c80530f5e159435686b30782171c1cc87b509aa0f1404ac4550b09014e0ba81770eea11ec0bd86f30f4a099c20d85af02d60e5c2298d14807305d40bb80150eea11ec0bd86f3024e1e9400987a904ce106c2d7804f0a4205ac21880390f5e0e5c68a4039824e10c40ba8177002a1dd423d817b0de61e9400987a9083616bc027852102d600e435686b5078217241ce87b509aa13641e287910b1900e609387a500261ea4133841b0f7a013a00ac1270f4a004c3d48267083616bc0bd817502d6042422b8705002a0f1401c843300a61fd426a85f50ff5014e1cb80510c3618bc1b1403982ea05ec382804f0a2a148409381770aca1acc2e383990ff6135426b806b0fea0c64029890a802b049c3d280130f52099c20d804f0a421922009c04f0a2a049c0ba8177002600543d280390212053c06480950ec202643fb80b5129902660ba85390fd602cc4a6409582ea05dc0938515002a00e4084814f019211e42d5817b0e0a115c3d2852102d614d429b87f70fd6105405a825f012900e609380150f4a1454290817b02ea) (ReplayFast.packedGroup 6 0x5442a781df054e2e82065c38b061e18e431280c509820ed414287d10446088411b8239044a0ffc000840101960682200c51317110ffe2e28b8a876b0e2c03a83b508290f0611c84c4876b2e3c26083ed061e1aac30980c51732144c5cd85c5047a153c1fa8b83032e165c5cb81df04b50c3e313867304fe0c3c410438b80ea09941c584c117562e7c1428377018a144c5d685c5047a0ffc5c3842f0b62010c2ab835d175200fc1c38a7a871709945c9437796f202ac5b44227870e12da03ac04500ea089c2608c93173a0f3c1bb851319290dde637800107d60edc3368675196218ec1008a67038602640c587c7189108a62898bfa844f01d41328c8480eb011403a40f990622b3203ac075000200f40368acc80eb01142318287080210d42d085210b7e0f3c12c810b00ea19b4337866b044a089c1148cb10bde1784020803d0afa171c1f585990402166c1da832d071e0cf41bb86670cd20f041c5858d01f2117c05e45bf8b4216fc000867f03661c9c0c4865d033e0b3c0eb89388b7f01142df8b83079e042c112803d10662afa2dfc045080210d414388870b7e17041e7810b044a00f42e3c51310662b622e0c401086a0a1c44385bf0a262e6a2dfc0450b4313045cc83cf021600f42df4463820a0ec4231440184ca100427f4585808a32021ffc23d07fd1006132803d079e0114632840115a114de01f8ab289ff01145c944fb807a2b4225fcca10a26328a24dc1c3007109961d8826488c70314058445989822e8a1e2c53709c90996132806700020f1422c8c6902122d342608c6b09f614542898c3d18de31b40f3823f07de1a743b3815080db05341b681dd00da20ca22cc067008600fc0848a770fb220c401c80d9074a085c05343c584ca031427f8300877b331c1db42a78b2e096a132c06704ca0a9c084804116990a9e022826580ce10640848043165e02ac590410789fe1da207ac2a70af9019e07a8265020e019c1de818f0b0a155c569803b02122d4a033c107008600fc06c810900ce29f21dec0f504ca041c1de8c89047611e42608c870a2a322c1438a1d0c6632b401e81950b5e2b4a1dec0f5020e114426083c5047601141de84590a2a106c25f43c5820e0994022846281eb03d40838c430212010c5a140f581ea031413285c481eb0f14083800101e90f16083826500020f1424d80ab0b89164e1b684e28aaf20cc01c84b3844a068c66040f5808a12ca026c23907de0edc336867519c232b4352863b0eba034434e81950a9e1e743e8816d057e03d403b81fb0b56013411486088a9302ac60b452987de14a229ac26b04a514a62f886730eba043c1dd45238b2614f21b1c55716e10ca61b18258827300ec54e410784ca000409c80c50652063c11c8301020e0f3c2e38523191e04242fd853516b1148e08382390bf625f431d8331832e072c11141078002148c1f785490b8e0eec187842f020e0d741be80010b8e0fbc062818f04ae08e418885c9172e14542cc85a110f60cc4444410787de00042a483bb085e171c0a6810900862c5c08385b10a2a00fc542452397362ebc2d884c1176a14545d843298272099419483cf0a4608f41f78661076e19d431d87d1043e08942e08833021214a459d803b157d170602182850a5204245a38515169514a606285c48a4703140848523008604ea291c5c516910ca609c80c504ca04242e285228277171462341398a520ca409c823b000217ec4be813a8a5b22440c541398a520ca411d852d021213040228139162a2e640f385150b760a1c5ce453592fa3332296c41502121762194c26502120ca41a4c041008a2d62194c34901560ca2294c5c1021214a402085348a5314b429480ab0bfb010c5fe45fb879e19d432a82590beb0edc21783e906b60cdc1af833b06251766021843a8b9300045cd8b9d0b8e145418845c787de0edc2a4c2390a910d2e07980d084830a1c2ec8ccf143903661a581270386036412045338a66137a2e2c0011015103e0d981888693305c0218b3686532f5c0218b2884cb103c06280b102120d24132817b0fb20ca22e0c109000213fc27d45bf844a08ac4198ad689ff000428684fe8b73237c24044dd872a087a233c46709b9136e2608c868803136c41942658b660cd419c835d06b2100413245b386f20df4183836b08860d6a033c36d00cd16c611c841a8b5f068c01c45ad926a120220dc285083513b600084ed092a0c62207c5ad0a260424207804309822d82207c4c1081d16b62d685190a2604242d785b1098216cc1e7810b044a010401e8833150116ce58c8043173116c62608045192516be08480ab09822cd40218c148b5b144c08484c1164e010c5ea459589822f522c1c58309bd161e31d879c88c7118c5f74585847208f463043c5878a2f0a21dcb0f01562c42145c43b0c820a2a2b3c3bb0aee153a2b0c0ab125d0b5616a8b6c8aaf02ac5c045498cda19d4656813b8c76065409d879c8a7730840558bde8a732dfc0558b6e8a6b011459d452d965602ac58e4529963a010c5dd45239706010c58944ff890206cc17b8531031513ee24086890e4d13b652180ab148913a65dd80ab17f9136e112810a898f0fbc11687d0892b16cc24a440b982602ac5e94139972e24d409c437f97c202ac61142c385862daa180c37f02720ce41778301095a12e406381f50816)))) (q (q (q (ReplayFast.packedGroup 6 0x3e41e78229027a01b4260821b006e08bc0558279807e2aea117c51517ed08a62608037016201d4132851517ca02ac61341dd8002077210dc0370002086c28c81dd83ba171210dc21b01f20f3c0588075000208a409e84e8845300dc03a80b101f21464260821b079e1524186414d8a1a132a07cc037016201d4132837701f2146429c84ed0a2a0fac10082d50cb60f3435340f984ca02c403a8377006e000428c8539027a0f3428a82d480db000403640b1808a02c41328c6501622e3c1e7803701f20fac28c8c6c81f303dc01e837301f102c6000803707620414058814d03bb12040d986b905ee062c28a8234829b011426080370a3208a40a683cf0002077409e85151889077601b8c910b1e00f456c81dd0b2508a6022821b898200dc13282078a2a32020a6c14d008a00042d68b82829b053410380370002011409e83cd0a2a2e62103c0370a2a00dc28c84c11761053613284fe80eb01d40a683cf018a00dc1d88206829b00dc0a6851508b1053603a80c5006e0ec40a683cf040f02c415083730605053603a83ed0982041c062814d061e0ffc31c86ab047a1f442a6821f04c20a6c117863d0d5a159420b8413072d053603a8001061e04be3098639078101d61328075006e130428a8c9a820f146401b4075806e118c1328001020e0f3c2608519025e013403a412f8a2a3292083c03704ca130428a8baa81970fb411e80790226043c17387d080f30fb413c83ba80eb1454161403780ea01e401b812f0002032c2408106825f262c055896a819701e401b807504ca032c1b183cf06fe0004260812f027b0fac11683b70cda19d4656863b04361e72097c12f015608a45fc412f9872144c61d4107979202ac60440cb985602ac5f4403780f200dc5d383cf04ca327c4ee800109820c3c15083970c260dcc19f848118de3144021803f029900de0658107079e0e5c19f833b027a031403c8001006d041e03c80cb018a0004260830f1766184c31c8513078217145c64037806e12544728480806f295c0e18497006d032e03c82650002280c2408c8518ba08e42ab803f15fd01e603a826501960f3c03c8281067a13041cc84190a2614ec1f583b70cda32c465684110d4a081c160850d020e1ca4197833b06e6133c28081a3025d081e1f58599040e05442af8237054617dc3b442a383c61ca40c982a309e50cf660d80ab17b10c660f18316854f05bc153421b844a086c29642a782e202f2140c281054e0a1406583cf00ea130418c80ab067a00041c58513071e0fac1db866d0cea32c431d8201044208940c581c3036629321c7c9870902301a1c5cc051306120219ec2850002010c116831703be078c19e8513186e089c59b433d986a089c59a4319819601e41538285050213041e7833d00020e2c28985c5178e0fac1db866d0cea32c431d820104420c64524438b92c612045e2433d850a0004021831703be078c116833d0716144c1138b288717089c593433d97e6144c5fa422d87d608b450e4317862e089411086330c6a32b431183c303250c5e0c5818d0346073c18b81928503099403a807901960a9c142800109820cf4055897b184e144c2408c291802010c50e828116610cf613282850002256c5f2851309022f9c5e08043143a2c8c140c6330c7210443398259085e0d741b98387050216640f184f48633089468d42a7854e01e406583cf00ea0004260830d015625c460a85130902305c5fe83eb04760edc3368cb1195a1a94197819702a20dcc0ef84b708150c36132800107620c244a98bd50a2612045eb840d1776095c1f5823b076e2204336813507c632c46568427084a08040ca865914950a9e03c807504ca303c0558bce85032f8c0558c24827b0f3c41086750c7619b4656841a8277333c12c40b382da05c40664079818a032c1e78079027604f4021803f050213041cb833b067e02cc2e28a5309362b02140c8210cda32c465683ed065a0a8419f8373098205360a685130502077c0f184b714d22b8c65d8b5c85031a740c985af15cd0536535849b15c904f603c80c5027a130463585130b8a30f209ec13b01960f3c410866d196233841f6807900020cb419d833f098231ac2898a5918da070c11f880c827701e406280cb079e099409d8c9d07de0edc33685c5195a1a94626823f0d3a05442a781df054e326209dc2650982144c64d40b3800202cc289875914d502ce2898c4e80f3031406583cf00ea0004260814d07da208418782a1072e19b433586390d560e3c186833d067e3384390807901660a1401f8223044208e4112813b0b8a0ed209dc0010716144c4198ac88167031421a8319027501e611e84c70a9e087c06880d3050216ac2cd85770ae602cc03c815508c204f218cc51300020c6462244358c72184c20dc0010781053626080c501960f3c1328001029a106c14284c7086a171462d44358a260b0a20dc0c51902144c2e28c40829b130406583cf00ea0994026823908020a141118639007e19cc12c842f082a144c0a68afc882b053457d44019902144c64143b59a3629521c5c513063312542dc42c398b227f424040cb80ea0e2c1da84c101960b5400085130a720b0c18c85c50ac21202161c2e1050a08ec0218887083610ec21781530585032e260838b07da0c3c30986ab01962e8c28980c5174a17145c2823f0d3a) (ReplayFast.packedGroup 6 0x109c383831d0f2a1c2c185895913ca0fb419b89e080d305cc0b68069030a07f40a28005013a1bf415c81e4828b06140fe826d02e605b40a18145057212bc37e80ff00420b520fec18502e205cc0b686d90e8a016422e418580d2073c0c282b519fa050c23882fe830b01a40b8817302da0614002809d0db20214001826d01ae032407e4185828a11b425782c104da05cc0b6808d03fa03fc06b81850e161c34001800900520b9c3834185839e00840158184858302cc0b8817302da1b6422a8749038a1d1c040814508e21d340a2835f08d20d5a107c7f3038a1f920ffc7f7038a1fa20a4c7e7038a1fd2034c069029200840f282b500d20524010802b041e06120f2c26d03c901a60a4817302da01a40468143028a1c3415882bd056a11b423487050e221c0438581fd0e1e14bc1d9857514221454503406982e605b4034870908e2001410786fd029209b405981ff0e0a071437f801504ff09fc0014069800a083c1af8068841f052413682b9028600140f2ccfd095e0b5407f414982e205cc0b686d903ca0ae402c8331096205220f2c17302da05c436c80b30e8a0b043a481c50e8e0b3c10781e503e90cc602c836083a702cc0b8816d03a6080e0e2874683a705cc0b681710db2083c040804709420b9416f817102da0b3c0fc84f909ce1d4c10186a30c5a074a190c47309c90c3e252814482330b4408c848908d2059416d82e0861b14f41e381b10dc906fe13481be86030674128421b875e086a173c17302da11c423487090e1e0a9618583b313c909fe06b80fc83fb02341368145095e11a407f80d7078d06c60d889e5127e0f4c50341b1836224ec1e889ec83630f341e7894681670a944da80b312a206c41e4827f12660f3c0fe89a884ff05c40b7817302da000401b80ab01c2035c4d4872b0db20c8c238805b028906c6059895102e205bc0b681b1045e02ac07080d70e9e1cac23681448363268c00380b312a205ac13f8243049206c40ea818884ff001c059895104fe0b5606b800284ff09fc4c78007016625440b8816f02da08dc16a80b100b21cac170c0e100050b560b8817302da1b6401982d10a6909fe00380b312a208dc12789a3131e0b54499421385720a64109827e85ab0a9c2f185e7195a18e426242c3822e0b061588cdc84ff085401940b3854a26d411b8933016617a44e885e10cb60a9c1e483cf13520024190833b068e09fc4d742bf904209fc34689a8854b08dc15282bf12a21854003818b131e068c2de80b2857f02b411742a5934608dc112893302e205bc26e80ba85470ad409f42a182e205bc0b9816d0e560084376429b82e205bc39e87410ae21d0a0aac2c502a9082613482088327078c0c9429583e2208a145c24f033d0a061f58294836f07b40db819a84cb1d5c1c6425f801e062a10dc2190149063610f86331962014209ec2cf04220a62060c0f30181044607580ef084e124418340d386420c7c20e868680f30da418f4077879a114a03ac38106050136026813d07da08e403a82c90be625f431d80b301a2034c0ca8197043e088c12f82bf03f601dc03c82a10d0611fc19f8155035618043034079879e0f3411c821f04460a6c0ca83c1000e291c49b8110809b13040c68265043601d401f8079009a0a0203cc28b0a2601e2145c0f915f901e603c8ca484cb1304132818d00ea0a2c026803f05010a2e0c68265047212fc2d881e3007e065c30986730502096421784150a261454653428181f22a4a132c4c1031a099403a804d021200fc02180f914d90996084803f008603e454181dd8a262a020c6c4c100ea06340ee821b818a0ec40c78300831b01d40c684c103bb10040268b92831b042411c80750982077410d8ccd03ce184c30885bb0be219cc65e84d30076087c112829b04ca171c1f783f50319099607c8ad684372d5c2898b59009a2c520eecb5501f200ec56a418d831a0f2c1db418d81a60eec15f847b051501361e7804c827b08e418786130c720cc200bc391002d04460d381a519bd032e01d8b5681630634259818880f3144c07c8afa80eb13040628309016201d403c8325008a00f409e8099019501e6058807903ba0424088834883bb01d403c825d0162031418480cb83661c9c0cf82cf04aa09c43cd81870b6a13341d584d706a2109429e407980ea02c42608105018a0ec42c2810901ba06cc393819f059e0a940fc4075816201d403c80450196311a058c4c10162011401e8513027b2b5c086c1b3007102c6260807500f201142898c4480eb02c4260813d021a01d428a821a821b07740868045188104f609e858481f308e42ab40b18a26130408283b10b0a146402080f90161097601b822f800e000a089c3ab083e0d4203cc3ed047201e4089810f07ed04461f7823d0222010428a8109045301145ad421b821a0fbc11e8111008a3122086c3ef0a5218e43e8810d0226335203ac075008a311a03ac04500ea145464a4075808a08e4088804107d201d45ac41dd808a320a086c10d0eb904f6020804502122d5a083c1c3000e062a07cc38104ba01d2058c04516ad01d61c08338806f03e40588075020e14ec132833d07d60b841e783b70cda32c401b832f06e60c0c03683d5083103e601b810703ba130401b80b101f204f40558515180904f607c84c1006e01d428a8bc481f3041c05880750002)) (q (ReplayFast.packedGroup 6 0xd02019c0d7059e09b4128401782de00c40b6801502e61bb401582a1002e14fc0ce800301ae095a00bc0590d8e05b40b7803100220054150874b02e61bb4015876d002e1e0c13684a1093e127417182df0006035c3b5877d00660d0c1858779012a1e1426a87870a4a1632019c0d70c861ad4019405982da05bc0188011002a0a840b986ed00561db430082e505c6000c06b81a900b2063c29f825680b3338c0b7816d093e0b8c019c563012a1e1200bc16f02da1dc417282e30356180434d80170c161dec27384eb0f120b4c24780258b4a14642d34005802a00c425082e502de05cc0b68011000a00cc376802b04361db43c180250c021a6c285402585ca0b8c0d54005802a009400282d101b612440b4400582de00c40b6801502e61bb401580a1014600b43a58025000a02cc0088059031e10c43b881e103c624a402fc50d099d01660b7816d0eda128424f849d05ca0b8c24c81a90c2e187430086290c861a6c1a18341064a01641c6848500061e0401b8045086d01660b7816d0eda139c305850d0f05009602c816f02da00c400a8025011a1dfa02cc3e906720054018816f02da00cc3a5877b064e249402180b280670054012c2d101b601a40b44015806205c40b7817302da1cac36b82d10066009402c816909521224248805f002a1cbc02e8356802b05c4018816f02da1cac01982d100b205840598025013605a4254805f02e61b5c05084890e7a1d0c17282e305ba126403e873103ea07e40c7800309ce047c39a85770b3e1b4c3008015002206a4396407d804a05c40b7816d0e56071439a811f0005017e0b7817102e61b5c0528361042e062202cc031006605bc0b8816d0e560b84012c16f02e205cc36b80050046009410d84ce806705bc0b8803102e61b5c0b6872b016601fc39c803301c203940ac80030e76009439b8333064e01144bc403382de05c401880330e5e05cc36b816d0e5601f439881c7016500ce0df816f02e200c40b6872b05a205cc36b809f02d60a641598733055e1cd415d874100fa127c24e82df05ba126412a83010a7e008c001803302ca048439e85750b161b0436386cd19c6167429387430aa61cfa019c16f02e205b439581730dae01fc39c807d0e62122424985190e860a6c28284ef143100c601882d100b200cc0708115019100ce001803105a2017c15a816b04d20a640198219042a016425d86bb064100ce059803105860b4415a816b04d20a6406f817102e6001c1098033041a047202fc05f0b96016401882d1028a03fc08b814302b2094208bc0ff028a037c01882d105620af412880e502b2045c08c800300120b6c23683c7028d045e018807f00060b6c238811906ad03fe02f80df00b202cc0b88173022e0bd415882bd086203fc08e4117806212340a2805f01be0164168816b0e2e045c14c8003001212ec35d846d08e60f1c0c2814782e205cc37486e10dce1b9437583b3036215d428a8a10828b017c06f8059006202cc0b8817305f60bcc137826b0e2e05142468147001212ec258846d08e602941864145828a045e08b8142828b1c5c0a2807f0d760d5a0a2c17102e61b6c0e486e0823b1b7436d81c50dc1017e06f803105a205ac0df821302d600c4168805901be0ae40df811d0e2e05c40b98299042a1ba424e82df00be12ec0a186e508e6041408b86eb04a21b842ba858b01ca1b0437386290289047615c82990416193a06fc03105a205ac13680db04a2037c15c8299036a082c180411b8352038e30f86b681bf016401880df05a209b406d85cb04a1037e0a580de81930c3c0b2405b80fa0c0202cc03100b2016c367406981b6129c0a7405b81b60b4408a80df094e059202cc00500620b4402c809d0066000c070811502ca12440648cba80b300c40028059022a000a02cc00505a20b840b0403182e200c40b681730db2038c02d80590e8a02740348005023a046c3a481d306ad038e0b9816d02e200c436c806902d6001c07d80e30e8a0ae410a829908ea0b4c3a487550386062c08e87950ea215dc09f86bb046a11b43d685150e9e27cc50883cf1295038e003816d02e200c403480b30292046c3a480e3040505260e780070311038e20380c8806300c4015802101c6062a07fc0a504360ea427240e3806200ac01080e304da01a415a82a3029612c40a480fe830b0864272414982d6062419881d902830b2c417403181c60234136806902e605b438680310dfe050415882bd056a1c140a4842701fe001c203414982da05cc3808711020a127416f870b0a5e001c08e870f0aea05141c98588823b04740014145893a12642ba83b308710506167816b027e1aec09e829908e6082c272403181c6023413680b302e605b40a4813f095e03fc06b81450e0e00a40188140828b04fc23686bb067615ec0a2414985720ac437e81c50e0905160b681730e1a04fc310846d0e160f1c173414184da09fa071c06904da02340a28185000a02cc0b9816d01c6101c08d80fd0e0a03240e286fe81c701a4136808d028a06140a0816b013a00b4050805b08ea0a64167816d0166083c0a4800504da07940ff842701c603fa0f2c3c906160c74021891e830b00140b9816d0dfa1f84016805b01c61e5400187db0fba04743b587e30fbe0c74152414580d20014046826d02e605b403180590e121c3407180ff0856) (ReplayFast.packedGroup 6 0x7c00689b507b60024019800311ea02bc1b8896f062a01042ad8918806700344da803d000602bc4b7401f803e2352018c1430a060ac409f401f801a26d40b8816f02e6007c1e48933017a178c2e8801b06760dc447a803d011a25ba00fc00d136a007c4a880ad00620fa428e89c90a2e26fc4d183c7001a26d40b8816f126602ec143844b12dd00c6018833b0c3100c60b8817302c5007e30c833b003e27fc47a401f801a26d40b8817302da006c2e989d1019e00f41f4896f015e112c1e3400d81ee26a400781710062254400f816d001a26bc0678ce10cda274432d80f7057d00c607b89a9001e00344d7801f01ee26a400180ab0d0a25bc1b4803d11e9007e00f80f7135200ae00780b2803f007c00689af07da25441f480f7135205c40b78173001e186440f83c9006224cc05280b90066097c01a83270dea00ac39b4035800a02e4235817102de05cc0b680350dae1bb437b80d5073e031a01ac005017205c40b7802b00ba0ea4076873900fe0d82019c1cf06be05c40b78173044a05f405f80350bca01742ea805511e900c600f80f71352186440f846b001e00344d7898f07da25441f4803300620c14326871f01da014c03c82a280a705c40b781730dae1cdc1d48217064e029c03f8738806303dc4d48619103e11ac007800d135e0fb44a883e902e205bc0b9816d0062018c36b86ed0dea0c9c37b80530922109c02c40638c06018c28488f500762462019c0f71352003c00689af07d627141f68951046e093412389a3016201f447a8407007a25ba00fc0f713520d3c19d801f11aa03dc4d481a304be0894499817102e60f5c00d85d10bc5007e46a833b001a26bc0b88173003e173c32b832b06e603dc2a189a8801b03dc4d4834501ee26a430c800d12a21c641e4817102da0ef4067400d801a02ac4b780f7135200f403388f4801b03dc4d48003001a00cc48c400d81ee26a4006803b11e903de0b88173024e235449983cf0292178c2f085d10cd605d407b89ae82eb23540b8817300360cec38e833682c7006c2e78162824f049c4d78933079e05242f0866b02d627142608513137d05ae1f583b6824f24cc0a485e10cd624cc1e783b707d2049a0a4c3cf054d03de19f801a81c70fac2a2832f01ee14ac2ed408f882e0524071808e82d3130451c40c9855a03220b3c4290ad9059610f839501810216095812505621aea00ac085002a022a0b1c657065905862e683f10cb6134c1fa414585b205120a7c2e905ea07e20a5c2d70b4504065568101157902ee1158221072a02ea0a4c2610ac9051e1c48350828b124c0b24143897a101a09ec3a700b100c61d4803082670ab41668048823f143427e40658a861b0c032805a823b08fc1f880d0802b0e9400a411b8d620ff4228838106fa0f1c09a80b4823309dc3e8411788520e8402c40118022059a03bc07718e60f445c84115862231da088c10115d20a0c55e410185120a1455740ff85ea0bec11a402f859e00ba00ec0e901de109c00e40fd82b203a2072c12505620a42070c24f080a0ce419b81a1033e132428c845b0ab9037e319866d0cf9019e00083450d521a4c24580668027122c18f839f0025019e18f836f00cd034e19f83968027004c06940db802604f206bc01303a103260098208818f004c08840b580260992059c0130901028e00985b28143004c1ee409f80260bc203ec01303a901a600981d8805f004c01740678026128a032c01308ed016600983068093004c14c40338702150a018c05d07bd00b60078189103e1364267402782b21424010c0e9003b09b40814013803a1b0c0168021095a012403484b9006610240828013013e0bf40bb84b505de05e401b807d014225041f1803104aa009c506823d0f561d6c05a888080630124009803700d2144c0184033809200cc0ba817700b204941a983e6805b05d40bb802d0091016602480690026019c03e40498092040406b88f0809300cc1b68045007a23da009c049085e004c13d809f02f605d40bb805912ee0494034800113ce26ac10e803f018e021447d89e303be01941f681cf077e0b22024c0b30092279c03480a2809300cc05983b1004212e4256821d018e278c20483e7013e0fb40bd817706a61f1402487248167040447d4033816600cc21980c901af00fc4b840c9807a02ce0198101086623c402288f6814b001c09940a3807a25da050c9f900d225ea03ec07d1399027e01081010c1901a6057844b00d1026e22486c2811b112c361408187da0b2203ec03713a5008600e801302ea05dc17b82ef00420a3a019c2f705de0a44019406982ea05dc092405b86ce0c7a02cc045135500ce00e801280631304504402d803a0492013c3ed07e22832010c0ab0249005e2bf832c802b085c054401185a203ac0b14005802a09b400b82d101b6094400a801701b60b44002826d002200ac02d4011802a005c06d826d02e605bc17182e5093e00c40c782d104aa14fc00880fd0062005400b80db04da05cc0b782e305ca127c0c782d104aa14fc0088005000602cc0cc86f1011212440b2811f03961bca008c011004e008404a86ef0df6046c2b14017800a0054136803102de05cc0b680110dda0a843a5802b005a027400b82cf01021dec00180d70066063c12a816f02da1db4250849f05ca0b8c26881a90aaa18743bf8643064e))) (q (q (ReplayFast.packedGroup 6 0x1240ad80e901921f4a0a4c5110a6104560e584db0612006c112816f01d7165408a823504e609a407583e9098205243414115856e0ad415684e302520d7c21784c1029204520fdc3ed059225f431d83c0837b143423741bb80be059c03840a781b200e441887d9037a0de405341398272010c01f8a6e827304e458f417b98fa31c40268bce808301040bd40938156024a030c0ab00c1010602081ba83ef08ec661879c822f32e403840cf8476038a03fc3830a1a01c402f8429022e01fc23380ce82f705ec59641ed87e2192c3e841b79736144c5cc41238086048a088c1ed022206da0fac513191107ce2608ab883cf0fbc1fa41e58abe01c20ecc03f15f5048e01d8ad28127056409140238126008a0e9cad303a300f4608417382b202f20a8c3eb07da2a9a049c1f30d16054c1c3808b024216dc04940238046000a0a4c33f14c504f60d88c62824f32c40b8411995ae00f460a410f807e2a9200bc017069502260ec84ce80470e1c0f988250112008c0ce410589520e1440c4029885600a4081408381060212056c0ad087903be1f880f8811f07ec04740c7847a031a062c3f101890186030844b02b2021417c40618896018417c40bd88661134042409187e20242027c09b0a2e0d9c361804f01de02f409e834d063503e611e8126816f0fac0a840b580020192056c80f0bf1016602c807f06b1029611e8172812308fc0934077896e052c08f4067807e2a7a02bc595179900460848057014a02b41fe80d9026e074c35e8263040a02f400881490e3e02440c540578a36019c03b845100ae2ccc033807700ae2cbc58d80b51656147459c85b11659019e03b8067008a2d32033c077016a11440338b45164a00f407c8a7e80cf01dc05a82570232019c0228b1e80cf01dc2b78105052e019c5a485b116b1019e143856f0b3202dc0878066823301dc28e8228818b166408c40b7847a16643f880b710f102d628d81d080ef010403b80b5014a02b440981ba816b015c0218bb6814b112c05240778a36031402b804100ee010c60540778bfa03e40dd405788a2112c17c80af00ee170c02b83c706f20df405a40c5818a07420ddc03b0375078601d8043157d01de1f9807683a700041fe86bd04c634041be80a50896074c05e41d982ce13320eac1e1062d074e215801083a317dc0d9819d059e037412a826f00e207e206cc0d9045d044e04c8112809f0d9c02740b1894e02c2052c0a51a01072e2608c6a838f00fc5584143807e2b82030c40700c2050a0e2c3e9014106fe01d8b4c8377010c55641b586ce10ca0c6c1b5008606320dacb4f00762b3a0d8c03f15b906ae01f8a70826319cc31383eb026106a62c380de83432b9c2898ae483331464579418d807e29e20c2c03f15e105f62608ad682f700f4022804114e905e631d821e82ef07ac3324175896e1e5c12d411184b6044425b417387de049e093815082e30fac100416f87da08e4690416d87e201442bf834a82c708f40c641138366133408985b48013003c004414987fa02b41e3409589060252072c0e50255051e17682f5052105161768290827f14341c640e9905a04aa008c01101d10446247811081df0e8c2a1404f99a61b0c02784e080b30dec02c404f8576013a054c4a5094e0f92010c02101dd015e232846b078d008e10b83a900ae008c054413d87b202f2093c6ab0be20d2a03bc07701af028c1ac407786d60d9403b80d682370d2c66386ae822b0ee44468312822315643b740bd888a02f203fc36b00fd04065a9804d163d03fe19a8339080604f207ec1ad035e0122009c36700b61b0c1918ced00260f9207bc04114e503d62cc84f281db065c1b985de81bf0fac16440d584e6040a067c6b1019e0d6a068c3eb0d0501661c28058819f0dac02c40c787ea1aac35285f101be034205fc0450a6d027611c809c817b10fc02c40bb8a2a006a049c2d1012502e60888101159a0a1c56d40b18952051a052c0ad0235009e0558026814302ac07e4005800a26a204ec23d18ad02562108058810f0004059407f86ca016203ec387060501ee1e780d280f30eac266407788ca120c02c407384960914024406781ea1f4202dc36719e2016a031c00b00da000a02ec20d059e06640fb402d83860d3c016405584760652029c3a708520d42004c345001100d6043829d011100ce2d582c70525007e07f8186803701dc08a8c8680331304531401380e602841bd8542801b0e841d6808680130cdc0098334800b00240028693135d002600689b50012235400c80af045d006600289af001a26d41fe83fb12de00f402088f512320e0414f4009800a26bc00689b507fa25441f4817102e605b406785ed0bd2175c2e7801b00320cec0d18009003e00cc1c08918806700144d7817302da01ec0ef8451033a26ec0f3898e803f001419a89ae801300144d78373066900160b8800511aa05cc00489a9067e006c2e7865705520dcc00f896f001a170c4da401f82e2001446a8173001226a419f801b0b9e195c01e88f510620dcc1544005800a0dcc00f8001006620c447a401f800a0dcc00689b5003e170c4b7401f807a1b3c47a4005800e000c00f898f000a00344da817102e605b400080af015a00cc4b78951134623d40208239123216a404e83e907e21b7c38189c5012a05142ae401f800a06ea004c01f0d3e) (ReplayFast.packedGroup 6 0x14019c00f00c900160028c7118f631cc2898c7907d608ec06f813112fa18ec3558055032e28742a781a5034e09f40194015809a016400a808f098201ec26081090a2a032a047c4c1040d01f601e8c0e809b0164026803f09821454572404d80b2013401f84c10086042428a8a80809b016400a803f0a3a2bdc01b804d154201f40228ab3060610cc05e839f02ba05641c6407d808602fc03e8a7a80b3005402c808f01462b7c084804314ed028e05180ad0212060a056c451050a010c0848a7f03c6183c0ad40a395fe0a140518af903c6183c57e84c10a262bea051ca93008629ec1428153085e130457d85130a2e2bf457b813b1439023e01f805880ef04dc03b4059802a01645688acd151a004456983cf00222b4c56d804d153a04dc0478ad9048201dc556408f8a2605f202cc01500b2004402ec4c10a2e320202cc05918ca04240df4059807600f402c805d011e0424080408f826e0424020807781ae028c1b580fe80bb01dc1848b51190a05ec6078c83015a056411d8373070e31fc2cc805d0cda32b420886a500aa13c42a581a30a0e157c266405d98fa00dc12c805d085e021203bcb9316ea2c5403b8381015901de5ca804d16c901761948c7c80b300ec28984c116ae04246404019844a061a00ac0190a3a005200cc015003201dc02e8a31147a010c5128059089601840a98a290b6228da03bc019002a017403b84c10a2e2b9203bc0770982011428b8ab880ef13042e1851b0a2e0dcc5858b0905520a142a3405d807e006600c80150982014628b8ad68033005400c84c10a2e298a00cc0150032009e260851718d5006619f803b007a130400c8027047605b428b8b57182a01845ea40278a2e146c64840198a2e2e6200ac015006e006402880ba8033005401b801900ee005401b801900ba050a00cc03715a62e546338a5f067e136c0fa823b02da00f423c4015804e006400a803f0982145451c4027803200540138051898200fc28a8b02804f005400c802700a20492013c33f01d20f3c26080d1011e009a074c04d007e2a1c021804514da05cc5444019802a006405dcad314be0c2405d808f03a1006600a80e914b2006456640e981d228bc0268a4b029228bc05e803b02b22902074c019098201ee28a8ad680330cfc00c83cf0982034403d808f867e0c0c219837306be0aa4328831280330cfc18480bb01a213040db4015803200540478142815b02b41ac40c381d20d72047c0150032017403bc03f14690176260803f160e2c0c142804314fa144c5828045156a0cfc11d8a1d03da18cc02e8aa2802b005400c8181024901461e7833f098200fc0af401d870e01da00ac0150032030c00e822b003a014401f8059808a28aa028c3cf067e0344013c03f008a2ae42898aba803b00fc0228a88802b00640288015003a0f3c01f8a3d050a08b451d851302d1007601f8a26802b013419f8059079e130434180d107d200fc00a8027050a010c00e40278a262c3200ec68301a2063c28983e902a22a0c0ac80270142142400e826d0856094c1658896802b2a9458480431502056401380a10a1215a400a4059809a130401f8115150e2a5c289805915310066028801915a6074463384db14be0cfc5ca81f5047605b45e8812300b30c2402c8159026a099c00e405984760564082805d0c66287413d8503105e110c291856b00b101766588cad01da0aa200cc01914b20cfc5c783cf01d5006600c810b02320f3c115808f15b62ab456b824100b9023e0858119045605241e7833f01a201ee01e81391829006603d83cf003228bc19f84c101a22b5c02ec51315b1006601d804d00f60f3c028814100ba0064290851314ca04c41f5823b0c261aac690854d032e023c02a405d8d0603441f48a650982144c02e4141809a01ec1e7818f067e130434180d107d201740a2851317ae05640508509003a150413682530a4605020a2c51316b101765ab8bd502b2028401385090a820056215814d09a2017400a407b80f62e72056c365015901ee523833f098206dc09883eb04760a0435580b70a9a068c0f28b9680a3089403d80510187030c096c03f008a2ad2061c3d5028a0f3c01f80b9044221f43198045085e32c451583e10551014603d80c300a2050a074c44700ed0146112803f146a2c1c19f84c1050a010c581822114fa08cc118863301d232c455180510a262c12061c07b018604b40c0c3cf007e28c419f84c102bf03440d0412d80f6030c092c03f151d030e112804d028a0f3c01f8181018609ec1428aa9098220bc1198b0a81870894110887d0c7210bc2f380c3025a04a409282ad02be0a420c0c1810307010c5424181879e0a14021822d02b72a0c26081dc828b00fc5138a9b050a08843198cb102e2130454c8513152d04560218a6c80f7089403d81d30217042c566803d1815042e08a8119079e051456d810b155905160a28149807a293a0a2c3cf067e034401e81398a26305a08cca8d007a2dd208ac4c1023101ee03d8b8f18ce29641e7833f01d713040688c6b0a2631b203dc07b044a03ac11982310a2603a408a8a5f17a207d419f8162822b01340d48bd681d70894184801b09b605bc001818301d503a6417814501d101ee0018181030604541198231029203a409c8b8f18ce296403d8bca827304e4091c12316a504e6026813881d3)) (q (ReplayFast.packedGroup 6 0x94041405b804a0392010c0250041014e0d780e8809b0c0c0614037815a016a001c025000500c628b80d8805b16640514025816a021c00280250762031c01b803f00da2b0a012c005010e00b40578063004900b60438005016a031c0438005007e01b45634025804a00f406a4025817a2aaa000c00500020134226802d004a113c28c851501ae13040da830306e6315c0298bbf08660dac018818c80a702740714001804a0c940008005036a312c28a80d8809b06cc0558515060600041c08070805b0094192800100590036287800d009500b6002851d009a130428a8c5e804b0014012401f835a007a012c02500a6145406b84c1004a014c084844f036a00b2029c515015601d40394025819a0006219800109b202640da81b30096014c266400180c60c0c22684330a2a103c0d985f70002061c00f80c9010a04a4248867909be03ac2c084f7004903ae146858105b204aa066c1b518a6145406640e98f361332073c03f158d037e01f8ac2814f042405340d98982035e06b80631591035e01f8c4481ab011455f40a78076005203ec0430029017e005818a807302cc06a803900be06cc2fb8727014e053c0c3807d01b614c2067c1b30a36033a06ac033021a13040c640cf833a1ae42fb814f01b60222053c1d702fe0674362819e805f06740cf8189031603ec0174073836601c60cf819d059e07e40eb801e80bf06cc02f851300e2017c05381d700e6067a053c18704e208d2038c0ab03b601ac0de818680bf029c055811100e2017c3cd816700d201ac02440a7815607c40cd824b02e901de0d78271030d005600a8033167d005600a84c10a2600e200ac0cf168200545a18b3d16922c4c1e780770ca619cc2fa83b880ef11445a2801516861aac2608039014e14545398b4b007a079c59580771639033e06a80151686144c5a483eb16260f3c1db80cf0cda049c51f40d5898200e2067c01504ba2d0a00bc3f1047a005a04dc23d0bd500e60028b47036600e4540803f16ad005604d80630029026e225809b0d862cfa04dc4c10a2e2d1a03dc0bf00f5010604d8040819719c414a80490486032a066c4c118b102ee12180ba81970a5407e819e818f310c01b8c3e817b00fc5fe401d8a36054c222801c812306cc04840ab8a3202aa05dc24900d102ae0d98515012301c43cd81ba809b14740da8c54805b2b0c01d8b3e802b0054595803b1555005601e80f680130dd43dd400580c600240488005000e00b4026801518cd0246016804d012100b628b802c81471a5c35f84f30af2141c2c1407d846201f2041c44b05f2020c2e1402d805a018c004402d80c600b405140a989822b92016c02d00c60024260803f15c900b60318005001200b40d840a398d6001401684c118c5026e02180ba811f011401f81f28117305c01e8ad880fb07040c34051867e0342026c009000a001c01f8ae1000600dc0168adc8013001406c8005005a0134004800500fa002402d84c1011600f4028408b8a2e305203ec00700b6000c01b81d280f701f4568405b81562b3a026c005005a0014004800700061e54203817b009a31cc0fd8bcc809b001c026803703ea2f440e18107025e08942f88163073a0472026c4c1006e321a004c009005a0012004c04d00b600140838225001200fc57781e303ee0662004c00500120132032c03f15d5016e01f804d000a016c28e8107044a0114003800300ca00dc11c8b011a3a32aa032c003006e2ad42038aa280b70014004c5150011013601f804d000a001c02d80450f2a2af202dc005000e0a1418c804500b61e5455b405b8a2e0022026c005000e00fc0268af5050a0c640ea831715de29e40ef80450006054c1c38ab10242022a026c03f000a001c0268015160d01360028107044a001c1428319044218cc6568015008629f40328b00802b00dc0014009800e070c083865d046a09d40384005800a0054019800880270fbc0634009946600fc52d4005800a00540044005800a01ec026800f0136004c02d404d809a001403d8015011e028c04d800f00b70d9c02d832307ca02a42588ced0b220d5409f8cd2817701140d540a3802a001403d808f001e026c009408f831a023c6388acf014602ae01e8c0c81472e4463b822b0a3a006c639816f179a02ac051408f811e02b602281c6811f14741818373030a00fc5758aed019e066203dc01500f6023c048c03318c5023e03d8015007e00cc56e407b800a005403d8091006631dc6388c7b159e2e4401d803d181a101c04740918002003c63b8c7118f62b3c5c8818d007600f460680a3011f2f340c8808f18e6024428d8c78814731dc5c8822b00c2006c63980a30c72179c33982ab076e03c40e240a382b2087c110879d046e09ec63c850901ce20bc1fc82f30205023e11c845701e618cc6708cad069603340cb819508fa0b140d281e902a901ee0198005002a011401f818d15ea2a445588af1050a08ac11086330c6a32b4311806515de078c2d8819319560c640e6860f153e068c11b8001039e2bcc0c381590a12177421180d480cb0e1c0a98227023e077c243814b0aa2045a002c015000a00260048109031901660078012800b00cc002804d802a04f2002c515002a0014026805580662b3a026c03315ea0a140218a790a262bcc30781df03c6089c57740058a420054261803f0a2e) (q (ReplayFast.packedGroup 6 0x5dc02e8133056a08cc0078015002602a40068009043e18e426085e7154a030454b40158006024c047400f800600fc0b4400b800206cc393818703de01a2000c1af0002002c01740018212000c00681af095617dc134818700a609bc2da84d70132025c121866305e60bac011840d004a02c421285a70a7a147c000828f006a16041b9842f001e336c09640118006001c0148003002e008c00a8019039e00fc0e480b3001602b400081b30e4e17dc0bb8011030e0b3c03b823715ba012411182b50c76024c0408a9e803302cc00587270bee077c11b8003007e02b456e800115ea339c14281570c69005e084806303190056006806315da004e01f80028023051c0d987270bee0b3406480310521001e00380630006001406f4007800a130406b8063000e000c0028032800f001c00281090041001e2898023001a000c031800501ce0014031807300060f3c01f8a2d00a22b2a001c003000e17dc39382cf00261454055801f003607e40848022800f002c0038005002e00445c18a51157e0f3c053802309820cfc06b80d10a26311a009c0190a2617dc11b81b30016001c00b80110026008c00a801d17360f3c0698bd7017600b40c385110a650076008833f002e05c41f580d10cb60f3c65e863709a62e745c785670445005600b8011145e291c5338a65079e00f40b58a4f0cda00dc35280b714c1004e00580170022004c1e7801c8027002c009801515990076546801582120072009c0190bee1c9c167801306be00540d98053099a01a41e28186802b06cc108802d0029004e2fb8727059e08dc00880270422143400940278366012c029833b00d20c4c0c38655044a05e200cc00d002e0044188801b004613045cc8c6b0a3e001c53185f70e4e0b3c11b81b301c206e45ea80690032059200dc01700220c440d980070982298c19f80d100720a2c6484017801a004426d800d000a310c04c800d000a310c059800b024600340028c43002e06cc2fb82490d721c9c02e806900d5005e006801114be319c5e8801b00460cfc5ca801703e9006e00680051886005622885130bee1c9c06e82cf002704240fc4011801a00440028c43005631ca008c0110026001461f4013801a0044009800500b20052009c005013e0782008c02b002631d40138c630132296c0d9866300362e440088bcd07de03cc04d818d044a017a008c1b3019600442fb401b8a7e0242009c03b0056318c00d8bcd0132296c5c8823d07de046c0098c770a2a31ea00dc1b30d720674020805d03b600340d9819d0d720174059800b159e2e442fb8237030e01ac11282ad056a006c10f80930c720e6c60640418166002c0c6403b8056009e00681b318f20a2c5e6851318ee318c04c85f7046e2e4400d802680730034643839717a900ce01f8a8a804700140398039006600ec0118c4114ba303c63280010a2632146418b93036600dc63f80a5179e067435c85f70176061c03580db0a65008e011803f00c62b7a011c005007e010c031802314f500ee0068005192e31f4011804316bd00ce01980630082130401d404180c60764640403b80ca31c201cc04500c613ea011c033007200ec031800d007e2b1457f8af7036617dc0118513050a2a4c0ce823715f22bf4111801303be166431d8aa10176028a01dc063007e2bec2608aea8073018c00080be806f01fc026401f8416007a018c1db030d009e11584c102ca296a012c0990b6a0d440d980790b69007601d8038801b0074033851b031e003428b8090803b013c002801d0062312a00ec027009e018c0d884c100c6007401c851700762b9200ec5170e4e009400e402d817601ac0364027809e009c6314029808600e200ec4c100e1003e045804504f10036006801d001e008600a806303c1003e007806300c22afc01e8bfc803b00340078043007e011400a806300c22aaa006c0b30056002c00e8039001a00dc00e8039001a003c2fb82370e4e077c059800b0a3606cc35c851d0176145c0c38089044a141c10f863b0042011401f8abb157a2adc05c802c8043087c31984110982324464680f51925004605d806a801b003c2fb82490166026401586b902b2147402d8441001a02840108029085a16d2006c0110226003404a401d801e01bc28b80ce801f019c086800f007e00f402a851b0082145c2e183730a3a00ec01f804700ce015c2608039003a01d464881611919010628e8067008e015c0208c19182e008c04c83f11826293c07c8b7480ab019c02a802b006d015628e800f007e019c0238057011a026463d818d14b6008c63a8b910a3603bc63c400f801e145c56b84c100a9003e0018067008e015c007807b031a14740118af515de0a14062851b15e501ee0338047000e015c2fb823700f6020c19f851d153605b428d8b0c8107147451e407b80ce1c9c2fb823703be0a1467386350c4607340e780770a362002023c0670022018c023807b004a1c9a023c011008e018c53d8011008e018c0218ad080bb07ac0f78048808f00fc023801100ba31c2023c011008e023403d4067800a019a03ac03f0a2e324a033c067009e00c461f406780c6013c01f80311585015e28b80750166002c007805700ce01d4059800b001e015c260810e80eb001428b8075000a036203ac04f177d01ce003800280e32b9401e8c1e80db090c1248048804b) (ReplayFast.packedGroup 1 0x18005000200ac03e800d00b2000600080070052000a000c007002217dc0058225046e043400080990e4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19764 : (runProg 6 (evenMask 217) (s19764,get4 s19764 0) p19764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h82 h85 h89 h101 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have good : Claims4 f s19764 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5267,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1215 32),Z6596,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2232,Z7414,Z2232,Z2232⟩,Z3456⟩,⟨⟨Z336,Z5687,Z336,Z336⟩,⟨Z1479,Z6898,Z1479,Z1479⟩,⟨(R u48 Z2411 48),(R Z7657 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3742⟩,⟨⟨Z616,Z6076,Z616,Z616⟩,⟨(R u96 Z1655 96),Z7018,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2836 u115 115) u117 117),Z4771⟩,⟨⟨(R u82 Z923 82),Z6324,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z2016 101),(R Z7201 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R Z3155 u117 117),Z5068⟩⟩,⟨⟨⟨Z178,Z5505,Z178,Z178⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6708,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2274 112),(R Z7442 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3519⟩,⟨⟨Z391,Z5733,Z391,Z391⟩,⟨(R u32 Z1523 32),Z6923,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2469 48),Z7791,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3831⟩,⟨⟨Z657,Z6130,Z657,Z657⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7057 u89 89),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2946,Z4861⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6448,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3258,Z5117⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5539,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1385,(R Z6736 u85 85),Z1385,Z1385⟩,⟨Z2328,(R Z7569 u85 85),Z2328,Z2328⟩,Z3595⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5862,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),(R Z6960 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3873⟩,⟨⟨Z705,(R Z6206 u74 74),Z705,Z705⟩,⟨(R Z1843 u52 52),Z7098,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3005,Z4919⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),(R Z6482 u85 85),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z2113,Z7323,Z2113,Z2113⟩,Z3328,Z5160⟩⟩,⟨⟨⟨Z291,Z5582,Z291,Z291⟩,⟨(R u32 Z1426 32),(R Z6825 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2373,Z7616,Z2373,Z2373⟩,Z3658⟩,⟨⟨Z550,Z6020,Z550,Z550⟩,⟨(R u32 Z1636 32),(R Z6985 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4740⟩,⟨⟨Z771,Z6280,Z771,Z771⟩,⟨(R Z1946 u37 37),Z7155,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3075,Z5014⟩,⟨⟨Z1160,Z6533,Z1160,Z1160⟩,⟨Z2183,(R Z7352 u89 89),Z2183,Z2183⟩,Z3412,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5305,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z6642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2237,Z7422,Z2237,Z2237⟩,Z3465⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5697,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1486,(R Z6902 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2431 112),(R Z7671 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3761⟩,⟨⟨Z622,Z6096,Z622,Z622⟩,⟨Z1712,Z7034,Z1712,Z1712⟩,(R Z2865 u52 52),Z4775⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z6344,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z2021,(R Z7224 u74 74),Z2021,Z2021⟩,Z3181,Z5072⟩⟩,⟨⟨⟨Z182,Z5520,Z182,Z182⟩,⟨Z1313,Z6715,Z1313,Z1313⟩,⟨(R u112 Z2285 112),Z7459,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3528⟩,⟨⟨Z405,Z5746,Z405,Z405⟩,⟨(R u32 Z1534 32),Z6931,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2474 112),Z3855⟩,⟨⟨(R Z669 u69 69),Z6153,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7066,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u50 Z2961 50),Z4903⟩,⟨⟨(R Z1014 u52 52),(R Z6453 u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2071 112),(R Z7261 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3264,Z5128⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5563,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1403,Z6766,Z1403,Z1403⟩,⟨(R u101 Z2338 101),(R Z7577 u85 85),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3617⟩,⟨⟨Z519,Z5871,Z519,Z519⟩,⟨(R u32 Z1582 32),Z6968,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u116 Z2674 116),Z3877⟩,⟨⟨Z721,(R Z6224 u74 74),Z721,Z721⟩,⟨(R u116 Z1852 116),Z7105,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z3020 u51 51) u57 57),Z4926⟩,⟨⟨(R u5 Z1050 5),(R Z6489 u85 85),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z2136,Z7331,Z2136,Z2136⟩,Z3337,Z5183⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5597,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1440 96),(R Z6835 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2378 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3683⟩,⟨⟨(R Z560 u67 67),(R Z6034 u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1643 96),(R Z6991 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2795,Z4746⟩,⟨⟨Z775,Z6288,Z775,Z775⟩,⟨(R u101 Z1957 101),(R Z7179 u74 74),(R u101 Z1957 101),(R u101 Z1957 101)⟩,(R u116 Z3086 116),Z5055⟩,⟨⟨Z1172,Z6544,Z1172,Z1172⟩,⟨Z2189,Z7369,Z2189,Z2189⟩,Z3422,Z5228⟩⟩⟩,⟨⟨⟨⟨Z141,Z5353,Z141,Z141⟩,⟨(R u96 Z1236 96),Z6649,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2248 48),(R Z7427 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3503⟩,⟨⟨Z356,Z5705,Z356,Z356⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6907 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2436 112),(R Z7685 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3778⟩,⟨⟨Z634,Z6108,Z634,Z634⟩,⟨(R u50 Z1729 50),(R Z7038 u74 74),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u118 (R u116 Z2879 116) 118),Z4782⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6402 u85 85),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2038 48),(R (R Z7228 u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u118 Z3192 118),Z5091⟩⟩,⟨⟨⟨Z187,Z5526,Z187,Z187⟩,⟨(R u82 Z1348 82),(R Z6720 u89 89),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2305,Z7472,Z2305,Z2305⟩,Z3553⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5788,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1548 96),Z6936,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2478 112),Z3861⟩,⟨⟨Z677,(R Z6176 u74 74),Z677,Z677⟩,⟨Z1796,Z7073,Z1796,Z1796⟩,(R u121 Z2976 121),Z4907⟩,⟨⟨(R u82 Z1018 82),(R Z6458 u85 85),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2083,(R Z7290 u74 74),Z2083,Z2083⟩,(R u48 (R u32 Z3284 32) 48),Z5141⟩⟩,⟨⟨⟨Z262,Z5568,Z262,Z262⟩,⟨(R Z1407 u89 89),(R Z6806 u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2349 48),(R Z7587 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3632⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5964 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6973 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3882⟩,⟨⟨Z739,(R Z6245 u85 85),Z739,Z739⟩,⟨Z1866,(R Z7109 u85 85),Z1866,Z1866⟩,(R u121 Z3026 121),Z4932⟩,⟨⟨(R Z1119 u54 54),(R Z6500 u89 89),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2146,(R Z7336 u85 85),Z2146,Z2146⟩,Z3352,Z5189⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5649,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1450 96),Z6886,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2389 112),(R Z7643 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3703⟩,⟨⟨Z565,Z6042,Z565,Z565⟩,⟨(R u96 Z1647 96),Z6998,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2808 u51 51) u53 53),Z4754⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6302 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1969 118),(R Z7187 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3108,Z5059⟩,⟨⟨Z1192,Z6564,Z1192,Z1192⟩,⟨Z2209,Z7382,Z2209,Z2209⟩,Z3428,Z5247⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5414,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z6697,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2260 48),(R Z7433 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3510⟩,⟨⟨Z378,Z5712,Z378,Z378⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6915 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2460 48),(R Z7701 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3827⟩,⟨⟨Z648,(R Z6121 u85 85),Z648,Z648⟩,⟨Z1753,(R Z7050 u74 74),Z1753,Z1753⟩,(R u121 (R u113 Z2930 113) 121),Z4848⟩,⟨⟨Z967,Z6424,Z967,Z967⟩,⟨(R u48 Z2047 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3222,Z5105⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5534,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1374,Z6728,Z1374,Z1374⟩,⟨Z2318,Z7487,Z2318,Z2318⟩,Z3560⟩,⟨⟨Z478,Z5849,Z478,Z478⟩,⟨(R u96 Z1559 96),Z6943,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2483 112),Z3866⟩,⟨⟨Z681,(R (R Z6188 u74 74) u85 85),Z681,Z681⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7081,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2988,Z4913⟩,⟨⟨(R u116 Z1024 116),(R Z6468 u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7303,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z5146⟩⟩,⟨⟨⟨Z287,Z5578,Z287,Z287⟩,⟨Z1411,(R (R Z6818 u85 85) u89 89),Z1411,Z1411⟩,⟨(R u48 Z2359 48),Z7602,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3644⟩,⟨⟨Z542,Z6002,Z542,Z542⟩,⟨(R u96 Z1608 96),(R Z6980 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 Z2776 118),Z4734⟩,⟨⟨Z761,Z6253,Z761,Z761⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z7116 u85 85),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,(R u121 Z3038 121),Z4992⟩,⟨⟨(R u82 Z1138 82),(R Z6524 u89 89),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2164,(R Z7344 u89 89),Z2164,Z2164⟩,Z3392,Z5211⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5662,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1458 96),Z6891,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2404 48),(R Z7650 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3710⟩,⟨⟨Z590,(R Z6058 u89 89),Z590,Z590⟩,⟨(R u96 Z1651 96),Z7005,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2823,Z4763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6313,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z2004 101),(R Z7193 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R (R Z3127 u53 53) u57 57),Z5064⟩,⟨⟨(R Z1198 u85 85),Z6574,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2225,Z7396,Z2225,Z2225⟩,Z3437,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5280,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1216 32),Z6598,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2233,Z7416,Z2233,Z2233⟩,Z3460⟩,⟨⟨Z346,Z5689,Z346,Z346⟩,⟨Z1483,Z6899,Z1483,Z1483⟩,⟨(R u112 Z2428 112),(R Z7658 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3756⟩,⟨⟨(R Z617 u74 74),Z6088,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1656 96),Z7019,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2838 u115 115),Z4772⟩,⟨⟨(R u82 Z926 82),Z6338,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z2017 101),(R (R Z7215 u74 74) u85 85),(R u101 Z2017 101),(R u101 Z2017 101)⟩,Z3158,Z5069⟩⟩,⟨⟨⟨Z179,Z5508,Z179,Z179⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6712,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2275 112),(R Z7443 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3521⟩,⟨⟨Z392,Z5743,Z392,Z392⟩,⟨(R u32 Z1531 32),Z6925,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2471 48),Z7792,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3832⟩,⟨⟨(R Z665 u69 69),Z6132,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1763 u97 97) u114 114),Z7059,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u50 Z2957 50),Z4863⟩,⟨⟨Z989,(R (R Z6449 u85 85) u89 89),Z989,Z989⟩,⟨(R u112 Z2064 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3260,Z5122⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5540,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1394,(R Z6748 u74 74),Z1394,Z1394⟩,⟨(R u101 Z2330 101),(R Z7571 u85 85),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3613⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5865,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z6961,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R (R u50 (R Z2548 u18 18) 50) u52 52) u54 54),Z3874⟩,⟨⟨(R Z718 u74 74),(R Z6208 u74 74),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1844 u52 52),Z7100,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3006,Z4920⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),(R Z6484 u85 85),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u121 Z2119 121),Z7325,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3331,Z5173⟩⟩,⟨⟨⟨Z293,Z5583,Z293,Z293⟩,⟨(R u32 Z1430 32),(R Z6826 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2375 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3660⟩,⟨⟨Z551,Z6022,Z551,Z551⟩,⟨(R u32 Z1637 32),(R Z6988 u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4741⟩,⟨⟨Z772,Z6282,Z772,Z772⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z7175 u74 74),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R Z3077 u52 52),Z5016⟩,⟨⟨Z1161,Z6534,Z1161,Z1161⟩,⟨(R Z2184 u74 74),Z7366,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3413,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5306,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 Z1229 96),Z6644,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2238,(R (R Z7423 u85 85) u89 89),Z2238,Z2238⟩,Z3467⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5700,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1490,(R Z6904 u74 74),Z1490,Z1490⟩,⟨(R u112 Z2432 112),(R Z7672 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3762⟩,⟨⟨Z628,Z6098,Z628,Z628⟩,⟨Z1723,Z7035,Z1723,Z1723⟩,(R (R Z2866 u52 52) u54 54),Z4777⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z6346,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z2022,(R Z7225 u74 74),Z2022,Z2022⟩,(R Z3182 u54 54),Z5077⟩⟩,⟨⟨⟨Z184,Z5521,Z184,Z184⟩,⟨Z1317,Z6716,Z1317,Z1317⟩,⟨(R u112 Z2286 112),Z7460,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3531⟩,⟨⟨(R u65 Z443 65),Z5749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),Z6933,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2475 112),Z3856⟩,⟨⟨(R Z670 u69 69),Z6164,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7069,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2962,Z4904⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z6454 u85 85),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u112 Z2073 112),(R Z7262 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5132⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5564,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1404,(R Z6767 u85 85),Z1404,Z1404⟩,⟨(R u101 Z2339 101),(R Z7578 u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3618⟩,⟨⟨Z522,Z5872,Z522,Z522⟩,⟨(R u96 Z1599 96),Z6969,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3878⟩,⟨⟨(R Z723 u74 74),(R Z6229 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u116 Z1854 116),Z7106,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3021 u51 51) u57 57),Z4927⟩,⟨⟨(R u5 Z1056 5),(R Z6492 u85 85),(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2141,(R (R Z7332 u85 85) u89 89),Z2141,Z2141⟩,Z3339,Z5184⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5601,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1444 96),(R Z6836 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2385 112),(R (R Z7640 u85 85) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3697⟩,⟨⟨(R Z562 u67 67),(R Z6036 u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1644 96),Z6992,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2796,Z4749⟩,⟨⟨Z777,Z6290,Z777,Z777⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z7184 u74 74),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,(R u116 Z3092 116),Z5056⟩,⟨⟨Z1180,Z6556,Z1180,Z1180⟩,⟨Z2203,Z7379,Z2203,Z2203⟩,Z3424,Z5236⟩⟩⟩,⟨⟨⟨⟨Z158,Z5362,Z158,Z158⟩,⟨(R u96 Z1238 96),Z6690,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R Z7430 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3505⟩,⟨⟨Z359,Z5706,Z359,Z359⟩,⟨(R Z1515 u89 89),(R Z6908 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2437 112),(R Z7686 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3820⟩,⟨⟨(R u5 Z638 5),Z6110,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7040 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u121 (R u113 Z2921 113) 121),Z4819⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6404 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u118 Z3202 118),Z5097⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5528,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u82 Z1351 82),Z6721,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2311,Z7473,Z2311,Z2311⟩,Z3555⟩,⟨⟨Z471,Z5816,Z471,Z471⟩,⟨(R u96 Z1556 96),Z6937,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2479 112),Z3862⟩,⟨⟨Z678,(R (R Z6185 u74 74) u85 85),Z678,Z678⟩,⟨(R (R Z1812 u97 97) u115 115),Z7078,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u121 Z2979 121),Z4908⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),(R Z6460 u85 85),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z2084,(R Z7291 u74 74),Z2084,Z2084⟩,(R u112 (R u96 Z3300 96) 112),Z5143⟩⟩,⟨⟨⟨Z263,Z5571,Z263,Z263⟩,⟨(R Z1408 u89 89),(R Z6807 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2350 48),Z7588,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3639⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5970,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6975 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 (R Z2680 u114 114) 116),Z3883⟩,⟨⟨Z740,(R Z6246 u85 85),Z740,Z740⟩,⟨(R u101 Z1899 101),(R Z7111 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3032,Z4933⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6506 u89 89),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2156,(R Z7339 u85 85),Z2156,Z2156⟩,Z3355,Z5192⟩⟩,⟨⟨⟨Z308,Z5652,Z308,Z308⟩,⟨(R u96 Z1451 96),Z6888,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2390 112),(R Z7645 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3704⟩,⟨⟨Z567,Z6050,Z567,Z567⟩,⟨(R u96 Z1648 96),Z6999,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2809 u51 51) u53 53),Z4757⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6304 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R Z7189 u74 74),Z1977,Z1977⟩,Z3109,Z5060⟩,⟨⟨Z1193,Z6565,Z1193,Z1193⟩,⟨Z2217,Z7392,Z2217,Z2217⟩,Z3430,Z5258⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5417,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1255,Z6702,Z1255,Z1255⟩,⟨(R u48 Z2261 48),(R Z7435 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512⟩,⟨⟨Z379,Z5720,Z379,Z379⟩,⟨(R u32 Z1520 32),(R Z6916 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2462 48),(R Z7702 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3828⟩,⟨⟨Z650,(R Z6122 u85 85),Z650,Z650⟩,⟨(R (R Z1759 u97 97) u114 114),Z7053,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u121 (R u113 Z2933 113) 121),Z4854⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6438,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2048 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3223,Z5108⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5535,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1375,Z6729,Z1375,Z1375⟩,⟨(R Z2319 u37 37),Z7488,(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3561⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5852,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z6944,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2484 112),Z3868⟩,⟨⟨Z694,(R Z6193 u74 74),Z694,Z694⟩,⟨Z1818,(R Z7095 u85 85),Z1818,Z1818⟩,Z2991,Z4915⟩,⟨⟨(R u116 Z1025 116),(R Z6477 u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7320 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3320,Z5147⟩⟩,⟨⟨⟨Z288,Z5579,Z288,Z288⟩,⟨(R Z1412 u89 89),(R Z6819 u85 85),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2362 48),Z7603,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3647⟩,⟨⟨Z544,Z6004,Z544,Z544⟩,⟨(R u32 Z1629 32),(R Z6981 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 Z2780 118),Z4736⟩,⟨⟨Z762,Z6258,Z762,Z762⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z7117 u85 85),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,(R u121 Z3041 121),Z4996⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),(R Z6528 u89 89),(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z2167,(R Z7349 u89 89),Z2167,Z2167⟩,Z3394,Z5212⟩⟩,⟨⟨⟨(R Z325 u3 3),Z5671,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1466,Z6892,Z1466,Z1466⟩,⟨(R u48 Z2405 48),(R Z7651 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3715⟩,⟨⟨Z591,Z6062,Z591,Z591⟩,⟨(R u96 Z1652 96),Z7006,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2833,Z4765⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6314,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z2007 101),(R Z7198 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R (R Z3130 u53 53) u57 57),Z5065⟩,⟨⟨(R u32 Z1206 32),Z6576,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2226,Z7397,Z2226,Z2226⟩,Z3439,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5303,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1218 32),Z6640,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2235,Z7420,Z2235,Z2235⟩,Z3462⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5692,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1484,Z6900,Z1484,Z1484⟩,⟨(R u112 Z2429 112),(R Z7659 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3759⟩,⟨⟨Z618,Z6090,Z618,Z618⟩,⟨(R u96 Z1657 96),Z7020,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2839 u115 115) u117 117),Z4773⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z6340,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 Z2018 101),(R (R Z7216 u74 74) u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R Z3179 u54 54),Z5070⟩⟩,⟨⟨⟨Z180,Z5510,Z180,Z180⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨(R u112 Z2279 112),Z7457,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3524⟩,⟨⟨Z403,Z5744,Z403,Z403⟩,⟨(R u32 Z1532 32),Z6929,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2472 112),Z7794,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3852⟩,⟨⟨(R Z666 u69 69),Z6133,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1765,Z7064,Z1765,Z1765⟩,Z2958,Z4889⟩,⟨⟨Z995,(R (R Z6450 u85 85) u89 89),Z995,Z995⟩,⟨(R u112 Z2065 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3261,Z5126⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5541,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1395,(R Z6749 u74 74),Z1395,Z1395⟩,⟨(R u101 Z2332 101),(R Z7575 u85 85),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3615⟩,⟨⟨Z512,Z5868,Z512,Z512⟩,⟨(R u32 Z1580 32),Z6962,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 Z2671 116),Z3875⟩,⟨⟨(R Z719 u74 74),(R Z6220 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u116 Z1847 116),Z7103,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3009,Z4922⟩,⟨⟨Z1044,(R Z6485 u85 85),Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z7329,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333,Z5178⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5585,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1431 32),(R Z6827 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2376 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3672⟩,⟨⟨Z557,Z6026,Z557,Z557⟩,⟨(R u32 Z1639 32),(R Z6989 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u118 (R Z2786 u114 114) 118),Z4744⟩,⟨⟨Z773,Z6284,Z773,Z773⟩,⟨(R u118 (R u101 Z1953 101) 118),(R (R Z7176 u74 74) u85 85),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,(R Z3078 u52 52),Z5046⟩,⟨⟨Z1164,Z6541,Z1164,Z1164⟩,⟨(R Z2185 u74 74),Z7367,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3415,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5309,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1232 96),Z6646,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2239,(R Z7424 u85 85),Z2239,Z2239⟩,Z3498⟩,⟨⟨Z353,Z5702,Z353,Z353⟩,⟨Z1508,(R (R Z6905 u74 74) u85 85),Z1508,Z1508⟩,⟨(R u112 Z2434 112),(R Z7682 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3763⟩,⟨⟨(R u5 Z632 5),Z6100,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u50 Z1724 50),Z7036,(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u118 (R u116 Z2867 116) 118),Z4778⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z6348,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨Z2028,(R Z7226 u74 74),Z2028,Z2028⟩,(R Z3184 u54 54),Z5078⟩⟩,⟨⟨⟨Z185,Z5524,Z185,Z185⟩,⟨Z1330,Z6718,Z1330,Z1330⟩,⟨(R u112 Z2287 112),Z7470,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3534⟩,⟨⟨(R u65 Z447 65),Z5752,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),(R Z6934 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2476 112),Z3859⟩,⟨⟨Z671,(R Z6172 u74 74),Z671,Z671⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7070 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u50 Z2964 50),Z4905⟩,⟨⟨(R u82 Z1016 82),(R Z6456 u85 85),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u112 Z2074 112),(R Z7263 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5137⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5565,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1405,Z6780,Z1405,Z1405⟩,⟨(R u101 Z2341 101),(R Z7579 u89 89),(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3619⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5954,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z6971 u85 85) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3880⟩,⟨⟨Z735,(R Z6230 u74 74),Z735,Z735⟩,⟨(R u116 Z1858 116),(R (R Z7107 u85 85) u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R Z3023 u51 51) u57 57),Z4928⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6494 u89 89),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2144,(R Z7333 u85 85),Z2144,Z2144⟩,Z3341,Z5185⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5603,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1445 96),(R Z6884 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2387 112),(R (R Z7641 u85 85) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3699⟩,⟨⟨(R Z563 u67 67),Z6038,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),Z6994,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2797,Z4751⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6292,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z7185 u74 74),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,Z3101,Z5057⟩,⟨⟨Z1181,Z6557,Z1181,Z1181⟩,⟨Z2204,Z7380,Z2204,Z2204⟩,Z3425,Z5237⟩⟩⟩,⟨⟨⟨⟨Z159,Z5368,Z159,Z159⟩,⟨(R u96 Z1241 96),Z6692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2255 48),(R Z7431 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3506⟩,⟨⟨Z366,Z5707,Z366,Z366⟩,⟨(R Z1516 u85 85),(R Z6910 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2457 48),(R Z7687 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3823⟩,⟨⟨Z645,Z6112,Z645,Z645⟩,⟨Z1749,(R (R Z7041 u74 74) u85 85),Z1749,Z1749⟩,(R u121 (R u113 Z2924 113) 121),Z4828⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6408 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2044 48),(R (R Z7231 u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3207,Z5100⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5529,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6724,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2314,Z7483,Z2314,Z2314⟩,Z3557⟩,⟨⟨Z472,Z5834,Z472,Z472⟩,⟨(R u96 Z1557 96),Z6939,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2480 112),Z3863⟩,⟨⟨Z679,(R (R Z6186 u74 74) u85 85),Z679,Z679⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7079,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2984,Z4910⟩,⟨⟨Z1021,(R Z6465 u85 85),Z1021,Z1021⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7292 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u112 (R u96 Z3306 96) 112),Z5144⟩⟩,⟨⟨⟨(R Z273 u2 2),Z5574,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R Z1409 u89 89),Z6816,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2351 48),Z7590,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3641⟩,⟨⟨Z539,(R Z5981 u85 85),Z539,Z539⟩,⟨(R u96 Z1606 96),(R Z6978 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2774 118),Z3884⟩,⟨⟨Z748,(R Z6248 u85 85),Z748,Z748⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z7114 u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,Z3035,Z4936⟩,⟨⟨(R u82 Z1133 82),(R Z6508 u89 89),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2159,(R Z7340 u85 85),Z2159,Z2159⟩,Z3375,Z5198⟩⟩,⟨⟨⟨Z309,Z5658,Z309,Z309⟩,⟨(R u96 Z1452 96),(R Z6889 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2402 48),(R Z7648 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3706⟩,⟨⟨Z568,(R Z6053 u85 85),Z568,Z568⟩,⟨(R u96 Z1649 96),Z7000,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2813 u51 51) u53 53),Z4758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6308 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1996,(R (R Z7190 u74 74) u85 85),Z1996,Z1996⟩,Z3115,Z5062⟩,⟨⟨(R Z1195 u85 85),Z6566,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2223,Z7393,Z2223,Z2223⟩,Z3433,Z5259⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5459,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6704,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2269 112),(R Z7440 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3514⟩,⟨⟨Z380,Z5723,Z380,Z380⟩,⟨(R u32 Z1521 32),(R Z6920 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2464 48),(R Z7703 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3829⟩,⟨⟨Z651,(R Z6124 u85 85),Z651,Z651⟩,⟨(R Z1760 u97 97),Z7055,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 (R u113 Z2936 113) 121),Z4858⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6440,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2050 48),(R (R Z7237 u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3234,Z5114⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5537,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1376,Z6730,Z1376,Z1376⟩,⟨(R Z2320 u37 37),(R (R Z7567 u85 85) u89 89),(R Z2320 u37 37),(R Z2320 u37 37)⟩,Z3564⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5859,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z6945,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2485 112),Z3869⟩,⟨⟨Z695,(R Z6200 u74 74),Z695,Z695⟩,⟨Z1820,(R Z7096 u89 89),Z1820,Z1820⟩,(R Z2998 u114 114),Z4916⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),(R Z6480 u85 85),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z2110,(R Z7321 u89 89),Z2110,Z2110⟩,Z3324,Z5148⟩⟩,⟨⟨⟨Z289,Z5580,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z6820 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),Z7604,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3649⟩,⟨⟨Z545,Z6014,Z545,Z545⟩,⟨(R u32 Z1630 32),(R Z6982 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4737⟩,⟨⟨Z763,Z6260,Z763,Z763⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z7124 u89 89),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,(R Z3050 u115 115),Z5001⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),(R Z6530 u89 89),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨Z2176,(R Z7350 u89 89),Z2176,Z2176⟩,Z3397,Z5213⟩⟩,⟨⟨⟨Z334,Z5681,Z334,Z334⟩,⟨Z1473,Z6894,Z1473,Z1473⟩,⟨(R u48 Z2408 48),(R Z7653 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3733⟩,⟨⟨(R Z612 u74 74),Z6066,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1653 96),Z7007,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2834 u115 115) u117 117),Z4769⟩,⟨⟨(R u82 Z920 82),Z6316,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z2014 101),(R Z7199 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R (R Z3131 u53 53) u57 57),Z5066⟩,⟨⟨(R u32 Z1209 32),Z6590,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2230,(R Z7411 u85 85),Z2230,Z2230⟩,Z3451,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5304,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1219 32),Z6641,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2236,Z7421,Z2236,Z2236⟩,Z3463⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5694,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1485,(R Z6901 u74 74),Z1485,Z1485⟩,⟨(R u112 Z2430 112),(R Z7670 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3760⟩,⟨⟨Z621,Z6094,Z621,Z621⟩,⟨(R u96 Z1658 96),Z7021,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2840,Z4774⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z6342,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u101 Z2019 101),(R Z7218 u74 74),(R u101 Z2019 101),(R u101 Z2019 101)⟩,(R Z3180 u54 54),Z5071⟩⟩,⟨⟨⟨Z181,Z5517,Z181,Z181⟩,⟨Z1310,(R Z6714 u74 74),Z1310,Z1310⟩,⟨(R u112 Z2281 112),Z7458,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3525⟩,⟨⟨Z404,Z5745,Z404,Z404⟩,⟨(R u32 Z1533 32),Z6930,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2473 112),Z7796,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3854⟩,⟨⟨(R Z668 u69 69),Z6142,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1770,Z7065,Z1770,Z1770⟩,Z2959,Z4900⟩,⟨⟨Z997,(R (R Z6452 u85 85) u89 89),Z997,Z997⟩,⟨(R u112 Z2067 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3262,Z5127⟩⟩,⟨⟨⟨Z247,Z5559,Z247,Z247⟩,⟨Z1396,(R (R Z6752 u74 74) u85 85),Z1396,Z1396⟩,⟨(R u101 Z2336 101),(R Z7576 u85 85),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3616⟩,⟨⟨Z518,Z5870,Z518,Z518⟩,⟨(R u32 Z1581 32),Z6964,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u116 Z2672 116),Z3876⟩,⟨⟨(R Z720 u74 74),(R Z6221 u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1848,Z7104,Z1848,Z1848⟩,Z3018,Z4923⟩,⟨⟨(R u5 Z1045 5),(R Z6488 u85 85),(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R Z2131 u97 97),Z7330,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3335,Z5182⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5586,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1432 32),(R Z6828 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2377 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3682⟩,⟨⟨(R Z559 u67 67),Z6030,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1642 32),(R Z6990 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2787,Z4745⟩,⟨⟨Z774,Z6286,Z774,Z774⟩,⟨(R u118 (R u101 Z1956 101) 118),(R (R Z7177 u74 74) u89 89),(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,(R u116 Z3080 116),Z5053⟩,⟨⟨Z1167,Z6542,Z1167,Z1167⟩,⟨(R Z2188 u74 74),Z7368,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3418,Z5226⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5312,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u96 Z1235 96),Z6648,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2241,(R Z7425 u85 85),Z2241,Z2241⟩,Z3500⟩,⟨⟨Z354,Z5704,Z354,Z354⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6906 u74 74) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2435 112),(R Z7683 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3764⟩,⟨⟨(R u5 Z633 5),(R Z6104 u74 74),(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u50 Z1726 50),(R Z7037 u74 74),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u118 (R u116 Z2878 116) 118),Z4779⟩,⟨⟨Z936,(R Z6401 u85 85),Z936,Z936⟩,⟨(R u48 Z2035 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u118 Z3189 118),Z5083⟩⟩,⟨⟨⟨Z186,Z5525,Z186,Z186⟩,⟨(R Z1333 u18 18),(R Z6719 u85 85),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3542⟩,⟨⟨(R u65 Z450 65),Z5785,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),(R Z6935 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2477 112),Z3860⟩,⟨⟨Z676,(R Z6174 u74 74),Z676,Z676⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7071 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2965,Z4906⟩,⟨⟨(R u82 Z1017 82),(R Z6457 u85 85),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u112 Z2076 112),(R Z7288 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5139⟩⟩,⟨⟨⟨Z261,Z5567,Z261,Z261⟩,⟨Z1406,(R Z6781 u85 85),Z1406,Z1406⟩,⟨Z2344,(R Z7585 u89 89),Z2344,Z2344⟩,Z3620⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5956,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6972 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3881⟩,⟨⟨Z737,Z6244,Z737,Z737⟩,⟨(R u116 Z1860 116),(R Z7108 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3025 u51 51) u57 57),Z4930⟩,⟨⟨Z1095,(R Z6496 u89 89),Z1095,Z1095⟩,⟨Z2145,(R Z7334 u85 85),Z2145,Z2145⟩,Z3351,Z5186⟩⟩,⟨⟨⟨Z300,Z5610,Z300,Z300⟩,⟨(R u96 Z1446 96),Z6885,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2388 112),(R (R Z7642 u85 85) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3701⟩,⟨⟨(R Z564 u67 67),Z6040,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1646 96),Z6997,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2807,Z4752⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6301 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1963,(R Z7186 u74 74),Z1963,Z1963⟩,Z3105,Z5058⟩,⟨⟨Z1191,Z6560,Z1191,Z1191⟩,⟨Z2205,Z7381,Z2205,Z2205⟩,Z3427,Z5242⟩⟩⟩,⟨⟨⟨⟨Z161,Z5375,Z161,Z161⟩,⟨(R u96 Z1244 96),Z6696,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2259 48),(R Z7432 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3508⟩,⟨⟨Z377,Z5710,Z377,Z377⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6914 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2458 48),(R Z7698 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3825⟩,⟨⟨Z647,Z6120,Z647,Z647⟩,⟨Z1751,(R Z7049 u74 74),Z1751,Z1751⟩,(R u121 (R u113 Z2927 113) 121),Z4839⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6412,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2045 48),(R (R Z7234 u74 74) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3211,Z5104⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5530,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,Z6727,Z1360,Z1360⟩,⟨(R Z2317 u37 37),Z7484,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3559⟩,⟨⟨Z475,Z5837,Z475,Z475⟩,⟨(R u96 Z1558 96),Z6942,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2482 112),Z3864⟩,⟨⟨Z680,(R (R Z6187 u74 74) u85 85),Z680,Z680⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7080,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2985,Z4911⟩,⟨⟨(R u116 Z1022 116),(R Z6466 u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7295 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5145⟩⟩,⟨⟨⟨Z286,Z5576,Z286,Z286⟩,⟨(R Z1410 u89 89),Z6817,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2352 48),Z7595,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3642⟩,⟨⟨Z541,(R Z5982 u85 85),Z541,Z541⟩,⟨(R u96 Z1607 96),(R Z6979 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 Z2775 118),Z4733⟩,⟨⟨Z749,(R Z6252 u89 89),Z749,Z749⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z7115 u85 85),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R u121 Z3037 121),Z4942⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R Z6522 u89 89),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨Z2162,(R Z7341 u85 85),Z2162,Z2162⟩,Z3385,Z5203⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5661,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1456 96),(R Z6890 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2403 48),(R Z7649 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3708⟩,⟨⟨Z588,(R Z6054 u85 85),Z588,Z588⟩,⟨(R u96 Z1650 96),Z7002,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2821,Z4760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6310,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2001 u37 37),(R (R Z7191 u74 74) u89 89),(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z3121,Z5063⟩,⟨⟨(R Z1196 u85 85),Z6568,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2224,Z7395,Z2224,Z2224⟩,Z3434,Z5261⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z5501,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6706,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2273 112),(R Z7441 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3515⟩,⟨⟨Z385,Z5731,Z385,Z385⟩,⟨(R u32 Z1522 32),Z6922,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2467 48),(R Z7704 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3830⟩,⟨⟨Z656,Z6129,Z656,Z656⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7056 u85 85),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u121 (R Z2942 u89 89) 121),Z4859⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6444,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3235,Z5116⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5538,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1380,Z6735,Z1380,Z1380⟩,⟨(R u101 Z2326 101),(R Z7568 u85 85),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3579⟩,⟨⟨(R Z482 u9 9),Z5861,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1575 32),(R Z6959 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2487 112),Z3872⟩,⟨⟨Z697,(R Z6205 u74 74),Z697,Z697⟩,⟨Z1822,Z7097,Z1822,Z1822⟩,Z2999,Z4918⟩,⟨⟨(R u82 Z1029 82),(R Z6481 u85 85),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2112 121),Z7322,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326,Z5150⟩⟩,⟨⟨⟨Z290,Z5581,Z290,Z290⟩,⟨(R u32 Z1425 32),(R Z6822 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2364 48),Z7615,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3651⟩,⟨⟨Z548,Z6018,Z548,Z548⟩,⟨(R u32 Z1634 32),(R Z6983 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4739⟩,⟨⟨Z764,Z6268,Z764,Z764⟩,⟨Z1924,Z7138,Z1924,Z1924⟩,Z3052,Z5007⟩,⟨⟨Z1148,(R Z6532 u89 89),Z1148,Z1148⟩,⟨Z2179,(R Z7351 u89 89),Z2179,Z2179⟩,Z3399,Z5215⟩⟩,⟨⟨⟨Z335,Z5684,Z335,Z335⟩,⟨Z1476,Z6897,Z1476,Z1476⟩,⟨(R u48 Z2410 48),(R Z7656 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3739⟩,⟨⟨(R Z614 u74 74),Z6074,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1654 96),Z7008,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2835 u115 115) u117 117),Z4770⟩,⟨⟨(R u82 Z921 82),Z6322,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z2015 101),(R Z7200 u74 74),(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R u121 Z3150 121),Z5067⟩,⟨⟨(R u32 Z1210 32),Z6592,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2231,(R Z7412 u89 89),Z2231,Z2231⟩,Z3452,Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19764 ok19764)
