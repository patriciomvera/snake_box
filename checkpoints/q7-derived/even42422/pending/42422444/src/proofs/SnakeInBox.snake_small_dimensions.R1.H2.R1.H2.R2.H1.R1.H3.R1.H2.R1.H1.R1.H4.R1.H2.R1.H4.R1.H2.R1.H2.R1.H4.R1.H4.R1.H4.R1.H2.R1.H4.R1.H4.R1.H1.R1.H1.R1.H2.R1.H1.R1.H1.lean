import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918834390481076278) (lf 57349) (lf 57349)) (lf 16174686353) (lf 14564384969) (lf 3522841)) (node (node (lf 1171471) (lf 1080983768276009050) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 17114587355) (lf 3440993)) (node (node (lf 118209782145171) (lf 115458116829196) (lf 118209782145171) (lf 118209782145171)) (lf 181425459019851) (lf 202317723713616) (lf 734172511369134104)) (node (node (lf 31338833174565) (lf 130852890460196) (lf 31338833174565) (lf 31338833174565)) (lf 16174948557) (lf 68727731871803) (lf 1116982328389730334))) (node (node (node (lf 9463472261) (lf 1135009371618508858) (lf 9463472261) (lf 9463472261)) (lf 135801968320663) (lf 67626072694859) (lf 3326247)) (node (node (lf 1187857) (lf 9371720687753653223440) (lf 1187857) (lf 1187857)) (lf 8523341855) (lf 1810649) (lf 3277175)) (node (node (lf 14563877001) (lf 1163278) (lf 14563877001) (lf 14563877001)) (lf 14027432077) (lf 16577880275) (lf 1080953530968047640)) (node (node (lf 19998916652) (lf 9002920926362240368678) (lf 19998916652) (lf 19998916652)) (lf 1744981) (lf 14020088513050675216444) (lf 1080956280485314600))) (node (node (node (lf 1122313) (lf 963882483530252364) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 1810525) (lf 3506497)) (node (node (lf 936845489248256136) (lf 9371783754641110941742) (lf 936845489248256136) (lf 936845489248256136)) (lf 1548473) (lf 16107765928) (lf 3473789)) (node (node (lf 10551960982613777367054) (lf 9076707889463073259534) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 131405666967695) (lf 2023543) (lf 918823944650850332)) (node (node (lf 7449468943) (lf 130855440597066) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215052822) (lf 140204578889919) (lf 1135001675037114412))) (node (node (node (lf 13624270987) (lf 1144027565989544014) (lf 13624270987) (lf 13624270987)) (lf 16778756283) (lf 14832803997) (lf 3457357)) (node (node (lf 954848893111255172) (lf 8781325793804024987656) (lf 954848893111255172) (lf 954848893111255172)) (lf 117661167575234) (lf 1957999) (lf 783715955024183312)) (node (node (lf 3020201989) (lf 115458787917846) (lf 3020201989) (lf 3020201989)) (lf 1712209) (lf 1144050661371592886) (lf 774708756708950046)) (node (node (lf 7583703087) (lf 7748542346939895201862) (lf 7583703087) (lf 7583703087)) (lf 9076798002144061571222) (lf 3482023) (lf 1135002774548742190)))) (node (node (node (node (lf 1204357) (lf 981884785264377910) (lf 1204357) (lf 1204357)) (lf 12416622757) (lf 16711885013) (lf 3391773)) (node (node (lf 43433863667727) (lf 1144034163059310682) (lf 43433863667727) (lf 43433863667727)) (lf 16980091053) (lf 14967038111) (lf 3211631)) (node (node (lf 963870386017198226) (lf 6124994650483552600078) (lf 963870386017198226) (lf 963870386017198226)) (lf 8634004080183119200394) (lf 1974511) (lf 878296495538143256)) (node (node (lf 11879653543) (lf 9224317882944665042980) (lf 11879653543) (lf 11879653543)) (lf 16174948497) (lf 140204713140411) (lf 783718705078321192))) (node (node (node (lf 11074117765) (lf 927851485340483656) (lf 11074117765) (lf 11074117765)) (lf 1107986675685179542) (lf 121510733439179) (lf 3195179)) (node (node (lf 10035389090457605750796) (lf 7895918115857467949080) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325179) (lf 1925315) (lf 3449251)) (node (node (lf 6107389981) (lf 135249460641806) (lf 6107389981) (lf 6107389981)) (lf 61028197556295) (lf 68727597867093) (lf 734173611149213724)) (node (node (lf 4094009381) (lf 1622086) (lf 4094009381) (lf 4094009381)) (lf 14832804051) (lf 139105067245789) (lf 783720904101576748))) (node (node (node (lf 40134926082057) (lf 1135019267223158860) (lf 40134926082057) (lf 40134926082057)) (lf 12416622761) (lf 6241820749) (lf 3227975)) (node (node (lf 5570224147) (lf 9298122893429356281928) (lf 5570224147) (lf 5570224147)) (lf 1630403) (lf 1925323) (lf 3383707)) (node (node (lf 122058542669974) (lf 90170020102166) (lf 122058542669974) (lf 122058542669974)) (lf 122609439694991) (lf 69826975031351) (lf 954852741669879836)) (node (node (lf 105015105872015) (lf 135254024044626) (lf 105015105872015) (lf 105015105872015)) (lf 135804250415303) (lf 1148555360443678942) (lf 837765199141748782))) (node (node (node (lf 42334217707533) (lf 1080980469741125716) (lf 42334217707533) (lf 42334217707533)) (lf 4094124077) (lf 9298154428528259072156) (lf 3227987)) (node (node (lf 30238650343447) (lf 115457848393736) (lf 30238650343447) (lf 30238650343447)) (lf 12101460473106039095304) (lf 69826438094895) (lf 900809545336029200)) (node (node (lf 810742502000967812) (lf 137449020801046) (lf 810742502000967812) (lf 810742502000967812)) (lf 5436465169) (lf 1693419988264353848) (lf 837759151492251678)) (node (node (lf 3288670225) (lf 9224317901636362715206) (lf 3288670225) (lf 3288670225)) (lf 1777753) (lf 3244303) (lf 900818892459933748)))) (node (node (node (node (lf 1597579) (lf 1144014371850010678) (lf 1597579) (lf 1597579)) (lf 1098981675520925860) (lf 16711884953) (lf 3440927)) (node (node (lf 96217938927759) (lf 1144046257687216240) (lf 96217938927759) (lf 96217938927759)) (lf 4228341807) (lf 778333) (lf 3342703)) (node (node (lf 1261056275853262856) (lf 7748308128972945932302) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 51132458688525) (lf 16175194289) (lf 819744752580083736)) (node (node (lf 101716168319113) (lf 130853024677926) (lf 101716168319113) (lf 101716168319113)) (lf 1522266157846528083) (lf 140204578660539) (lf 900812295390167080))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (lf 3825655849) (lf 138003676356819) (lf 3326251)) (node (node (lf 97316511015053) (lf 7896107269240841109532) (lf 97316511015053) (lf 97316511015053)) (lf 12819226783) (lf 133056612024482) (lf 3244411)) (node (node (lf 1286173) (lf 130851414065166) (lf 1286173) (lf 1286173)) (lf 100948774286038799349235726) (lf 68727329169461) (lf 783715955829489692)) (node (node (lf 12684992677) (lf 1998964) (lf 12684992677) (lf 12684992677)) (lf 1098999269854716114) (lf 1139548161054572732) (lf 900827139401121836))) (node (node (node (lf 110512261243017) (lf 954876383787122766) (lf 110512261243017) (lf 110512261243017)) (lf 16711622825) (lf 6241755165) (lf 3457353)) (node (node (lf 14161207443) (lf 78074452492296) (lf 14161207443) (lf 14161207443)) (lf 47834058006599) (lf 16980517069) (lf 3506559)) (node (node (lf 1368227) (lf 7305658333195195957270) (lf 1368227) (lf 1368227)) (lf 131405532684431) (lf 140204444672215) (lf 981874339434151964)) (node (node (lf 855780697969049742) (lf 137455463252086) (lf 855780697969049742) (lf 855780697969049742)) (lf 135804116164807) (lf 3195139) (lf 918841538044854318))) (node (node (node (lf 95118293082253) (lf 1144030864524427348) (lf 95118293082253) (lf 95118293082253)) (lf 8389107765) (lf 6376054863) (lf 3391829)) (node (node (lf 47830836371475) (lf 6051171644292049518604) (lf 47830836371475) (lf 47830836371475)) (lf 119310502125705) (lf 140203907735727) (lf 963859940119330832)) (node (node (lf 1324087979945549830) (lf 9076707893861119770646) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 7583965257) (lf 16712130745) (lf 918823944785068062)) (node (lf 11879702697) (lf 5973401625) (lf 3440913) (lf 981883685752750132)))) (node (node (node (node (lf 1089541) (lf 981886984287633466) (lf 1089541) (lf 1089541)) (lf 11437512784544570728486) (lf 67626206978123) (lf 3211559)) (node (node (lf 783713206245908618) (lf 5829855753602429288464) (lf 783713206245908618) (lf 783713206245908618)) (lf 4228309023) (lf 1585318752055656528) (lf 3482023)) (node (node (lf 10268893321) (lf 91268994875406) (lf 10268893321) (lf 10268893321)) (lf 114912724082829) (lf 16577896691) (lf 927831143637172248)) (node (node (lf 12416524425) (lf 134151559610406) (lf 12416524425) (lf 12416524425)) (lf 8043744303020015894674) (lf 9372081034555501134010) (lf 927833893154439208))) (node (node (node (lf 4764852231) (lf 1135017068199903304) (lf 4764852231) (lf 4764852231)) (lf 3825639449) (lf 1126021967399051474) (lf 3375425)) (node (node (lf 114908697043081) (lf 6715398556030482104350) (lf 114908697043081) (lf 114908697043081)) (lf 1441185969646010416) (lf 16174882985) (lf 3375485)) (node (node (lf 14832607389) (lf 8781541969884674048014) (lf 14832607389) (lf 14832607389)) (lf 131405666967755) (lf 1135043461982863572) (lf 878301993364799516)) (node (node (lf 1433647) (lf 115462009143366) (lf 1433647) (lf 1433647)) (lf 47834326425623) (lf 14093884496544365527102) (lf 963877534184423468))) (node (node (node (lf 900812294652502148) (lf 1080977171206242382) (lf 900812294652502148) (lf 900812294652502148)) (lf 516155) (lf 16980353243) (lf 3293515)) (node (node (lf 14295474329) (lf 82472499068936) (lf 14295474329) (lf 14295474329)) (lf 1468220762757849094) (lf 138554573144268) (lf 734172510832263184)) (node (node (lf 3020234789) (lf 9076545764274534137878) (lf 3020234789) (lf 3020234789)) (lf 8781587041621250719886) (lf 140204310192311) (lf 1134996726765027356)) (node (node (lf 1071961176664227982) (lf 137452510462026) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804653068439) (lf 3318163) (lf 963865988708352046))) (node (node (node (lf 6346382602072256233604) (lf 1135024764781297750) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685107381) (lf 6375989279) (lf 3424599)) (node (node (lf 100615985504407) (lf 82472767504396) (lf 100615985504407) (lf 100615985504407)) (lf 1663051) (lf 1080995317913600174) (lf 1116982327450206224)) (node (node (lf 100066833784994) (lf 115459727441956) (lf 100066833784994) (lf 100066833784994)) (lf 14027448521) (lf 1121531563521802424) (lf 963859941058854942)) (node (lf 11879686289) (lf 8120901705) (lf 3408153) (lf 1144013272338382900))))) (node (node (node (node (node (lf 155653) (lf 918841538581725238) (lf 155653) (lf 155653)) (lf 1482805) (lf 16711885015) (lf 3277083)) (node (node (lf 25840603766799) (lf 1080983770423492698) (lf 25840603766799) (lf 25840603766799)) (lf 12685058205) (lf 14967070879) (lf 3473761)) (node (node (lf 118209782210711) (lf 135249326424076) (lf 118209782210711) (lf 118209782210711)) (lf 120410416455883) (lf 202317723713584) (lf 734173610880778264)) (node (node (lf 22542605918217) (lf 7453376408669798318116) (lf 22542605918217) (lf 22542605918217)) (lf 14027432081) (lf 1702429936633724986) (lf 1134996726899245086))) (node (node (node (lf 1122437) (lf 1135014320964337722) (lf 1122437) (lf 1122437)) (lf 855785096552431766) (lf 6107586635) (lf 3424553)) (node (node (lf 9346855575561) (lf 9371729694952907980816) (lf 9346855575561) (lf 9346855575561)) (lf 12819325111) (lf 1810641) (lf 3342711)) (node (node (lf 972878684850667656) (lf 108861181181966) (lf 972878684850667656) (lf 972878684850667656)) (lf 14832738445) (lf 16846315731) (lf 1116982327987077144)) (node (node (lf 19998916654) (lf 9224281855247157641254) (lf 19998916654) (lf 19998916654)) (lf 12544308438262711230546) (lf 1711436586065559612) (lf 1116985077504344104))) (node (node (node (lf 22541666230281) (lf 981896879892283468) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 6241869909) (lf 3522881)) (node (node (lf 936845489248239752) (lf 8043735281518988918842) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548465) (lf 16644636840) (lf 3506557)) (node (node (lf 122606218043535) (lf 9076743918260092289038) (lf 122606218043535) (lf 122606218043535)) (lf 122609439695047) (lf 69827109511255) (lf 918841536836894748)) (node (node (lf 61026049777679) (lf 135253487173706) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748167) (lf 140204578824415) (lf 1144008874291871788))) (node (node (node (lf 1155085) (lf 963886879429279828) (lf 1155085) (lf 1155085)) (lf 16778772667) (lf 16980353229) (lf 3359055)) (node (node (lf 954862087250788484) (lf 9224047651573859532808) (lf 954862087250788484) (lf 954862087250788484)) (lf 117661570228418) (lf 69826572574799) (lf 810737552788455440)) (node (node (lf 99517413531813) (lf 130851950936086) (lf 99517413531813) (lf 99517413531813)) (lf 5436465229) (lf 1144050111280234678) (lf 783715955963707422)) (node (node (lf 3288703017) (lf 9002920943954426413126) (lf 3288703017) (lf 3288703017)) (lf 9076770979996205891734) (lf 3514795) (lf 1144009973803499566)))) (node (node (node (node (lf 1335429) (lf 1080963977066709046) (lf 1335429) (lf 1335429)) (lf 12685058213) (lf 14564368537) (lf 3440925)) (node (node (lf 9961593105863934074886) (lf 1117024659922944112) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16980091037) (lf 17114587343) (lf 3244399)) (node (node (lf 963870386419859607) (lf 82472901722126) (lf 963870386419859607) (lf 963870386419859607)) (lf 8634058123378647646346) (lf 16175194321) (lf 783715955561054232)) (node (node (lf 12416524455) (lf 1359910) (lf 12416524455) (lf 12416524455)) (lf 8855378520966094717072) (lf 139105067229403) (lf 810740302842593320))) (node (node (node (lf 1351813) (lf 954873083104755784) (lf 1351813) (lf 1351813)) (lf 1107989974220062870) (lf 138003542139091) (lf 3244331)) (node (node (lf 10035389090457605750792) (lf 7895981166252251250712) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819292335) (lf 1925283) (lf 3473785)) (node (node (lf 3959676947) (lf 137448483930126) (lf 3959676947) (lf 3959676947)) (lf 43435743043599) (lf 68727597867061) (lf 878288799225069596)) (node (node (lf 3020201997) (lf 1654858) (lf 3020201997) (lf 3020201997)) (lf 16443416787) (lf 139105067245757) (lf 810742501865848876))) (node (node (node (lf 92918464454789) (lf 1135019269370642508) (lf 92918464454789) (lf 92918464454789)) (lf 12416622745) (lf 8389369941) (lf 3293511)) (node (node (lf 679955) (lf 9298113888429124780108) (lf 679955) (lf 679955)) (lf 1663171) (lf 16846282987) (lf 3408255)) (node (node (lf 122058542669966) (lf 8781388851895389683734) (lf 122058542669966) (lf 122058542669966)) (lf 131405532717199) (lf 1684415537923154006) (lf 954870333855924252)) (node (node (lf 131404458746023) (lf 135255903092846) (lf 131404458746023) (lf 131404458746023)) (lf 119311441649815) (lf 1148555360443547838) (lf 900815593925050414))) (node (node (node (lf 42334217805837) (lf 1117009266760155220) (lf 42334217805837) (lf 42334217805837)) (lf 4094124061) (lf 1826911) (lf 3277139)) (node (node (lf 47830836387863) (lf 130851011411976) (lf 47830836387863) (lf 47830836387863)) (lf 14027399367) (lf 1648379043718479918) (lf 918823943845543952)) (node (node (lf 1368103) (lf 108861718052886) (lf 1368103) (lf 1368103)) (lf 5436448841) (lf 1693419988130136120) (lf 878304192522305566)) (node (node (lf 7583703081) (lf 9076743951245441122378) (lf 7583703081) (lf 7583703081)) (lf 5973401685) (lf 3293455) (lf 927840490224205876)))) (node (node (node (node (lf 1335443) (lf 900822190994817082) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 1794139) (lf 3473695)) (node (node (lf 113810124972175) (lf 1135043456478969976) (lf 113810124972175) (lf 113810124972175)) (lf 4228341791) (lf 778321) (lf 3375473)) (node (node (lf 1261056277933662230) (lf 8781325797102559870990) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12249052440094493458444) (lf 1974481) (lf 837759151089598488)) (node (node (lf 12416524453) (lf 134151559610406) (lf 12416524453) (lf 12416524453)) (lf 1522266157712302098) (lf 138005018534075) (lf 900827139132686376))) (node (node (node (lf 4764803079) (lf 981894680869027912) (lf 4764803079) (lf 4764803079)) (lf 3825655833) (lf 138003676356811) (lf 3424565)) (node (node (lf 114908697059469) (lf 7822338307344378200092) (lf 114908697059469) (lf 114908697059469)) (lf 17114325167) (lf 958501) (lf 3277179)) (node (node (lf 1279072875734867980) (lf 134149948997646) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 100949364644900102929465358) (lf 139104933028053) (lf 878297595318222876)) (node (node (lf 11611185293) (lf 2015350) (lf 11611185293) (lf 11611185293)) (lf 1761367) (lf 2089087) (lf 918828892922937388))) (node (node (node (lf 756688309946753156) (lf 963883580894396494) (lf 756688309946753156) (lf 756688309946753156)) (lf 16711622809) (lf 8389369885) (lf 3539273)) (node (node (lf 12147957907) (lf 78074452492296) (lf 12147957907) (lf 12147957907)) (lf 47834057990151) (lf 16980517037) (lf 3539327)) (node (node (lf 1351717) (lf 7453232285785140805654) (lf 1351717) (lf 1351717)) (lf 131406606491791) (lf 140204444672183) (lf 1080953531236483100)) (node (node (lf 1071961176731410598) (lf 111063962566726) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 118211661586583) (lf 3227907) (lf 927837191689322542))) (node (node (node (lf 112710479126669) (lf 981902377450422358) (lf 112710479126669) (lf 112710479126669)) (lf 4094009373) (lf 8523604055) (lf 3424597)) (node (node (lf 47832446984211) (lf 78074720927756) (lf 47832446984211) (lf 47832446984211)) (lf 13490512009) (lf 140203773255855) (lf 981874338628845584)) (node (node (lf 1324087980348203014) (lf 91270471270436) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 5436416017) (lf 16712114393) (lf 927831144039825438)) (node (lf 11879702673) (lf 5973385289) (lf 3457297) (lf 1080962877555081268)))) (node (node (node (node (lf 872488965) (lf 981891933633462330) (lf 872488965) (lf 872488965)) (lf 135802102669479) (lf 6241869899) (lf 3227943)) (node (node (lf 927828394321764490) (lf 6420151563962208682000) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341879) (lf 1827037) (lf 3506545)) (node (node (lf 14563877015) (lf 7305658328797149446158) (lf 14563877015) (lf 14563877015)) (lf 14832738507) (lf 16846332147) (lf 954852741401444376)) (node (node (lf 6789194545579406164104) (lf 7748524314949199642662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8929188018558074372242) (lf 9298289549712696230074) (lf 954855490918711336))) (node (node (node (lf 2617434119) (lf 1135017070347386952) (lf 2617434119) (lf 2617434119)) (lf 8120639541) (lf 1126021967399051466) (lf 3408193)) (node (node (lf 114910844559497) (lf 8043618172535514284062) (lf 114910844559497) (lf 114910844559497)) (lf 1564861) (lf 16711753897) (lf 3391869)) (node (node (lf 120958896808076) (lf 9076689875064563744782) (lf 120958896808076) (lf 120958896808076)) (lf 114912858300559) (lf 1135043461982863540) (lf 837759151358033948)) (node (node (lf 3288719399) (lf 130855172161606) (lf 3288719399) (lf 3288719399)) (lf 65426781003799) (lf 14093884494345342271550) (lf 981879287706239020))) (node (node (node (lf 900812294652559497) (lf 1117005968225271886) (lf 900812294652559497) (lf 900812294652559497)) (lf 1007675) (lf 14832853149) (lf 3342667)) (node (node (lf 14295670937) (lf 82472499068936) (lf 14295670937) (lf 14295670937)) (lf 118211393167559) (lf 138554573144236) (lf 734173610343907344)) (node (node (lf 3557105701) (lf 1228822) (lf 3557105701) (lf 3557105701)) (lf 8781650092566125297806) (lf 1144050661371822294) (lf 1135014318951071772)) (node (node (lf 1450033) (lf 137453047332946) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 3326211) (lf 981880387217866798))) (node (node (node (lf 7526974222789667537028) (lf 1135024766928781398) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12685107373) (lf 8523603999) (lf 3318163)) (node (node (lf 118208171548823) (lf 91268860657676) (lf 118208171548823) (lf 118208171548823)) (lf 50033081294923) (lf 1144046262788145326) (lf 1134996725959720976)) (node (node (lf 100067236438178) (lf 130852890460196) (lf 100067236438178) (lf 100067236438178)) (lf 16174948559) (lf 2056315) (lf 963877533244899358)) (node (lf 16174686381) (lf 5973286937) (lf 3424537) (lf 837769597188259894))))) (node (node (node (node (node (lf 155655) (lf 927841589735833654) (lf 155655) (lf 155655)) (lf 1387172460931514421) (lf 14564384921) (lf 3293467)) (node (node (lf 43432789811215) (lf 1117012565295038554) (lf 43432789811215) (lf 43432789811215)) (lf 16980091061) (lf 14967038159) (lf 3490145)) (node (node (lf 819742003801809042) (lf 137448349712396) (lf 819742003801809042) (lf 819742003801809042)) (lf 8634058124478226456770) (lf 1657386792661942320) (lf 756694357796782104)) (node (node (lf 10920724719606218129416) (lf 7748542328248197529636) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 16174948553) (lf 140204713140467) (lf 1135014319085289502))) (node (node (node (lf 11074084997) (lf 1144016570873266234) (lf 11074084997) (lf 11074084997)) (lf 1107989974287311014) (lf 8255135827) (lf 3457321)) (node (node (lf 10035244958226898321416) (lf 6420178589958019465240) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819325103) (lf 1777873) (lf 3408249)) (node (node (lf 3959676957) (lf 111060204470286) (lf 3959676957) (lf 3959676957)) (lf 990906280989769868) (lf 2007157) (lf 1134996726496591896)) (node (node (lf 1417261) (lf 9076743931454231822374) (lf 1417261) (lf 1417261)) (lf 1531287651155116117) (lf 1711436585662906428) (lf 1134999476013858856))) (node (node (node (lf 40133852274697) (lf 1080976071694614604) (lf 40133852274697) (lf 40133852274697)) (lf 12416639129) (lf 6241869901) (lf 3547567)) (node (node (lf 1204243) (lf 9150566947541339553850) (lf 1204243) (lf 1204243)) (lf 1515697) (lf 1958123) (lf 3539325)) (node (node (lf 122608365592727) (lf 9076870019049658892302) (lf 122608365592727) (lf 122608365592727)) (lf 131405532717255) (lf 69827109511223) (lf 927831143905607708)) (node (node (lf 97318524477583) (lf 130855977467986) (lf 97318524477583) (lf 97318524477583)) (lf 135804250415315) (lf 140204578824383) (lf 810743601377476654))) (node (node (node (lf 24740957921293) (lf 963886881576763476) (lf 24740957921293) (lf 24740957921293)) (lf 1548349) (lf 14832738461) (lf 3457359)) (node (node (lf 954862087519223940) (lf 91268592222216) (lf 954862087519223940) (lf 954862087519223940)) (lf 1646665) (lf 69826572574767) (lf 819744752043212816)) (node (node (lf 774711505958748292) (lf 134150485868566) (lf 774711505958748292) (lf 774711505958748292)) (lf 5436465225) (lf 2039929) (lf 810737553727979550)) (node (node (lf 3288702993) (lf 9076707920249398837318) (lf 3288702993) (lf 3288702993)) (lf 9076798002144061472918) (lf 3547567) (lf 819754099167117364)))) (node (node (node (node (lf 1204363) (lf 1116992774085738550) (lf 1204363) (lf 1204363)) (lf 16443220149) (lf 16711885001) (lf 3490077)) (node (node (lf 9961593105864873598982) (lf 1135039058432458864) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1564735) (lf 14966972575) (lf 3285391)) (node (node (lf 963870386419851410) (lf 7305586271203111387150) (lf 963870386419851410) (lf 963870386419851410)) (lf 8634058124478159274122) (lf 16175194289) (lf 878297595049787416)) (node (node (lf 11342766217) (lf 108862791794726) (lf 11342766217) (lf 11342766217)) (lf 1728595) (lf 139105067032763) (lf 819747502097350696))) (node (node (node (lf 1006706695) (lf 954873085252239432) (lf 1006706695) (lf 1006706695)) (lf 1515577) (lf 138003542139083) (lf 3260715)) (node (node (lf 10035389090457605734408) (lf 7600842268271616311320) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819292319) (lf 1990819) (lf 3506553)) (node (node (lf 6107389983) (lf 108861181181966) (lf 6107389983) (lf 6107389983)) (lf 61028197556239) (lf 66528305913909) (lf 756694358065217564)) (node (node (lf 11879686309) (lf 1720402) (lf 11879686309) (lf 11879686309)) (lf 16443449557) (lf 16980598973) (lf 819749701120606252))) (node (node (node (lf 92919001391241) (lf 1144026466477916236) (lf 92919001391241) (lf 92919001391241)) (lf 16711622837) (lf 6241820701) (lf 3342663)) (node (node (lf 1237139) (lf 5534662808028219293704) (lf 1237139) (lf 1237139)) (lf 1728707) (lf 16040943819) (lf 3441023)) (node (node (lf 999903581552427150) (lf 91269531746326) (lf 999903581552427150) (lf 999903581552427150)) (lf 131406606491847) (lf 1684415537855774774) (lf 963859940924637212)) (node (node (lf 131403384938639) (lf 135256305746036) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415255) (lf 1148555359906676926) (lf 900827139535339566))) (node (node (node (lf 95117487743115) (lf 1135023665269669972) (lf 95117487743115) (lf 95117487743115)) (lf 8389107771) (lf 6376087639) (lf 3293523)) (node (node (lf 47832447000599) (lf 135249057988616) (lf 47832447000599) (lf 47832447000599)) (lf 114912455614601) (lf 1648386740299874350) (lf 927831143100301328)) (node (node (lf 30239724216359) (lf 135249997512726) (lf 30239724216359) (lf 30239724216359)) (lf 7583965261) (lf 16712130805) (lf 900809546275553310)) (node (lf 7583703057) (lf 5973401673) (lf 3375377) (lf 954862087988478004)))) (node (node (node (node (lf 1597587) (lf 927843788759089210) (lf 1597587) (lf 1597587)) (lf 65424767508519) (lf 51133398278219) (lf 3490079)) (node (node (lf 113811198713999) (lf 1144050655733727352) (lf 113811198713999) (lf 113811198713999)) (lf 8523341883) (lf 761945) (lf 3441009)) (node (node (lf 10330573028832560988168) (lf 90169483231246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1495245659191222284) (lf 1974449) (lf 878304192119652376)) (node (node (lf 11342749833) (lf 135251071254566) (lf 11342749833) (lf 11342749833)) (lf 1522266157846519826) (lf 138004481663163) (lf 918826693899681832))) (node (node (node (lf 1543626759) (lf 1080973872671359048) (lf 1543626759) (lf 1543626759)) (lf 8120639543) (lf 138003407855819) (lf 3522871)) (node (node (lf 114908697059465) (lf 9298077833243826683932) (lf 114908697059465) (lf 114908697059465)) (lf 17114325151) (lf 16712081609) (lf 3309947)) (node (node (lf 12684861581) (lf 135249460641806) (lf 12684861581) (lf 12684861581)) (lf 100949364644900102929432590) (lf 139104933028021) (lf 810737553593761820)) (node (node (lf 12684992653) (lf 2048122) (lf 12684992653) (lf 12684992653)) (lf 48934106488855) (lf 69827243729007) (lf 927848737165393964))) (node (node (node (lf 900803498022609028) (lf 963883583041880142) (lf 900803498022609028) (lf 900803498022609028)) (lf 9150418326558640242840) (lf 14832853205) (lf 3195211)) (node (node (lf 12147990675) (lf 7305550239107557474312) (lf 12147990675) (lf 12147990675)) (lf 1468216364308684806) (lf 16174915757) (lf 734170311808974864)) (node (node (lf 29140078370853) (lf 7748380190965030502422) (lf 29140078370853) (lf 29140078370853)) (lf 8781650092566125297862) (lf 136905775308983) (lf 1080971123422527516)) (node (node (lf 1071953480082833550) (lf 115462009143366) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 135804116164759) (lf 3260675) (lf 927848737299611694))) (node (node (node (lf 112711552868493) (lf 1080981569252753494) (lf 112711552868493) (lf 112711552868493)) (lf 8389107757) (lf 6376054815) (lf 3359063)) (node (node (lf 47830836371463) (lf 7305550241306580729868) (lf 47830836371463) (lf 47830836371463)) (lf 14027399305) (lf 1144046262788374734) (lf 981891930814890000)) (node (node (lf 100617059377319) (lf 7453232293481722200100) (lf 100617059377319) (lf 100617059377319)) (lf 7583965201) (lf 16712114361) (lf 954852741804097566)) (node (lf 16174686383) (lf 8120901717) (lf 3490065) (lf 1116991674574110772)))) (node (node (node (node (lf 2483101701) (lf 1080966176089964602) (lf 2483101701) (lf 2483101701)) (lf 135802505322663) (lf 52232909905995) (lf 3260711)) (node (node (lf 927837190414786698) (lf 7600743184681767469072) (lf 927837190414786698) (lf 927837190414786698)) (lf 4228243487) (lf 1827033) (lf 3539313)) (node (node (lf 119307280507017) (lf 7453232281387094294542) (lf 119307280507017) (lf 119307280507017)) (lf 121509793849485) (lf 16443662547) (lf 963859940656201752)) (node (node (lf 3959808045) (lf 9076689888258703278118) (lf 3959808045) (lf 3959808045)) (lf 8929206032956583854226) (lf 9372076526007534436538) (lf 963862690173468712))) (node (node (node (lf 4764917767) (lf 1144024267454660680) (lf 4764917767) (lf 4764917767)) (lf 3825541145) (lf 1126020867820241098) (lf 3440961)) (node (node (lf 936828446616682632) (lf 6863008546213539004462) (lf 936828446616682632) (lf 936828446616682632)) (lf 1564857) (lf 16644964552) (lf 3416479)) (node (node (lf 1302559) (lf 7748542316153569624078) (lf 1302559) (lf 1302559)) (lf 131405666967751) (lf 1117027414004367540) (lf 900809546141335580)) (node (node (lf 3154436111) (lf 134153707094086) (lf 3154436111) (lf 3154436111)) (lf 65426780905495) (lf 140204578889967) (lf 1080958479508570156))) (node (node (node (lf 9597722763) (lf 1135020366734786638) (lf 9597722763) (lf 9597722763)) (lf 12752224443) (lf 14832804045) (lf 3391821)) (node (node (lf 14295670941) (lf 7305586267904576503816) (lf 14295670941) (lf 14295670941)) (lf 963883583378350274) (lf 131957100478636) (lf 756694357259911184)) (node (node (lf 2751766533) (lf 108861718052886) (lf 2751766533) (lf 2751766533)) (lf 8781650092566125265038) (lf 1144050661371822262) (lf 1144003926019784732)) (node (node (lf 3288719401) (lf 134156391448686) (lf 3288719401) (lf 3288719401)) (lf 9076798002144061571270) (lf 3350935) (lf 1080959579020197934))) (node (node (node (lf 7527046280383705464964) (lf 1144031964036055126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12685107357) (lf 14967070935) (lf 3375457)) (node (node (lf 118209782161559) (lf 1146892) (lf 118209782161559) (lf 118209782161559)) (lf 181424653697099) (lf 1144045712696787118) (lf 1135014318145765392)) (node (node (lf 1384489) (lf 135250937036836) (lf 1384489) (lf 1384489)) (lf 14027448465) (lf 69827377979483) (lf 981874339568369694)) (node (lf 11879653521) (lf 8120901657) (lf 3473689) (lf 900819991971561526))))) (node (node (node (node (node (lf 141838207991812) (lf 963870386754863158) (lf 141838207991812) (lf 141838207991812)) (lf 11363716799950966136868) (lf 14564368585) (lf 3326235)) (node (node (lf 43433863553039) (lf 1135026963804553306) (lf 43433863553039) (lf 43433863553039)) (lf 12684992669) (lf 17114587351) (lf 3514795)) (node (node (lf 963857191877664914) (lf 134149814779916) (lf 963857191877664914) (lf 963857191877664914)) (lf 8043708269824413548682) (lf 202317723467824) (lf 774708756306296856)) (node (node (lf 11342766245) (lf 9224281854147646013476) (lf 11342766245) (lf 11342766245)) (lf 14027399313) (lf 140204713140443) (lf 1144003926154002462))) (node (node (node (lf 1155205) (lf 918844286085726280) (lf 1155205) (lf 1155205)) (lf 1107989974287310998) (lf 8255135819) (lf 3522857)) (node (node (lf 10035389073414974177288) (lf 7600770210677578252312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819325087) (lf 122060556402896) (lf 3424633)) (node (node (lf 6107160605) (lf 130851414065166) (lf 6107160605) (lf 6107160605)) (lf 1695823) (lf 8389599349) (lf 1144003925751349272)) (node (node (lf 3288703013) (lf 9224317884044176670758) (lf 3288703013) (lf 3288703013)) (lf 14564368595) (lf 16980599029) (lf 1144006675268616232))) (node (node (node (lf 40134926016521) (lf 1117004868713644108) (lf 40134926016521) (lf 40134926016521)) (lf 16711622839) (lf 8389369947) (lf 3211591)) (node (node (lf 188435) (lf 9298140900131284402234) (lf 188435) (lf 188435)) (lf 104466222612656) (lf 2056427) (lf 3359103)) (node (node (lf 122056462221454) (lf 9224480000436622770190) (lf 122056462221454) (lf 122056462221454)) (lf 113813078204559) (lf 66528440148023) (lf 927848736091652124)) (node (node (lf 131403519221903) (lf 134154512400466) (lf 131403519221903) (lf 131403519221903)) (lf 119311441748119) (lf 140204578693311) (lf 819750800632234030))) (node (node (node (lf 42333143965709) (lf 981901277938794580) (lf 42333143965709) (lf 42333143965709)) (lf 4094124085) (lf 16980353181) (lf 3195219)) (node (node (lf 1237015) (lf 1114120) (lf 1237015) (lf 1237015)) (lf 12101460473106039095304) (lf 62129856700463) (lf 837759150552727568)) (node (node (lf 810740302977712260) (lf 135249997512726) (lf 810740302977712260) (lf 810740302977712260)) (lf 7583965263) (lf 13872496543863466033208) (lf 819744752982736926)) (node (node (lf 7583703085) (lf 9224281872839343685702) (lf 7583703085) (lf 7583703085)) (lf 9076798001593970114710) (lf 3211535) (lf 837768497676632116)))) (node (node (node (node (lf 1335435) (lf 1135007172595253302) (lf 1335435) (lf 1335435)) (lf 16443154597) (lf 14564270233) (lf 3359007)) (node (node (lf 113809185431691) (lf 1135039060579942512) (lf 113809185431691) (lf 113809185431691)) (lf 4228341815) (lf 17114587295) (lf 3309935)) (node (node (lf 1253401) (lf 7453160223793056235534) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 16175194321) (lf 810737553325326360)) (node (node (lf 11879653541) (lf 115459861659686) (lf 11879653541) (lf 11879653541)) (lf 50033618231379) (lf 140204578857179) (lf 837761900606865448))) (node (node (node (lf 1543577607) (lf 963880282359513160) (lf 1543577607) (lf 1543577607)) (lf 3825655861) (lf 122610245066955) (lf 3309867)) (node (node (lf 79724190736521) (lf 7896134288639582126104) (lf 79724190736521) (lf 79724190736521)) (lf 17114325175) (lf 1597603) (lf 3219847)) (node (node (lf 1270064576834289682) (lf 111060204470286) (lf 1270064576834289682) (lf 1270064576834289682)) (lf 61028197523471) (lf 8389566549) (lf 774708756574732316)) (node (node (lf 11879686285) (lf 1949806) (lf 11879686285) (lf 11879686285)) (lf 16443482325) (lf 16980549853) (lf 837764099630121004))) (node (node (node (lf 110511187435657) (lf 954876381639639118) (lf 110511187435657) (lf 110511187435657)) (lf 12416524441) (lf 8389369933) (lf 3424585)) (node (node (lf 1728659) (lf 6124958618387998687240) (lf 1728659) (lf 1728659)) (lf 1630279) (lf 16846250187) (lf 3473791)) (node (node (lf 1351843) (lf 91269531746326) (lf 1351843) (lf 1351843)) (lf 122609439662223) (lf 140204444672243) (lf 963877533110681628)) (node (node (lf 131404458745999) (lf 137455329034356) (lf 131404458745999) (lf 131404458745999)) (lf 122609976631495) (lf 1148553160883421374) (lf 918829992434565166))) (node (node (node (lf 112709673787525) (lf 1135023667417153620) (lf 112709673787525) (lf 112709673787525)) (lf 4094074909) (lf 6376087631) (lf 3342675)) (node (node (lf 30238650327059) (lf 134149546344456) (lf 30238650327059) (lf 30238650327059)) (lf 14564270279) (lf 140203907735759) (lf 954852740864573456)) (node (node (lf 1324083581899038726) (lf 7748524306153106620438) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 5436448785) (lf 16712130777) (lf 900827138461597726)) (node (lf 11879702701) (lf 8120901719) (lf 3408145) (lf 963869287243235380)))) (node (node (node (node (lf 873787397950750852) (lf 963872585778118714) (lf 873787397950750852) (lf 873787397950750852)) (lf 65424633159703) (lf 6241869907) (lf 3522847)) (node (node (lf 113811198828687) (lf 1144052854756982908) (lf 113811198828687) (lf 113811198828687)) (lf 4228309039) (lf 729169) (lf 3457393)) (node (node (lf 1261056277933662216) (lf 91268994875406) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 14027432139) (lf 16174948529) (lf 900809545872900120)) (node (node (lf 11879653513) (lf 137450094542886) (lf 11879653513) (lf 11879653513)) (lf 120410953392339) (lf 9372081034555501134042) (lf 918841537642201128))) (node (node (node (lf 2617368583) (lf 1117002669690388552) (lf 2617368583) (lf 2617368583)) (lf 3825639465) (lf 999920078253867210) (lf 3350935)) (node (node (lf 114910844559503) (lf 9298113862040845713436) (lf 114910844559503) (lf 114910844559503)) (lf 9371806279240076607646) (lf 16712081577) (lf 3342715)) (node (node (lf 14832345229) (lf 7748524301755060109326) (lf 14832345229) (lf 14832345229)) (lf 114912858300615) (lf 136905641074869) (lf 819744752848519196)) (node (node (lf 846773498580074636) (lf 111063962566726) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003847) (lf 14093884496544902398014) (lf 963864889196724268))) (node (node (node (lf 900812294115631236) (lf 981897979403911246) (lf 900812294115631236) (lf 900812294115631236)) (lf 1531963) (lf 14832853197) (lf 3244363)) (node (node (lf 12147990681) (lf 6124994647185017716744) (lf 12147990681) (lf 12147990681)) (lf 1468220762355195910) (lf 16980222125) (lf 878285499884830736)) (node (node (lf 24741763391493) (lf 8781397859094644441110) (lf 24741763391493) (lf 24741763391493)) (lf 8191291231262545068174) (lf 140204310421719) (lf 1116982328255512604)) (node (node (lf 1071961176731410574) (lf 115462277578826) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 122609976533143) (lf 3293443) (lf 954858789453594670))) (node (node (node (lf 112711552966797) (lf 1117010366271782998) (lf 112711552966797) (lf 112711552966797)) (lf 8389107741) (lf 8523604047) (lf 3408215)) (node (node (lf 47832447049751) (lf 9002650696090946486284) (lf 47832447049751) (lf 47832447049751)) (lf 972891882211819656) (lf 1144046262788374702) (lf 1080953530431176720)) (node (node (lf 95668787273890) (lf 1343524) (lf 95668787273890) (lf 95668787273890)) (lf 14027448525) (lf 16711884985) (lf 954870333990141982)) (node (lf 11879686313) (lf 5973385241) (lf 3375385) (lf 1135006073083625524)))) (node (node (node (node (lf 2483134469) (lf 1116994973108994106) (lf 2483134469) (lf 2483134469)) (lf 135802505322647) (lf 6376087627) (lf 3309863)) (node (node (lf 927837191354310794) (lf 7895891089861657165840) (lf 927837191354310794) (lf 927837191354310794)) (lf 8523341871) (lf 1827025) (lf 3252619)) (node (node (lf 119309428007063) (lf 8781397854696597929998) (lf 119309428007063) (lf 119309428007063)) (lf 13758980237) (lf 16846348531) (lf 981874339165716504)) (node (node (lf 19998818348) (lf 7748542329347709157414) (lf 19998818348) (lf 19998818348)) (lf 8929206034056095482002) (lf 1711436586065756252) (lf 981877088682983464))) (node (node (node (lf 4765048839) (lf 1144024269602144328) (lf 4765048839) (lf 4765048839)) (lf 8120639513) (lf 1126021967331868874) (lf 3473729)) (node (node (lf 936845489248256140) (lf 7896044228741662457902) (lf 936845489248256140) (lf 936845489248256140)) (lf 1564849) (lf 16644964520) (lf 3441021)) (node (node (lf 2080563215) (lf 8781559984283183562766) (lf 2080563215) (lf 2080563215)) (lf 114912858267791) (lf 1135041812513849524) (lf 900827138327379996)) (node (node (lf 7449468967) (lf 135253218738246) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 140204578889951) (lf 1116987276527599660))) (node (node (node (lf 13624254603) (lf 1135020368882270286) (lf 13624254603) (lf 13624254603)) (lf 137451705696443) (lf 16980353237) (lf 3440973)) (node (node (lf 810733705035399300) (lf 7453160220494521352200) (lf 810733705035399300) (lf 810733705035399300)) (lf 113263121064130) (lf 138554170245292) (lf 774708755769425936)) (node (node (lf 29140078338053) (lf 111060741341206) (lf 29140078338053) (lf 29140078338053)) (lf 8781650092016033906830) (lf 1117028513516011702) (lf 756694358199435294)) (node (node (lf 3288719377) (lf 135255903092846) (lf 3288719377) (lf 3288719377)) (lf 8191327264458147414166) (lf 3449251) (lf 1116988376039227438))) (node (node (node (lf 7527046286980775231620) (lf 1144031966183538774) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16980091067) (lf 14967070927) (lf 3408225)) (node (node (lf 100615985488019) (lf 111060070252556) (lf 100615985488019) (lf 100615985488019)) (lf 181425459003467) (lf 1974385) (lf 1144003925214478352)) (node (node (lf 26940786663461) (lf 137449960325156) (lf 26940786663461) (lf 26940786663461)) (lf 14027432137) (lf 69827377979451) (lf 1080953531370700830)) (node (lf 16174686377) (lf 14564384981) (lf 3490073) (lf 900827140072210486))))))
set_option maxRecDepth 524288 in
private def p21299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e145859a8d53108c3544b018bd618ba0b9c217007605ca57fc5dd033d2bf60e0819e95f7185415c4af9837a00dc0b949f793ee067a57bc66509312bd6201857895e709140834af1837a067a563c17d02c9280601c832b14020bf255fc02d0bb12a4e20880e294d71a9435d85a094b300f416b48a78766229619382e28d7b108c16f82e1064e0ecc354c301149a1a1a34cc1cd02ed1a3628d85a90b351a0e01c86828a9716cc2a54687884627c2341c32b05b11a0614d8a6a8cff229445342e786d60b9a33dc449158d18de1248a588c2b1a1c30a40078c6e001a303c6370c0d181633d86048ccb1a6433246618d32198233cc6a90cf119ce35486728c9f1aa4327465d8d7a1972301c68d0c05126634184988cfb1a0424c46418cfe126231fc67d09310ae632082b88bb718fc15c40078bb6001a2e8c5d1000d059e0a7816694df09c455f4a5f859a2a4a501c24914bd0c26165830887370b341cd4399859a0e62170c2c905c10b7e16482de873b0b341ce439f859a0e7a182c2cb06090c36165830c82ef05440bb430785960c1a185c2cb061505e60a8817882cb053c0b24169829e05a2322c28714dd188e35486228c7318e415c464385721914321435f86a20b8a1acc3b708420d640028301149a0e521acc3b70842280a0ecc35f093e0d620eac1d5057e0762577c51d09611a5e1ba84990d061a6434b8a9495db148c25846b58072280a32cc5830d6a19622eac5d5000d2bae051808a95d3291c0b945eb8cf617aa573c42513e1174e2e980068d431a3435046b38d1a1aca34fc2d913f618a2345c69f0d15284e509830095cb109c18045d7800e175c30f4ae1807e2b82358c1ab03411abe2c186b1072918c631885830c6e1ada323c2d9000e191c35785d095c716d427646898d5e1a22570ca2902e52ae610981729423031c09f80350bd302340038a110bd1180655c860095bf07e405f4add89d60bf4503868e95b712042e74ad9890e0f7256bc3890402030256ac37f15a7115c2534ad184ee168a567c401090a2b361bc84a69597131427e4ac9896a12dc02b4ac786d60c522f9c4990be60502173c3f305cd059e0158166958b019c561c45102652b06139806502652afe22585310b492af628e82cd019e0eac1ce4abb809a026255cc6450ca52ade34d85f58d0e17d2550c1ed06ea02a22f1c27708a6178c5504ab5847e0ff40898aa90ad51836343860c9567146425849f9859212c230bc2c901a214744fc45e58bca185a51dca3b0a0d2ac612d81a0955f1afc2efc5df0ce60e8a548c27708a616845488566955b177c33983a4955709dc22981328c4b1a6431245fb8d5217ea31ec63d057117c626284f4815b045c05685fb0d5217c231ac5e50c692aa635685ff8d0e17fa553c1e10a0d2a960308016954703f40914aa184ee04ca549c0cf07352a3e2958a928be7183c33e45e18bc217ca364c6930c1f1b243074633951e19ca304c1170c1204ca102c63304092a7e08c80cd021101b60368016953b053c0b34a9b81ba14e254cc20f005605a2304c6090d7a17e2355c5e10d2d194635586990ca12a5e32786a90d29189e2f28626952b07b41ba8506952709c42d24a918d4a1aee35e86ba8c6718cc547c6a90d7d178e30685e30d861692546c3950cd7001c335868d0ba92a2e1e982e29513122c2534a8788b604ea542c2a702950b8e16482e285ef0dfc17b4a7194e204ca536c49914da0e92540c499150216da541c4990b762a06363867c94ff116c51a4175855605d2539c2b914e618f20bac1f102ea074253cca79086d27b616282bd13d922960438085114929f628d84b094f709e412e4a3588fe129a456c1bd1469229e4538083115918ee31d82b894f30e641cd8523087529de0a78151033529d628f855a94e715a4353c5df0d4d29c624c86090d7a19fa537c46500ee04ea536c67f0ce31af433846858bc61a1424c4a6b845e152415c85bb0c721b1e36486c694d30c0c21b4989833605ee0a8817a930f2624211898694cf131c26f4a6583ee0a040b181b694c71aa43194a618a3e12c252fc16314bb0a041084a5b8492037a52cc28103ee0b1a52bc4c709612956241843694a7171427b4a5185460972527c4cb0961179e2f386af0ca9293632b86688d6b19ec35a4a4b811a29265228648948309dc5204a47811a186c522c69f0bd1290e2de856285bb0b2416e4a4188a60ae4099863b147f1af43044a3d8a0a28ee15c86970d3218fa358c6690d3e1ac233ac6c90ce928e634986638d92198a51bca33033d28d65178a33941a18a2518c4251441192e33d864a945f06f40d14a2d8c9a068c2eec5dd0c6128ae31785d9800e175e2ec85d694130c0450481a28c4317743104a298c420b642ee864c944f1abc2f34a2587a60432511c02b002d199e1ca866705b128861db82d913e2199e32386af0ccd195e34f86568cdb19ec3364a1f807e05c250ec1bf033d286e0668016943300dc0e18172942f00ac0724a15861e1362509c0070cae284634f85d2941f02bc02e809c941b18640b74a0b940e0c02504c62f140f19ec32c4a058652280e1808a0185b227ec32a44a9804212ac25489ff80ba005a4fec62f034527ee35786468c571a7c31549f987a60e7a4fbc17313eb18a430cc6af0c3127ce19482d893e3032c1ca49ef807e05ca4f6c15103a1) (ReplayFast.packedGroup 6 0xb8a63ac0cd12b531ce21b859c97b70cac6318bda98e30a9c0a446b586561ad2637c3b90d0d0b4e169868698db12340a44c6b8b7a1672276c4ed0ac531a606789ac98cf18bc5784c6580721762276c5b309d9318e01c800693e3193433789f098c30edc16b439388460e4a62fc3b9007a0b6262ec2b1029129661dc8a5898b70edc16c43238646129a59cc47f1671316602f8319094e0cdc1844c5786860c6262ac00905e60162629c21105060382333c3b9007a199a628c2790421313e12580e0989b04dc07040d581aa01fa625c321017201f2624c027064604dc03f4b4f857e0b140c48b4e988f0bd402b431d85460b1a18cc31906393116176805498870a8c6214b89861a2f7c5c44c43854a05ea620c2b109f930fe2278684987b07cc0604c3b856617320dac1b5035e0b1a5f5c42305fd2d9e1a2830d17d60c224f8c9f116ce0b6261cc2ef07960b8261bc45508ba0c2a61ac02701c530ce20280e29717017c19c831906110e5616c8b6707292e1621a8b8517160c32618c2f305c10c7618e84a6985f2e641864c2d83ea07421c9c66b0725176e14785da96db009c5b6443f83da10fa60cc1e118312d2e0668b4a96bf00845af4c1587fa30525e6c45317992f462658bd097830ff45e04b5b81a22d6a5d8c05f17612dc62628b7096e713145b94b85899e2e12521c51f14852e1e28f8b86985700fc0b74ad188a62b421aac48b06a92f6615a8bd8977f0ad45df4b1188062c425bcc38916f130a620983b3073d309e28484be984b0afc162822297ff1124189443f86ea02a455b8bfe887b10fc24d843c984708840bd4c2188b216c260fc1ef03a1307601481b302c9306e0f085048bb7099c11785da9833139c2824c1794ae16c260ac23f0ad1304e13481e50c8530462fd8114981f114c2d24a3b83da0dd451d4c0d888e167a605c4c5156530262638509096230142c284d8980f142427a4c05898a142427b4c038a420f441cf4bd786962f5a600c54515c12ffe0f6850497fb132402f831f06152fee0ca816497f315b425f4aff865a070457f4a73847e0ff45394bf78d76168a5b2c47b16c917fe15c85ff02252fd633e8679077d2bee074823315f605025f9cbbd094d1a3622b868c97e311f41ef4bef838213aa5f6c01f06292c4e05f8b1301812fae1718b9905bd2fa601f8006811b0cb40e1808c97cf0b841bc82e297cb0a245f1c1ef036d2f8628f84c70b392c0658081a297bf0c2c1bb830c97bb131c28d85a70b352f6e32d830097b3123c2e54b8b86ee148c5b78523160e2e2c1ce4bd7899a0c325eac02113fd2f4e23f830a97a316f427a4bcf8ada14ea31ec5fb0c792f3613b85a0979700a40d9816896c3115423e8b6097930bcc16f4bc780a601641c38ade978b01640298bc388020e1c25343e783da0dd4282435585920b2c277837b06a90f8e1f3849d07c50dbe1b784490cf92f0611f8566977f123c0a64bbd880e0ffc1704bbb887a10ec23f83cf05c506b60d881ad058d2ee615784870ab2173a5bdc061068e0c2227dc2e309f213ec2658b7a976f169c2cc4bb5899a0d2c1844bb3870e13025d8c029063e06cc03e4baf82f20aac1208a52924b24945d6cbad065a0cbc4db4bad93820cac4dd4bab856a123c0a54ba98a562592492c92712460ca44924b3f85662cfa5d3c48b055e172a5ccc47d1731064601281911539181e303865a974b07340bd4ba3830e05e25d0c48b0b992cfe2458b3e973f0edc3544b9d886a2c1a5cdc18d02ed2e662008ad4972f0cb418045e7855a040c244814c811b0c042f3808c972b123424784fc972707dc13d82c697230b6c1ab4b8f89b6137414284630b612e36244814697170ffc5c4c485094d2e1e2de855a970b10d41854b8389ea025427b4b118aaa2c425c0c4cb14f92dfe06883d50a420e6a5bec23b0a56159a5bdc487055e15642e54a23829e288a5bcc20101852dde200840f02112dd609a802701bd2dce2848b71056613d25b8c50909f12dbe22b845d07392db6250813707520394070824b02452dae262832304c7142426e421b8316086c0bc426184c20aec1314b6980720b525b3c413064e0c32540c47b05422a025b2c2a10b712d8e36385b896c30e5c21b4b5f815e01525aec25b03452d6e1e9839e96b3109c12d8a0896af16d43574b01960202325aac04501592d4e26284b095ff2bfc17e4b51827e0232359c347168118c631881a28c5b1acc3164b4f844e05e25a6c1c3006e05ba5a5c023002d2d263f184e30fb92d1e1648151096103fe07f8148941f0c9c5074b458d7619025a1ca95156e2a82505ca0b0c5d2d06264805f063e0c2259fc4f30b9d2cf609d828301c52cee230827d02752ce622a843a966f0ac40a54b3585ca1302599c2ab166309141124b2f813e026c596c1f301852cae245835496531aec31d4b27854e0972592c14f09612c8e0d28ac696430c9c5454a998292027a529c28103de0b1a0e5c4cb0396294a350c14f15311876350861c963f1a9c2b54b1d830e05da58dc19505e6130257fcaff0cb52c66291839d07360f0c2184b17818e001a58ac2ab03ad2b6e2cd8599055e2b6a589c02100b12c4612385788457201c114c22b057a08a2587c48704ae1672586c0cf07520e72585c41307662c1a584c4c1097a09442bc4431885610c42534b078a460e7a582c18902ed)) (q (ReplayFast.packedGroup 6 0x15a624d844104ee2aac304860b0c1a17ec361811315a2039c2bd825f029215a440480e90ef915a62bd8151029e16044c2899f03061e3a1f0c4410ea21d6438087570e6e2d2c1f086bf0b4609b412e873a87c30ff4250849b0d4e17ec08980e701da1d341f085410ad12d2e2bd858104be1cea59cc4ad16192b7e22e845f156b12ac26f4a9f854e29ea53fc1ed015528d61718be71469291e008800f149d158601b8173027e291a0bdc22107b60b8c170817b02f212ec68784f30ac118c62da825b037e18c2511c0cd0232041a383c25b0c610f2e28f84cb18d50d6e1cd8b39073d0d5e166852314ad01b61648021029e2ed40ca80d300da0bb6179805680e71234049837d19ca2eac0a58b3705760af415f82ad054e030405f8a9f00e6017c602835a80e70df406080bf019a01cc1648a2305d901ce1be80bf019a030408c802301ce0d741ab84cd059601cc5a58a2319b203840718adf14fe0844201852507961c4c55a881e87970f2c383819d156a1efa176c11900460334176813701be03841d7821087971c2c55a87de80e7336c185807301c10bb608c80230796129c1768cd51889345e2678a66945328a46154b8b86f20e145e8442d971610b42534d1584f20b1a5ebc06117ad28061db8a009a270c9c62f4cbf898e32fa688c42105fd2fee372816d0dc1287e10b8a1e976b00945fd45d5884e1752522c061176927f62ec89fc8ba729142e94d0f8a3e157a2ebc03f0bae30aa682c32d194128be6828a2e9a1b135426045958b2a29f2685c51f195534262908b529a0f2bc4682c9f515f12c962628b249417282c0cf4d03833613022eac0c70ba934060de8c2a99ff28ac5584cfd88262af267dc061013d33e6204839a99ef1014205839a923b07f4061491b923a247c194891a82c7058c29f4cf587fe117c25349e9855a04240a349e7821205224f0c9e913ce27824f4c423084e27a2174c2d105d11a5616883348c47188c34a850695d71424260470980be005a383c7090e0e005a38ac02315d51c360a882228e0f1c1c0ce870a8e131c240ce870c8e271c4c38a801699e70a1c0db4a6383f206da103c6bf14c6081a3b5c7690ed6005a678c27d04b92b7e0388ade99d301cc6744b1f963e1afa671c38309b933860bb822298ff0e246714bc782aa2612551c05f16952a4e1228aa2863b090418e49db819617624ecc1bf02dd275e2d384c717ba16642408455086d269e0118119178d268e1d58ce10a3a0e6c63f847d15260f924c3c987084610944ec498793b6109c4eb4985930e109c2128984933f268c4d38427133d268e21289a299b730dc66d4cef88ae0c0c21d4ae38d122b8a676c3e307c2100416f4c6d813231b404e4ce784ce339a675c467027518d631a86d299d3119409d4ce7846e18e2672c48d0126051a671c201017d338628e839c99bf0aac0fa82c699bb142426e84d90512117c2d84cdb87fe2e2266cc45507fe335e23e84a699ab0df416f4cd386f20dec25e4cd18026002c0714a93952614f2234c13708d1333e1c0837f0979047608e811f199b130c665c4bd03fe29da664c2ad044929365ef8a8906191a1e3438a4d17d5331e243859c998b092412684c299870a141084aeb82a2005a522ca4515d53306326866f07292bee14c8afa8d0311cc3404cbf82a22982576c2cb15d92e162678b84989700846254b6d819e2db260cc36718312e2e2668b8a997b0084057805693ff0b244ff4b478a36131c5a34cbb84f6097265cc5a70b2d32de1a282e2996b0bcc2614cb3979230c4179818d090a130c20183e0996313245334caf859605442678a7c995b06340bc4cab829e295a645c4850ac531be0a88aa585962a925bdc34705c5299e0308b7a89d713ac16a40d58b4e299a006c50909790026004800d01a92e7e2d384da966b0ca45cf42d5807e27ec30c82d5166a30aa335c51b1915087601e866a839308740e4817a8ccf10841948666979f0d2c5b8466b8cd631ba5abc3b716ad146628c8bce99531324559456d8a3215b429c4ca7832a30724f3c42513cd329630f8b4c9947169c26c4ca188460c0206ac31f036603545e54c9f890e1722617c5190ada30ba64ec1b916b922964528ae2966b05f459a4c9b8486089264cc2b50b9d325e0e08b5c89d713fc27544fb8a1213ea64ac0150026324e2638a7c9923069426e4c8f8552097250cc5d7143131e62d38c7917b9323630c8a189917169c29f48b9827e070c45c4c89806e001a643c30b0636129a642c1c10345320e2748582990319d41e04b8f8bba319a4d1c4231345180e5c781688bab00d409f86030ba931fe28c8c7e8bcb16ec0a085e50da531fe2b6853c946f083c3508a9d034a05f451b4c7d837e067c591816e98f715b42ad40d3832a059c0698c54820304040bc4baf868e2f2258ecb1d030e2a745d7816482e3085c0b84c2f8abe156c61782e298f3165c62cc2a90b9d13ee1a881cd09f62e9262bc4cf18ad2d9e2668b6695db133c5764a11865a28425d0c03718b113ce15984f31741304e1188c128ca315a432882e886470c841914a11838228421a7c34f067e129a303c2ff0c0e04ba633c4230cde196c34383b305c60c9c1804c598bb2319a62bcc57086610b462c46038c0604ba62bc30d18ae0c2a178c3c905e20b8263bc2ab03a130be1578ba096f72dec1a382df185e) (q (ReplayFast.packedGroup 6 0x166c4c24259837a249a09cc427026f096c40c41338266004c00584ab01ca04dc09c846508ce0f8426f41298956053c094846508ce136426f81fb026e33ca094c2db0956096422e845509be15fc0998313075e096422a87f102521f9a12cc3af05b604cc18987f704b212b40a884ab029e14fc3f6856b03ee12840db841f0576107426c84b70a121fd40e985290f8a26640df89dc883b04cc256801316de115c18d841c894304cc3f687f70942126c25580630646136425b84b88ad704cc18987ed075e0b6c3fb82590956136c3d584b7035612e63fa85290bc5107e0a781f7083d11060a7841f84f606da20ec7f1095a12ac2cd898686270c4c16d81330026002c25584d908ba03921fcc1f709b50c4e1d782db04b207fc189841f049e11a453b8839009a12dc37d889306e60fe411d86fb04de110420e856b0d4a28fc5628ac1109213543e0441d8df609bc220800b001e12ac296886d186e117422a884900f6221c03388ff14e20ea420e8900883f002c009813301bd0c4e12c81ff075e04cc25b84b90afa20dc2d285810d7e1b0436185fb0cc20c4c423845d04e50c4e251844106d61a142d483130cf6107c4358455110916a603180670df22474020804d0e4608e408b458194de2b44435857b08aa160444245a5875e09642518441092e0fb41f983fb10ee21ac3918cd908ba093c442884714ee013437c85a515a215ec2c0c58104c2207a2d2c0670d82198418a457d84de1104547857d0d860fe41fe83f50c1a1c5c415824f08ba29dc413804d158a1ba21d7c2590266110439a83af05b61d6425b84b90eae1cf41fc857d84762a3c2958b1e875f04cc39a82590942126c25684ab029e0b6c3ac84d909b6117422b832303ee14fc3a48751036e14c413d859b0e7616044e742598266004c005825908be039216dc00b08be04cc16d425984b20ebc22a845d0af915fe25684ab04d515f625684ab156a09ae13d8261191e165a12cc3af08aa09ac12c872d0f1e04a43cf4259830205fc22a81330882056c3fb87350fce09dc12c857d0afe1d442c08b290b4515fe31d86bb04b62b422bec65f0eb10d8e1b182fb066515a60a881ef03a50ebe099827285b7004c07242738026002c072426b896604cc009800b02a203941d78998826709ac256813304e614e412685a5095615a4346827908ae165c15482c705b6145426d45698c16169422b856904d6126c009800b095609842d780630ce615f42bf87130f5e16043a880650de604943be80e117560ad404980910b9a16a428684f88f5f169422b860b04c216bc00984ad16de206418d814f035626122bfc75d111204a4412457d8ce6169422b82610e2615fc2be88188e27182c2d7814f035625fa339c5690b4a115c13081330ce516be2b485a508ae098409985af0ce71d64410865f8252221a2d7c65f0ad2169413084a109361cec19185ae8cbf09cc29285e28c17169422b856905b6182c09985a508ae12b413984ab0d1a165c13c8c8e8c17182c13087ae8c171eec094872e8bbf0b4417345af84b624122b4c13305b6119455a427382660b6c255827308ca137a139c56904e6053c135800b00260384125821104f20b0c15d813305b6128424d85a508ae221c3dd88190646126c0a8814f0b521bcc03281e5024a1df40a4811901f2066c404879f051e08c452045a98946126c0618119029204943be45a589560b6c09984de8ad309cc09982db09561d4422b84de88c7020c3984273829e09ac005801301c2092c10882790266128c250849b095a003c2558413073a166c6438986826709ac009800b029e0a142338133189e0842099c4ad04d6004c22c839d08c616a422082db08ce149429a81330956003c185898682671eec442886710861d4413983f500d604cc556860a88d3014453b446180ca019c3d942db88c216bc16d4461850209ac009800b029e2974162824b189a06da16dc28104d6169420982db08d20f8216dc2810942126c0a782db064606da16dc26b0ad2169426a846103ee07bc0fc84ad0026104c1ce85250882178c436888d0df61f841ba85df10f2130444684a109362fe45a183dd010e0b6c42e446189aa11942d284130a4a0a04250849b029e0c8c53181b7057e07bc23045a58b4a197c23284570ea1197e14084ad04d614e42928569088212ac1f081370e921d0426c84b50cbe1cf22d2c4ad04d614e42928569088212ac2d2888710da115c42484d9096a20e432fc3f30cf60e94339865e87c312ac0a783e08b4b178c2b4c28109361104255814f00c6298c0db82bf03b60b140f781fb042214942d784d908ca115c23085691102221c37987db04ee0dd42d286c104ba1aac346850509c213942e688888ad30a04031814f036e0afc0fd82c5042216bc25584d9063615a22efc46d071e0fac2ef867c8ad312b40098b6f09560974346898688c31d443ac86d90e621d4c5a58375181a1b043558aa684d712ac0a7845d08be09ac0318adf05020f8626c81fb036d09ae1d7814f01b6115459c846108be1174255800f186e004c00584df0502297450182bd045a093412083e10ad209ac38f8725155618343618ad10af61604304c25f0e2515a64428893155618343618ad10af6160412f881e84d7110425684ab07fa15a43d2826b04ba166a135c88702a2053c12f8821130a267c13581830c11) (ReplayFast.packedGroup 6 0x11ac3f5870f0fca004c0a884ab058a0af427f81eb06ce250c08487ef01da25543e284f902da139c4ab4955810205440e9809109c21d9428282990d931b240a0494382a2003c25582c5057a121c24484f503a6027a0adc311049a094c4a1815b0e1e107402486e3070e1fa24a1c25304a2250c47349518dc61fac0a8800f0f8a02740b68087119d250e0058053070e01620adc31102b6060c0a7897682b705440a7815b12e51ebe28784c08f3f1c2c02186e08f1724944824665810e246a20cc80b16861b92199c4ab0a1e13e2188c5750252002c0a88251049a091c12982c5057a1e2c20c857112a2250c3cc8665093e0c441998bc503a6173c3c487a709d223aa332c25112861e642b889510832094c38282470f1a04a4009800f095608b416284a708d6199425a87a106ce2554084879d0f5e0fc44b381150a9217ec3d3867d09020c343cf841b12bd25563d087990e0a1e3400984ab090e12243d384f5020a1d7c27180e912c5199623587050f1a002c02c87910cca0fec2438489022e1e9c3af89350bee0a6c0748b130c1e02040a0494392a209441238253128e250a4a8c41904a2002c12382530806103402c8664928f0de44a2c37b098124d636e800b00a61e64382878d0026003c082875f013603a4480c08511991996382801302121ebc46c44198ae209441298705083224d42bb824d0f16091c2ba8151058a0af419981d30cca13043c88389120119963cc800f09560e1c1bf82eb013a0c2449243338f1a0b0415e84e10a1e1e8458483870dba09740f683e70f1e1aac2ed43118f32127c1b087050f1a004c25582bd02121e743d7847107e2259c2a487a70b9e138428784f90f422c244f6838706fe020436e879503da0f9c349869b0cc617d43428333062202a220cc57704a2094c38282470f1a04a42568013094e250c2b8841905c604243ce87af12ce15243d38481073e184e4ae83b712c110662bb825104a6091c4a187990252129c23587050f1a004c25582c5057a1224243847d020a1d7c3d3879f01d20a6420c8791096a1e8427a84e312c510663af87990082054400782e507f601141b284c10dba2b5c040809f0282074c309860f0c2a1384332863f0da22d9420c8332928704a425384ad1512322c382878d0252004c2538a89091a12143d381050e761e742a48966926b0df41bc891d8dba01143c8490590520e1c3764903808e1c5a480c0450db923fe02180490dd1238e471813911bd209e24385968fef1e240aa87a88fcf0b444f047c18f1a01243fe47af8f1a03b43ce473b8e76201c07487788f57004c08282df0e221c5c38e87190e060b4407b896a8e7703ac07687668e271cf43a682d10e891afe0a7878d0c762f1c40446a592a225641db89548ce71c140b6870a8c771eb403887368baf054464d45bb83d618e22b3c47508f621f2296c52d0476159a233c46708fe127c094849d1512123424285bb002605443398967021a041c1518b308b77119c242849f02521274544847f064e0544073803b045216ec2eb863b125226fc339834d04ae075458087d901ee1f1a31dc1bd037e24ec1a689448baf16ec256801308ce121423f839f093e04a424e8a89064e24a433989c9037a095c5168c5e8b7712b40098467090a11fc1cf849f02521274544832706a616ec33989c91396095c62f81bf145916ee233849d02520d3c4df44678b760b8c0a2800f029e25f44df86a50bae095c31d809b013e15ac4b380c7007e11942338903015e23b231dc4ad0956120c247863a8d4b003c25581b9037e027c5ca89ca8baf16ec17189bf007e053c4be81450026068c3148619185627bc0be8183042623b42eb8967028604322ebc1a30c5227ec0a7897d093a127c25680130016003c2eb89c9073e10c42418261102e03dc3b545d78192296423282e5197a240a2ddc00f028a122404f809b03e6121c23e84ad02a212ac2dd859d054a301c0e945bb88fa09842eb414582a212ac0a2847d090e16ec0ea84f503ea07441528673895a12ac31dc59d0baf04e44e845bb925212ac0a2848709fa06f43e9832d139505160a282e3137d0516256801302a218ec0ea84e10bae051449a832b0b76214c1cf89c9077225b22ebc15103aa12b425583b308fa122424384f503ea0744152859d0bae0cac35a87730cbf04b440a45d78272251a0a2c15103aa12ac2eb848f028a30b427a45bb865606e401f846b02a2104c240848314120c04430856b0ee60a4c32a865b0b7608a451386190bba1b4c402808b1856304c578463b8c7606f4494463b895a004c25587d306560ca44a284fd0b86121c2408947073e1f6c21089428aff12b4009857e8c1712b400983a70735175e00981510956041c2b5810d09fa16be12282af044916a60f881d08b4b100c00645818b0e13622bfc40708020e6a2bec12905c20b7c242833d867a129a2b5c01302a2041c599810c897312b4009839b08fa0e72250c4ad00260f3c171847f073d119e0c1801d0bad11960d5801f1456067a20ec04500861fa425d878a875f004c005812101c10c4e207824f19950b6e0fb8a7684d7216c1688836826727a40a54129895604cc22e845f025209ac26f412982660ea4094426b895604cc22f8455095a09aa094c4ab001e04cc61b845f08aa04a4256859b05b6206412d814f12fd0b6e25684ab029e)))) (q (q (ReplayFast.packedGroup 6 0x14f610783ab0a3a14f412980e2949f148c1668a4e9547120c5518439087a018404b845706112a8e2418b36951f0f4453fc39f08ab0e6c1718be708fe11545f940ed846603b408945a1955e1682538c05f18ad0c7613c831c94df11fc1bb84a6840f14c41038a6e94db10342bc4a5980be2e12523c2cb15452906290839d073610a41e284a6812b025461e4a398482089415d82108bd717ac0454a2d85ea0152504cc5301c527a616182c50421278659e80e093a3336c1ce49cf816a026a4dec2e317ce2a224cfc4350739266628e83ab073518ee15a863a8fcb11cc3f245f188e617c24c2c1ff04860b1a4bfccab036d25562de84cb09ed25461b986be8ae30d942b845e588f6022427485e48d93093c0cd46359832022414e86c8866b0d9c2738c1914720cd210cc5b70c6a08624a3c29908f205024a2c2bb0586075a4a1c2b30b95240e26c8be509b9240625989bc91ff291c5b348ed85462e4a1bac3e7156e0dd2475c51d0756297a471c277181d2226272836d150520261f98a6c8fef0a2c67447e98ade129a2e6c2bb0b5a17323f3c573094d1f962a185b68f5b14cc2bc425f8582097a35fc0830d3b077c055411581d208cc08a452d87ea14b21b7c369010a0dba34ac38f08da2fd21b7c4790be5094e129841102450b9e1b7864f05cd19ce07c863b891e0522313c45d0c4b0dfc25346238822094c2bc45f18a9216da2bbc36d0a0915c62388694883b0ff434243fb8aa22bd21bac37514fd0c461b9823916a90a7e60b858b1841097e16182850512066c015816884a309e415282c683d314242f84185865206fc50440ad8b06068c2d981b91595014e056849d0aea014c2568485002611fc1cf8253049a10720adc40d1599045e4a284a6815b014c09482510aee251c253405991fe240c36a405384be056c18881290026002c128824d048e094c11682c50aee15c42538053053e02b431184b500b2030c0f487110fca1ff41fd80df022e04c42fe863b0c4a05540f1818483d307a446c462382b6014c1298247049a09442ba831104be15dc0568129094e12b4009800b095608b416082c5057a188c27a84870ce5188e0a881d30c12189c0b687dd03d60d9c34e862303091a760b687c50026002c0a787f7036e01c406f4627829e1f9440587c703d6306434d869d0c1a189c0c281550f5a06dc03a80630c7620041378ac2815b014c0ad81290aee129c12f85750026002c2558251049a094c16082c5015a016425a86bf128602fc06f8ce900e213723e0c7d310b213944304673890219ca35fc1290026002c25586bf083a10c42d880df19d2136220ec1290026002c20e46bf825212b4009800b0ce70e7c20ec3b101c50a7e009810509120422056c15111c9014e12f800b02a20944129805311ca094c005825100a6056c0948577094e15c412f84ad0026003c255824705820af4056809b083a12242478143090612d4171825d061a0e7c2ce88e303d220143fe88070fce20220f4c21711d902b6188824713da2fec123831113da18241298251051e002c029815b025215dc253825f049a08b416082c506d20a7c25a80ad0f8e021c46840ad83d2053c4a8816d0f960fec08b80ad0bfa018c31281b70fee061214fc609095613e414f87dd02da202a304c80502da1f4a14fc29f0f8e139c475429f802605b447584e30fc6121c24781090e7624043b1428f8ce61c4212fc15b062204a4128824704a615dc253825f051e1c4438c86d5008e1c5c25a8721083a27b4339829e883b054400784ab058a0af404e809b03a6123c27a429f82a212ac4f684f90f3e139c043891e851f056c0948577094e097c188801302a212ac1238253008623fc37286ed0ae212d437b828f090e12244a184f50dfe041436d89ed09c603a43cf816d12ad0a3e02186e5095a004c0a8800f05c6042437880ed12ce152437f8481091e0e7c04d86a513da05b43cf425f858a056c02080c1083a0c44009800b02a2003c2558251048e094c11682c1057a1f0427f825f0e221c641b3829f013e074c27084f5051e170c304428f83d60a3c340c26714790a7e24787e884bf0b140ad804101821f0427f8943062207ac061841d0aea04a4256801302a2003c255814f04a2091c11682c1057a097c247848301220974186839f0b3a16c44aa829f0d7e215c43987db1112139c34046bf933e060c4c2429f80c620443e3880f0d7e0a7c520425f89fe250c18881eb08d602042ba8129095a004c0a8800f09560944123822d05820b1415e809f03a6138427a85c3090216c412f830d073e25544bf87671012049c35f497f8026002c0078afb0ee61dac1b3828f14792556133827110411f06162815b008203040a8800f04a2091c12982c1057a1f04388872112aa1fa44bf809e8fd312b40098151001e12ac244848301220974186839f0e3e19cc2ce899e8f8315c4162815b008203041888251048e094c02487e9096a1f044cc80ed01d220bc244876c93330b7c256801302a2003c4cc809f0f9612240a1848302da20bc1cf86a49333054416282bd12ff14240e9495582a2003c16282bd091e027c3f9c4f103a51fa6256801302a2053c405894305c6042443a80ed12ce15244488481073e1a940c18948883b01040ad8311025209341238253058a1c3c20e80490dc61fa4060840d094e255425a87f292ab) (ReplayFast.packedGroup 6 0x13542b9856d059a0b2426385250af6166c2cc848106aa2b6464c87e708b61b5c0b1877b1082219442a84791011058e36b83ed092a178c41181250f090516107866a8153146c2d3866b0a72093400882cb098e13640548163035a3074260837f064a115c34682a9158102a62d384c709b2146c29c85730ada0b2c008866b049a02a413a818909820bd40a281b5064a086624d845718f1051628d85a70a72131c26c82cd059219ac12680110ae609d40c484c105ea086432282810a4a0afc0db806300ea0c8c23581450b8e11fc2418599063a0a9417b85e310de223c43d86fd07d60fda0c4c0110b4e131c26c86450a3614e42b982cd059219ac1268525097618dc0fb8a6500c60c8403a8323043211ac0a285c708fe06242418599054a1b5c17b85e310de223c37e83f307ef113434b42f78e561d5439987470e9e1ce407b863484eb131c26c8275098218dc0fb8a6503360c8c62185c70b3109d616482f68153169c26384d9015206d40d7832316e611fc0a240a98b4e131c26c8281036e299415f81ef098213dc5b88379151232ec34640118a36169c26380d501520b2c166801104ea123c1fb859b0d1a10da24ac74b0eb61d3c39f87470896167c238836516890fde00880d501520b2c1668275056a131c2d384db0a3614e4335824d07ed09d6560845714a9004628d85a70a72035426384db070202a416482cd04320054335824d04ea004424a8599055e154c113449584f20a8c66f898519c109d626385a70a36043413a85990a2a0c7213ac2af0aa612d40c482518a12173a10cc40302f22b042a88ad882f3115c66b40118cd6146c2d38539049a035426384db0152004410c817880230b3426385a70a3609d424a85990a1a004404f809b03e6094224ac2cb08ae0b34240843684eb00445608bdd06aa09e4154809f013607cc1634219859a0b241f1840317e21544560417981aa131c2d384db0702146c29c81790ada14242b98ad318f105e605482c90596131c2d384db0a3614e4335824d0a4a15ec2b68509096e12d428a81d902f20514240859904a209d410c894f123204fc3b787770f0a1dec1f683a4843312042cc825708260b241658219092e00ec49289291442248a10cc4810b32094416582c903b224940de87d4828b2b045ee85c71a2902a606a84c70b4e136c1c0830f0a3614e4335824d0af602a424a85991582095c13c841308ae15b42848573096e12d428a8a5714de129c0c48c9504a20b1c007815105be11ac241847d08660a3404f810d043205143198496828b19fc0a289c28cff0eec10b88068c67257c2338a0112b908660868151071a246410c86a50d0e254a10cc13f0ece1de43c3875f0462152410c460d8e76043c02c88d88b4319fc44e88990112226a24bc90f122624240c2890c874b112c1d286330b3d125606a84c70b4e136c1c0851b0a7219ac24a84570b41125626385a709b6093424a41e583ca129a054c4c70b4e136c28d85390cd6093424b851b098e12c4094800f01520ecc64a839b01aa169c26d83810a7219ac306859904f209742868a51054a0a9c171809f0ac615cc08684a708661b0c4b087b1877a26e2361c151134a05144f5460d8a36131c06a85a709b60e0429c85a189021f9a286c45708fe29a224bcac1092b2f7415483f784f21ed2054c4c70b4e136c28d85390cd6093410680a915822f7415487b483cb04a425840a98a1a0fa4335820d01aa131c2d384db0702146c29c8457094e11f40548863096102a61c083e908ae129c219847d090629bc24b84950a4a15ec1f983f70b42167c36086c30bc21834192806315561ec406b8ce9115622a4457889f010a079405447b1896a22c22d0c4b511911436335820d0f62035426385a709b60e0428d85390a1a115c3f3450d8cd6083426385a709b6146c29c824d0a4a15ec5608bdd05520b1c28685cf0aa216823d8c4c70b4e136c28d85390cd609343d88ac10b8e1ed628a82c68f63131c2d3851b0a4a15ec23e85a18962218c43c8b4b0f6d09d6008809f0f6220c43dc887b10ca09d422583f30b411ec63d883ed124a217c4288b4b0f691ec6416883b0f620fac5a5c275089616820c4c4c70b4e146c0c484810b3209e45284189849a2b045ee82af0b7e0c7411285150312130259ccc1507fa2aa6554811285bb0f4416e4b37804227fa599c4cf086a0c12571cc8503822b8c31440298a420e7a004c05f0052053c0048016942f083c50b4b2980ba02bc636493b807e24ea519c1bd15e200dc5194abf8066006c2ec493b93b227d450e49358136317404e48cb859a342245bc01d157d22d636686790781042e0a5810a91670b44042893a88a31144459844b089a22d2459c4511166114c46544518892113c22888b68daf1cfc2f1883a8093011c02486d688bf14cc22f83b08a6b0a1429a491d8ff21fac3b287c50bcb0a742f2410f821e247449a4b1f86ca11dc580480986d611244044b0188920fcc24c86610cf52bee14a8b6319cd2a0e239829b0a922a0a29ac24d0a6a084256fc2a10b6d2b46184843302b5169620085a487bf127c25283de959b121c5604acb8702129a561c47f0906027a560c51b098e32e2333c0c90ccd2ade0308b84956b0de41c3809a869b0cec184433d869a0cf2080c10105c102561be8094955f132c5e884fd03ea31da556c20b058d)) (q (ReplayFast.packedGroup 6 0x30643bf40a5895613f40298567014a29dc02084bb096e0bdc0758adf0d9a1b3c32786ab02aa1f4c414885906e2306a0aac1630fb21f2c1f6836505d103ae2b3887d10c21f8c41e889101120c82052c567095613f40a7853502aa21f441288610ff21e9c3f18267046e07740448ce70c860ae430786530bea050409280eb0eba1c9c543825301b2018c0208871014a1bfc02787f7107a177c426415595be1b1c0aa81630f8a1e2413b81eb03c61f7426987a882c70224274892682ab20543f587990fa60774673413180ee16340a78a750a6a014c25685630a8205442bd870d01ce04c40aa856702ea081c1508adf0da21b1c30a814101022abc0ea8163123a0a2c16381db04ee179440a8ce70f3109de3e48ce70f11081e41287f90eba1e9c1498267051608dc13b84d319be081a13bc86102a22f4444885bb0c1e0504040808903aa1f8a0bac15500ee29d4029857b02ea20943ae828b058e07dc0f882078f8606743f141758ace12b42b180530e1a039c2a082a115be1b3c36886ab0c2a0504040817502c60a2c163898503b607f417b85030dee021442c4155829e29d403b853500a61504009800b001e15ec3b587790f0e1ca43b2829508e60a2c2db82c70d8e05543af81f703e21d840ce876282ab076c14a8ce68263004c256856314ea014c386810701ce01dc2c6814f0a6a1504005800f0af604c40aa8277040e11cc1b4876b052a16dc363828101c90da62a081510af60a8456f81250da2205430a85e502821f240408aaf03a90a0606d84bb096a1d943af877f03d6339a13bc0770f0e163413b415582aa1e1c13bc12510490556140820702aa204c092876c840f1de4092881682ab004c005800f07da05543b58773052a0b4445a85b682ab0fb456f81250d9a205433c82d1078101de53a8053095a158c2a08129002612ac2bd85990b2e0a8c38680e7020e104403b8a6f02aa33c4103828106d209dc41c88790f0621741f682d1116a2b7a1b4c7290e9a0a04389873d15be0fb445a428189220a0213bc155025212ac256859714ea004c2b180530b320a8c3868107082201dc53785410af6114c10382770503124c2398477050220ba13bca75095612b42cc85970ac60a8c00980530e1a041c2088077025229bc103845304ee055407385410af60d9c56f8bf70d950d9e3bc877306aa1db2103ccbb095612d426d4155825212ac256859714ea004c2b180530b320a8c3868107082201dc53780e70a8221f43c3889710c211d412e8cbb0586099413c827d0f861fe43ae845306aa20f41bf846908621e9c11b8155040e21c463d83b086ab0fb41688365190218fa17bc7c1169213a427388908503214c3b9886107da2a0203bc4ab14ea014c25685990ac60a8c03b84de84f7053c628424d896627720f2c341094d01de13d81b507c1012600784ab06ba2f4c0ec40118a36169c33584c70a7209340088281009201dc0fd82c703ca0aa456082f708fe0dec25881290fcd0bde03b866b002207ec28d85a70a7209340248281058e079418e82a706aa0bdc1c482a91582131c19a84d50a4a12c44bf812900c601c43f3845108fa0d9c39e87490e621d143ae87370e9a0d941f984e915050d9e2f1886d107221744248b1f112d0d5628d85a70a7212d403b42f785ee19ac00882810a36169c29c824d00ee07ec163804903ca0aa456084d5096e16544bf87950f321e6c3c887a700c62c7a0f2c4c70b4e146c0a285730a26079219ac2b3054a166217bc51b0b4e14e43358011050201dc26a82f7001e002c00983e105be01ec06b8105066a100c1aa83e509720f8a1aac5a70ad90cd6009810502fa002c02b860d0f550bde28d804914ad01de024851b098e01dc258421989062a12107c48718b102a61538cba80ef169c26384d90a3614e42b980490ada08641b5866b002201dc19a8281049a1494007815106aa13041bf84a708d605141078b7106ce027417b80a910ba223437d880f0fc2021c0b684e7123d0d9e0a7807514c505162cd84810b3102a62bd81450d821aac05486ed152a2162054c57b028a1b0435580a903d60d9a054c8750dee21a41b480a886cf0d9c2834145828a238c322874880ef15cc2d384c709b2093428d85250c6e12c4532806300ea0c8c03b85c70b32083c1fb85e30e621b643a283a50ea50fde42e888d0df61f841d2c0871685086628d812916a608621b5c37714de2a2456043358a36169c29c8573098e012419a84b106ab169c26384d9025213041bf8b99159a129a19ac0490a36169c26385250af612c43cc879d0f4a1e6c3d0836708e202a2190c2d106690866263851b04310bde56d827585460892107c2a514a502a61f580a8831304f41d9873b01ee1c420b1c75d0e6217943a241458896167a054c44b041d012628d85a70cd614e41268011059a0b2414085250af615b42b980a909aa07ec25b84b5058e05140db816305520a9c18e8c43054a2b04024818908fa0f72024c275002a0ecc086804884eb1ddc3c2876f07e60e92024c0490f9a1e4c41f87ff0a9205b407b8958809311d4024886f1012212a024c3ed08ea018c2f182750fa21d0c3cb880301ae01c4024816d01ee016c46b427586d6113c107c6410d76167a0c4c77b10822194418887f08f620220b1c66b00220a0405481fb0a36169c29c8145036e018c25a85130a12) (q (ReplayFast.packedGroup 6 0xf6170840d04e90016075887d04ee01dc09484ad00260544255814f000a00f40af856b021a041c3ec824502b608942cc859d102e0aec15f8433094e06743db84d3036e13dc43a8b4109ca0cec12c899082bf21f40a8857b0452201c2a2887700a615e40af871d0022068629285330a6e036443c87ef0e9a08bc13882051799057e43e854510ee004c5ce84ad02a212ac0a780e9129225344b0803f00220e8429985370b32165c3f7825708260e44334866f0196001c315815f034100f60a8803d02ab004c115400590fa09dc0758077002600140aa822b8236041a0aac151007b08a4403854510ee104438e80e912b50016137800510fa09dc075856700ee15ec3ec803d0542054448b81bf16ca1b4430a814101ce085c115403d81d600143ec82cf0112214c60281d8800b09dc0758077025212b4009800f0956020401e80050ad60434083809f013209141be815b02aa129a002c00510fa0a842b381510af608a4403854501de21dc4af814100a618542bc86d1158216e4079c413140900f614a8077025212b40098151001e12ac137809f01320c9c1be8647094e00fc01e847f129a03cc2ce426f81d621f415082770ace01dc2568151095615ec2b58229100e151443b80530af214942d380110b3221e419a853719e21fbc3a6822f04de238c35c86c50d8e190c2dc81db09c2074a14ac27710fa03ac03b8129095a004c0a884ab029e000414a84a70536214c16c835308fe19242cb859d073e21cc32b827f05721f64190887509a6169c3db834306d206fc4b9436982be055c3f7879d049209ea1a1c14f02c225ea190c14f0af613944bd89c1138a2d9417e84150d960db432e8bec85730a9412e429b80ee09dc43e8151001e0c9c04f809b0ad607cc11488070a8a21dc0298579095a054425585a703d20cd40e9429590fa003c2558281064e026c1c48b8310ea0a3627189ae8503003c000815110a60b641be864d013218840dc856b12b605cc4c5427780ee26ca12fc38909e9081e233897082630b84207827481e7081c08640eb80ee1e1c075877504be09dc12b87790af605441148767053617c4368854908e6004c4b380f30e761c0c2058281137e0ee41da8131173a2c1c21889c3082616341b08607187e1e0a140c151132a04a45f382e3094e119c1a189c284ef1de42bd878700ee054412f82290ece0a6c2f886d30a9203ac3ba84ad0026002c00784ab029e16643b589670e761c0c06d876504ce08bc4ca897d0c86076c0d3817f0ec21d7c26986c9009a1dfc0f686da84eb04a451a425f81d61dd43c3877900ee12b4009800b02a2003c255856b021a041c3b182450816056c2cc876b0f5a1e042a18995037e06744e5876101db134c27b40eb8f0e1de403b84ad0026054425583a1073603b4075859d0efa0e3c0988229040f2bcc0ad41318ef21d9c2a489c881db1e1c3bc8077095a12ac2bd85990f0604c4029815b0ece0a6c2a485f10d961b3435d85fb01da1494298827b0ec903b60ad87670f060fac1d084ad139a14fc5e6872901ae03b4381415b82a209d2098c78307421de425685390f0214a42a189cc81d7004c3bc83eb0f0e01dc0058151001e15ec2c6876b052a03ac3c085430fca1b3435385fb0a5a1d9409881070e0608a439d823f022504c6142814f0496169c10840eb8f0e004c3bc807702a204c42a480eb0ecd04c600984ad07420e6c3bc8077026204344b389c90e760ee438189bf1862094a098c01300ee0544075c229020e02962d3862280ef12b4009800b001e15ec2a0856314ea01dc05281310ef21e1c239815b0eea0fac075858d0ed60a542db86d10ade11fc0948a6f094e1dc41b084490d0903ae25684ab01d5056e09887870ef211cc052807714ea12b42b185410956056c07541e381b2041a0adc409029e14d43b281290026002c007857b0b1a11fc537876b094e1dc414a826706f60df42db877f0db61b2c36981ed147e190c56282390e5203643814131814a29d402984ad0ac604a4009813105561c34083841103c611fc0ad84a706f6014c2608a2303e229da0f1c4ad0ac601dc09882ab095616740bac27f04b9058e0a8833906760752098c0a514ea01dc02984ad0ac604a40098151095604c415d827f0e1a1674083847f0822056c253837b0982046412f4131895a158c528813114ea01dc05281630ace014c2a08129095a004c00784ab029e15ec2ce847f02b60b842b784a714de0d841bd837d0132076417c8b9d08be05d426e81f7036e0b6c031804103c62b7c36586cf0cba1784355820717fe1f5c35f86ee840f211455387ce83c720f44268b0110e105d62b3878f0f4e1e743c487910f361e843ca829307da1124444415588fe1672098c0a5001e055453a8163026202640be8053095a158c094817514a22f8423f815b098105d61be82010ade0b1c25382a308fe2f820b1c50912a905560528a75095a158c09484ab05c2056c23f8154826329d403b80a5026205f4094800f095607640b1830b15a213020b1c0a5095a158c255830302ab29442ce413186f612d417084d10091029603b84ad0ac612ac05280eb8b3a09fc52840a5829e29d403b8535095a158c2a080130016003c2bd858d02620a3415d82bf043e0aac04f80a50ed61de43c387730eca1d8c23985b709d21b3c35580eb0ebe077457d40eb896e) (ReplayFast.packedGroup 6 0x1409484ad02a2003c25584a7151216fc24085c70b860e7c5268215013e08143528203040f0eec1de899a8407054410186c2840b003c09480051512129c2e385c3042a027c2558481149a004c256839f0b7e07ac1708155021a02ec102820708ce1b0c1dc89e4840b004c25680050252129c240839f151207ac1708155021a02ec1168205100908b610b8612840b003c09480051512129c2e385c3042a027c2558481149a07ac170892483d705040098155021a02ec002812902a2003c255840f03d626f42538a890b7e12042e385c3149a085404f82050ece20143e38089123608b4117867f077a24da117c467128108164ad80f7124a1dca101c3b913390506002812902820b8417789bc828300140aa820301760624009810d028208c4102822f097a00140aa820301760624009810d12ce2574309826b173a13bc595414180260504583860b086105060aa8711040a203411f80bb07e21d9c23a822f0ffa130c25e81ff000a080c0c48013021a05440a786a5045a12741258805167e13bc3e385cf06ba0a7415e8081131205040208c110c21092e168896a845b04a42538a89045908be05d8155031200141018013021a07ac11742318a8e25b2117c61312d908b64028767001e171c2e182150f8e027c044822b837e244a10ac151001e0852102c00502aa080c05d81890026043409484ad02a2003c2558205137a129c240839f149a1a943098206842b074c0ea81f30135081602980130016053c20485731411080e09484ad0b7e1fa42af41eb80262c1c2bf84308313062439d870282ab0014094801302a2055402982430482091408382290b7e129c009800b0986069e20380e282ab00141578129002605441118225020e16fc2a984a7081e0472074c313098502ee00281290026054405d810d020e0abc12282250b7e03a40aa84a681d3001400980bb021a05441578107048a08942a980e90376069c53b41bb89860e1425f41a7858612ac4c281f70343333c26e417f82fe05440adc15b122d05fe0a8811b837a07044c840eb801e0682074ca230175035e0a8811b03a502ee3bc8005025212b40dd80d70b7e17042de870d100e157c07580e90e3a104412984a702a2003c0bf89910176074c3ec81c1122e068605a8098817705444c8800f0176046c04c87d90382245a0bfc77901d21c740a8800f02fe074c3ec816d037a06fc3ce8abb124d05fe00780bb02361f6404c81bd02b706fc493411b8176002c0a8800f03aa07c455a805681d706ec00280d70b821c3440385bd0ef203ac40b829302a2053c4a4894d12c606fc3ec81d30ad207c40f981f50f6e1e743788875035208c451d40d78af603ac0ad8877000a046c2c380d7102e21e4136803d0826054411488070ef20a4c255814f12ce25244a6895d042a04ac092874d03d606843078639034e05fc3db879d0c8a12dc26c41eb82a202040de87d905662cfc0e881f310a6021437841a182a2253401f89670452201c3bc8129095a004c485894710a6191c5108281151233e44b040d7902e054411488070ef212b4074871d0c46068429f80d70405056e0dd80eb000a07ac0ad85870235056e2b281510452201c2568879040a1fbc29d852b02b508163bc8565040a205a0f5c565037603ac40b8779000a046c2c381eb040b0774101c1250e9907ae43c8565095a08143f741dd895a053c1418a9b042106ee3bc80eb102e0a4c00282bd058a08b4029887703761c7410187ef0482092439d879d03ba08ac134826d0f6e21e426984be83bb05440ee81eb0fb21fcc43a422b87fa17fa101c1bb0e3a014c43b82c5057a1de40758817052600140a88267040608a412185410b7a1e740e987d903ba29ca101c20303761c74029887701d60014256873b0236161c43c82058a762ea20ddc05310ee03ac00284ad02a2091412588070abe1fbc08d858710f214ec295896502b7264c10b89cc8237205c3bc812d10e503b620483b081d71de400282a90b2221cc093825d04fa1d32052c3a1002101de4128543103d001613b80eb0ace01dc0098151029e15ec00280ed076e046c2b5810d020e09140ad8225057e02941028a390456288c0a8898f029e25e40cd88e90376060c3d3422b802601dc0758277000a03b408d810d02a2053c1028a39020e091411284ad02b6159c2b582bf014a15ec1cd8a2301b2066c117822b12e508be0a8822b0966264a115c1bb104a04943ae41bb8a86207c3ef87a30fea06fc0dd8afa840b01dc13b800501da046c0098107021a09140ad84ab095a2eda052c4ab095a02942cc411b876e0ef4256801302a208a44b0819d073604c42048053133215e2076c00504ee03ac03b84ad02a212ac076822902360b840ce813100a600f465c8a6c833b150c2a38810826322542a4880c8237054411484ad0026002c4ae815f0776062440889b90a860e6c40680db1346188a076c00504ee01dc2568013095615ac0868107048a056c2cc859d026203b43f18543014a1f7a076c151131a04a425581bf037a26ec49184fd06a60d0408d84a6800b09dc03b84ad002605442558005040a15ac08681070fb209140ad85990b3a205c098898d033a06fc3db80ed1375081643e84ad0026002c0a884ab029e08a4403854502be21dc170803d00a610342cb87ad186214d409180e282bf05444ae82171319))))) (q (q (q (ReplayFast.packedGroup 6 0x2260a884ab06fa07cc27c408786c6111457b40598682003c255809d071213e2028c341001e071c05b809c8087143c0a8814f097e12f417a819a800b054400280bb024212945f38141020e048c0298043045215e44b6818904a6010402b82f5098201340cb805905662cfc02840598956057c05585c506660b1c1bb85ab09b101460a8800f029e07c40cd89cf03a1010e0918053020e04845f380bb000a05442e085bd0aa6014402c8043010e0224050c1f103a502261bb800f0956057c0ec858117bd021e0a8821502be021c3b987d310b2078404486ed010608ac4844089900a1f4c14b814f014207f44828989058e0fb4020804d04ca1c6408a82330c79021e10a815f06c2053c06b8085070e07f44c482c700820134132808701121f1c3e5870b07da0ba43008114810f1d9c3b1877f0e060a5c0f084e7046628f2042c0850ec6021c36d40d782a2003c255890d1212244c1688329037e243c3e5837f0611010e0908be7020e048c00285c10b7a154c02880590016010c06b8c46810b022404286e081af041c091812117ce00142de855300a2170402c8bb28087094c5d98151001e12ac2608ab506f20dfc0ea830901ae03dc08780eb00861e7c37684e70ded03ae0a888d711ba03ac46f410f82a20a3c2d0890881ef05440a789571296060c47040d782a207543af86dd0f421e643c484e7010a244a02cc151001e12ac1bd838107120e1410a830900ae094c25b80d700b2235c46e88df11c203ae194860881af043c38240578712002c5644051800a048c2a985bd0b82041c0908be701760624129804101ae03ac02b8051009a12dc055c0f70ec61db436d877f01561dcc27382d1010e24e2055c1df06c2004c005800f095615ec1bb81d90ee22f7c2c385910f061dac227826d0b461b042f086ab015607042bb40f786c2003c255847501ee1f1c40587fd0dca0fb404189510bda17843318499024e20141bb81d910022f7c2278587101d049e273857080af03ac02083610016080c093816d01ee1f1c40581e300ae1ff41be83ed100a0ba454b8c1883c70e1c1bc86e5100a020c273837482db054400784ab0ece1d8c0b684c1070e0de41bf86db0ee60c24332412780160e241c280568247041c0908005095a049c0f181eb020e05040908be7094a02ec0a88229031206ec127812300820144026822d01ee1ff437284bd06f622cc402422d845a1d9c3c0876d046a12f41b0837b0ee6081e168865083c7041c090849f000a003c0f142038f1a03dc3af41e3956a057c15981e309e212f20f5c1070282259c0838121000a12b4093c5c1024d078e25681510b9e074c612855e82bf003c04c837d013d049e2af870d048606ea083c14102422f9c1b080bb000a12b40098151095615ec073810d020e0abc12282250b7a154c0af839f03d6166c0f18a7b024e1df444287f108ea0fbc5be823b0a561ab454886850ea2112c06c8866824f0d842238203024e0fbc1f58206824f111c236867d0d2a1a9c1038b7d0fda03640938734840f21ac06c81270ead080e3c0876507de09c45be852b14d507ae157858919a6333c00784ab17be0d840058215013e080c1c4838509a601f40f5877d10ae20cc37988430f760b44042806911e907ae007809f03d608bc1168206840707ac00784ab17be0d84118838704060fbc4428781025a207a101c203001e027c10387710ee61dfc36d876305f6139c043893e8463003c04f81eb045a080c103822f8ee21db43b9844506a9081e32f8207025a1f22116c3ef07da20da103c29d011217cc20d84171279080e3be8857110218d43ed41e3894a0d8425684ab0b36221c4498a7b08da0fbc29d81e306ee0e0410a822c83c704a442484450d2a0ec4436415f800a004c0868151055e041c12282250aa616f40738141024202ec2c3815f03c6081c10184a5093e0d8456a837707020e0c10a81eb045a08bc3ba844b06cd08be125822f10d208c442c424b90561f2c41486e908960a741b7422f845e1f5c3e9823188960d52117c29d0c6a213c376844b010617ca116c78310ba223431a87e0840f127c094800f095610dc6698308840b0de425e420387de0fac43541eb88ea11c43b941e3894a04a425680db0a760ec20afc0050b22161c009810d02a20abc0838245044a154c2de80e70282048405d838d173a2dfc0af81eb03c61ca43ac847506c20efc33a863f089e333c3a041e38026078a0f5c3ef01b21d5a0afc0e717ce0d840af812506c21e043c183ef08a62fd4238877306ee0dec1be81d90ee21dfc36d808100ce2d0a0afc769103e208423a83ef08a62fd20a0c005002605442a08141021a16bc08341418a8204845f380bb000a12b4009815104520504583839b0b22256c0c483bd01b2057c3b387fb024a1cda0aac4ab06ee0dec26c41418a820544114812117ce02ec002800f0956053c101822d0ece05540a083b703d62014102809b013e0e0c1c480b3120508160a8890d037a02143e386e5056607ce0f981d083d70544114800f167e0df43e38099037a24320a0c151040608a4007896f02821ff41688805167e0df43e38099037a24420a0c767001e2ad41c38379028224420aac12117ce02ec33f87b082831b940428804824305040f5815501d3104409080e884071a94103899d077226920aac1eb05c2004c0aa810d0176) (ReplayFast.packedGroup 6 0x9ac1b284710661037611c823d0fea1e8c06e8ccb0082042a090c0130016097413e827901bd02c6009800b029e02c466180de816304a414580dd058e04ec3fa81db0162018c18886f8823f001415a84ad012201ac0338129094e02a405d8013020e157c339854101ce0fa4005814f1412149429c858702422214435844310ee11b41c7811e824308fc5548bc0823b001415a84ad012201ac0338129094e02a405d8013020e157c339854101ce0fa4005814f0e3a04742038a090e36149429c85870e3e11b41c78443023f0efc1d186710ced047615a86730e461c745d58129094e0fa400587170986332c02a8197023a01cc163823b0e321734387847103ba1c941aa84530e01047638b800b00820154049871906ca081a083c2b50822154c4f340f9800a024403580670252129c05481070177004c06b80f88153019c094806b094e0014256801302a212ac31d814918e2166415682b10ac6047408f8b9d017602a44e48995137e259c0df83b90fb102a631d80130016053c05440bb8026047c5ce84ad000a18ec0358149055a158c09040a9815202ec204853501c504860a889cb12c6271433f8990823f001431d84ad00d612ac638859d00ce04a4253860b086d047625584ad000a18ec0358c710b3a051c0338129094e12bc0098bbd1a2e29e2088c50316861aac37185db0dcd043e00781f903de0272085c11101ee17e444987570d76114c2d141078ade29d2034c01300d103e60848b770822047206bc151199102a62a08411021602ea035c005095a12ac241848f00d6165c15381748123024416082bd00ce00140948b2700d6129c08f81488123014c00282bd00260b04593806b13ce090c2618005057a004c1608b2700d6279c12080670252129c00581a680d712b42558483091e1672034c00b01c1019e289849f000a004c0a8814f00d2014c03383870982035c0fe819b016a04ca033c00500ce01a402984a5095a004c00584ab029e01ac18b80910152136c29a85a70af2158c156870d01f2037a054c4ad0956135c054859881230dfc1bb8067093e001409484af095a004c00784ab012202740a58133054e041c2ce4091800a019c08780a1098101ae033806900a6129425680910ac6048c2bc406580ca01ac3d9409180d2014c002800b055a1c3407c809102420de402a812785b61302091c4ab194504860028067021e0ab40488569093e003c04e814a812f054404b410f82a212ac27b84f506820ac41bc81d103e21302034c067095601a410284f480d3019c00284ad0ab601a408580bb13be081408782f6823306ac49d4097812e0752087c0a1097d042e0a882ad166102ee087813110ed01a605d84ad00ce156c0028013001612fc0858109145a127c0a884ab029e12f41bc84f5014201a40a682bd057e066a087c19d10fa1514403410b855a175a050c1510562028207bc23f167101a600782050139019e03380690aa6144c2558ccf037612f417a824305b61372035c06500d61cba05dc387097901a600980bb0b0e042c256839f029e019c2af85350016043c072406580d2019407b40698db201a43a0410b800a042c5d5411583b2249442c410f894a117a085c067000a02ec256855f00a60ad414582c719d606bc05b800f094a127c005832300f9041e06c8a7881ef1bac035c46100d61b7a075c1f7098102ee28984ab01760dfc26c40bb82aa144c25580bb0706136206bc151029e07f4026819a8177001400782b500ce16f428980d7013a2efc24f810b023202ea06bc4ab0ad2136a05dc4ad00ce157c0298513000a0ad425580bb058e0fe426040bb80a60b0c53b84c0811305440fa81d280cf001424f8c990a1e001415a849f193202ec02982c502a212ac0338081020d019e05d805300ce222c04482c1058a127c0028c9909c212bc25680d70f7e25fc031843e81af02ec029806711160224002849f1932138406b8ccf108d035e034843e80cf02ec04480d70d3617d4075810f0102045424f8005193201641a0830f05820b14270836100ce04840318aa110b203dc238808682430c3c255814f1205045616082c5029e21d4550806300d206dc3db4067829e0fbc1fe83f510ea1c744318aa100c6019c03480d9036e1cba087c005056a127c64c80bb00a60b140a884ab020f074410284f881d7022405d8005093e326416082c509c212bc25680eb020e1ecc422897f00c610fc0408baa820f014c66740eb8176014c66780ea81af0224002849f1932138406b83e710e9035e0448005093e326405d83ef01ae13841f38053199e211206bc0890176001424f8c9905820b1427080d7061e0f9c07bc4ab0b022202075c4ab1921035e1878361095611b422284990cc232442228361095e12b41f387bd12fe018c18a40898176001415a849f1932022416082c509c212941b084af095a12ac37886f701ae1b7c4bf832309b21bac2c386f308da1114075869b0a0103ae02986f906c2107436a824f0375035e37b84e106c212ac0d281e709ba14141bb837f0d2613e437686e90cc627b4040857081130e2404440bb893e001464c82b50026054425582250a1e010c31d8bab13ce014416385ab09b205440a7837f098204640cd40ab83de07dc19983790f5d010e28784a5095615e458484bf00860de40f884f8812312ac26e408989560df4044809109f1)) (q (ReplayFast.packedGroup 6 0x16404c8057090a121c27c82f71262020e04287730dda020c3e94057800a04a402b84a700e7100c20084bc80af053c09184ad095e12ac26c828912fe27a40fb81db057e0114481800f00b20264002812906c232ec09d805700e6024405580bb016e1dfc3b1876503820a4411b868081771b6c09286d8816f049423140ab8ed21b9c04187c88123053c2558903122a07dc162812902a223440c181bb098202ac48f83fb159e0bda039c75f0f1e049439640578016311a022c073008a001402b80b7012212ac007800b0252122405383830612004c5c68b6101f6278205bc07300ae024410c8045000a122409484ad0026003c255814f016e129c1c3838307120c245c68bab16c203ec2cc84bd0a6a30d205bc0050802100c0398057012208642448129095a003c2558b8d17560f1c2cc84370612134425e407380e60112053c4a7080a029a05ac0530979029e05f80bd03fa2f12050c3ff01c1024602b8005091212b4255814b17560a9c2ce406b8016019e07580e280b3053c1448a6280af016400580050912015c2028129178a0ffc009814f033200445044059808a001402b8401080a100c1ff8013097a2de40758c3480af011400284890252129c1c38389016e02d407b4051815212f2022c045000a12240948051080a129c07d806b001e12f40dd837b0a1e028404e8090808b0014244812900a21014253836101f601ac03384ad0026002c00784ab029e094c0208057008a016429a8b8d029231c4040893505760ac42ce837706762d840728ceb00c6106405386f70dfe1b8406b84e50221029e0538b430bde20d443488450cba19ea022c489056a01142a883e480b3001424484ad095618ec638859880a300142448129095a12ac0a7805901760a0c07c8053080614d42538a9f0b320ad40548bab00a20b1a07cc06b0016015407580ba808b122409484a70afa011464c83db029903ae6628ccc8177016405d828b000a04a42568013095603ac6758c3501f20ad42ce85a700f103e600284890176004c02c828b19d630d467a83ff01d601ac09484ad095605240a580f900f20c8c083859d07160ec41a083d5193103e62d380bb80d6002c02a8005091204a425681510956053c66883ff094e02ec29d805301d6166415a8bab015201440cd87ae81d70a9c09040bb800a04a425684ab00f2165c2cd82b5024101e61ff810280b301ac005800f00b201ec03c84d501d603e2043c053024d01660028129095a004c00584ab01762a7c02c89e107fe021c2cd8103872e0ec2043c00b029e02ec0358055010e040a083c00f06f6142c044809c80b302ec035800b00aa021c0a78059020714d42614059800a122405d8a9f00d6002c02a8087095a003c25585990b360ad45d584c100b214e466c8b6106f60e0418440598252100c05484a709e2016207cc00b00aa03de0a8814f097a014c68140e986f6129c20184c281bb002c02a8ccc8163001409484ab0b4e004406a84db07fe2b2a043c1290026002c0a8814f0492332c0cd89e90a6e2782035c06b001602c400280fb0026037c06e80870162001403580fb025212b42558cd102762cec58140dd810e02c4002806b01f612ac0078129159e122420084a706fe0c24009800b01762d8459e40bb8026002c06f40878162001403580fb0956003c0948acf09121004253837f061212b4009800b00f601f41438087164e30d45b0859c810f002c0078005091204a420084a706fe01f40d783850956136403d828700c602ec058806b01f60d845678067056a161c16382550296020404e80a109c20374074843f11161c8442c8087108903a637c86d50dda1bac043c3fd08de021a06ec6f3087e220206bc1e103da1b8205dc06b0956003c0948005159e122420084a706fe0c241c2800b017601f40298005091204a425684ab024606d457a83fb054e0f5463940bb800a12ac0078129159e122420084a706fe0e1425784ad029e136426e89030b5a25fc04e82bf029502c6002848902521004253837f01620e14255814f0a6a1362058c005091204a420084a706fe0e14255812309ba280c0dd406b800a12240948401094e0dfc1c28acf095601ac15f814d021e1372054c5510b9d01ae002848902521004253806b05d60f92048cb8d000901ae0028489025210042538acf001e2e2c035809d028d01ae0a882b103a5019e00284890252054400781030bce0ab4612822900ce2b3c20084a717160e1c0e9809c80cf0014081815104520ab411182430aaa130a022c33f05bd00160948151000a019c048806b094e011420880a9055a15bc1124045808a019c094806b094e02440028b8701ae02ec07480a9815201140358005025212b400984ab0266042405840bb81520114033812900d6129c00284ad002612ac2078b77026602c631d8c7101620d2c63940b1895618ec62081488153019c094806b012f182c253404580ce04a403584a70c160014048806b00ce04a425380a90176150407383e9095a004c07c82b51756041c2af8673023a047c20383ad008a03dc0588836808b001407c82b5095a15ec048806b00ce04a425380a90176004c083855f0ce6048408e811f080e2eac2a080e707d212ac2cd843705f203dc0408877106e207c449826d01ba044c2fb85fd0cc61784085809701261f7c37c8373008a1a72085c83710b6) (q (ReplayFast.packedGroup 6 0x9fc2ce843700ca015a02cc151009a0aec11280050e1a0f6409483cd094e0f5407e8b11095a12ac2cb843700b201961c1837f01b901660a8804d044a001438683d902520f3425380fd1622003c255805786122b3c1be80dc80a3001425681510956053c4f4824114720c741088559050a1662026c041000a04a4009800b001e053c0268acf090a014402b807d06fa129c1ff840500b230d450489e904922c4a02cc057025200140268acf090a002c020800f00a201f41be84a7080a2d7c20180eb009a002c020800f00a2015c03e8013000a1214094837d094e10141ff8c3480af015c0948005009a0144242804100b201a4255806280b300140268059090a04a456780e902522b3c260405980ae004c0058151029e01643648a5b033501660288041095607fc26e405780a204a4002804d159e0104255805900ae019466584b709b9019609482c10275015e02c8051009a010400281290026002c255814f00ae018e1bd84dc80af121425383ff080a015a02cc005009a12140948acf00b2100c08b4059825200140268acf09850146002804d090a04a456780130016053c1bb84a707fe10145048cc501c501360208045000a04a425680130016054400784ab029e01340ea821501360af415282b3009e167402884a719b2014e2028a0880a30e24671404d801e011404f80050252004c005814f009a013c028805301060e2456b8bc3094e0ffc20184050986015e0cc8a0880a70144026804f001e011404f8041000a04a4009814f122a05fc3d487630f9204b40d587db11e62d040318b61086e0b7c1c28b1880a301340078045013e0144043800f008a027c02084ab124e05fc0298763025a1f6c2c384da80a720743e484e710290146026804f008a001409480831786014402b805307f60adc26081fd058d015e0948005009a013c0228083178612f2028c129000a0134027804501062f0c25684ab0576015c14280510b31015e1608129000a0134027804501062f0c25684ab097a0fec2cc859d00f20a2c139404f800a12b4255847d198d01360228041000a12ac027804d09ba003c04f800b029e015c03f8c7f0106019447b84b311e1015e09480130016003c13e825d02760af403e827b0712129c1ff8c32809b013c055804d008a01040028487012209fc17b800f013e04a40058057027601f456b800f013e2f240314057801e027c005807f18fe020c03288f2809f02ac002804f090e024426882f6809f02ac02680050252004c005814f009e129c1ff8405064a015c12e82bd1411015e009827916e9013e1c082f7055202a4667404d808a00142568013001e12ac5c28309061a10cc2c8804d05ee0e040bc404d880610142ae810519d901060228005025212b4009800b001e12ac0a78057008207e403a8071009a2b3c2008387094e11f424380910b3a134c144825d02460af41528a5d013e030402780de809b015c02080590172002c03880050252004c0a7807b098212f40268403094e024429a80de80f7015c0208059017201c4002812909a60244034c4a707fe0eba031c92502fe1f4a02cc06900b20b6c03182bd00a60034044405980ae0104034809500b202cc00281290982130c26984030122129a02cc15100b20752034c04100f6015c0208045000a04a4007815f013e121425383ff080a01a204cc00b0026021620280a080d301c4034407b95ae0212031c0b505b501060028013001601041ff8403080a100402a806680b312b40a884ab183e0cd42e284d309e9010602b81a5008a00141d98129095a054400784ab00b2134c020807300c606e460f82b316e60a942d38327159e12142ce857d0982104c216817d00f6026405b8a0b0966278a04cc151141612cc4d0407b82a2053c03d80b7141625d203dc14f1416260a031c005025212ac27c84f712aa2b3c5448b0906ee048a020c00500b2134c0948063159e12f426085a71622014c1fd8057036a002c16d80550082003c24284a706ee01ec0be81a50252001424284a706ee2b3c02284ad001e12ac05d8b890b3a0a9404c81d901b20b3c0bf87630dc21f8c3e587cf0fae11ec1f982e6817704a40028485094e0c9c02283b302a2104c2c682b7037207540b1834f017602dc50589b6817705444c540b7807e28a2055c14f049a2602031c04502a2003c04d81d5010601642698063010f0bdc493406380b2134c0028129090e129c03184d70715018e00781290956001402c85871712121c253804502a2026c0ea808309a6015c03182eb05ca04545a1878a80e7026c1a981e480b304a404884a70a26024402b84ab0646136202bc045025212b40a8800f0956015c26a84d7012201cc0438059094e055404d84f9066a307a043c059010d024600284ad095611f4413407380b2015c26b80731a1a053c02b84d709aa001425684ab083e07dc0a28599036e0aec028408780ae135c09484ad095607e41c18441028a129a042c087097901ce0028129095a12ac1bf8b99104e129a02cc05709aa01cc0024057829e001409484ad0956015c26981fb07c2110467982bb028a166c2cc808500b20e245bc84a719b20eba042c4f10ad1016625584ad0b32166c0a28045000a04a4007809900b20c240aa84ef094e0d741e485ce80b30014094843704a204a41e28513094d015e0a78045000a003c25584d91206) (ReplayFast.packedGroup 6 0xc0c01e8129000a11f421c8043072e06e425680130956053c0bf84f909fa0e0405a811d0b960aec15e8cd10422134429c4049824a048c094800508fa10e42568013007a01dc2538cf7001e12ac1848acf00860e5c0058067000a09840928123025211f421c8397002600f403b811d02a2129c1e38229037201245228147001e12ac1848acf008612f427782b70a22130c256800b19ee066402a82c7014e04d404c4049824a048c094800508fa10e41cb8013007a01dc08e8151094e0f1c11483c3095a33dc00784ab06122b3c02181b904c2002c0248c9f016603ec261810901260adc0358b2913c101ae0928123007a04a4002847d0872010c00784ab06122b3c03b84a7095a004c67b839700d504260058151001e053c6368055022103ee00782bf040231b2059c125024604a4002847d087200f400784ab06122b3c02184bc80ef003c255830901f60ce40bf404388fa04a400784ab0806129c021807901f605fa021c12908fa100c25381b9001e12ac18180b30702027427c817e807b049400784ab007a010c18480770806042203bc127000a0984091803d001e049425580430612207c03b8ccf02f101de091803d0252001423e843904c2049c3e48151078a0f1c4a18229104a1fec2a289b2808700141308127024600f4094847d08720e5c00983b30f9204940a8832709e6058c41284a7023a0f0c201898b135226cc600881e807b001413081270f92048c0928129095a004c021803d08fe058c21c8cf9094d00f60028261024e01dc41280430956205401e84b5103a13d4146403d824e00141308815102e048c021803d10260b444d440778246010c0028261024e1f240928129095a004c00784ab090213cc21c8309073610240714043800a098409387c90246049409484ad0026003c2558077090213cc61d84f108720c241cd8043097901de0028261024e205c256855b00ee26ca091c125025a048c0028261026e10944d6412d895a004c00784ab13a20e7a092c9ab024a04a42568013000a04c41ad8485087604b2098c005087a09840938987103104b6091800504c204e2093c25b02450496091800504c204a425681510956096c4d5898b102a04e421e843b090211f4250881713520ca416889af102613d425a80770ab6119a091c005136903de0a880f6824307044fe411f8072316a08ec521148210bc1ce40958676025208dc0d1144901e6266830906160ce403c4117800a293a061c521137a156a037c45708ba0e62025c1fd070601bc02580c2821b018403c83070632043208ac9d9037e27d45ae411380c224d45e182de82230af40cd410f837e037a086c93501862cb415f8a988217001453e410989920c6c18b81791711041e4da85b5135d040e002835681ff11f4242830481f701841a640f983722e6a07bc51d16a503ae3258b6881d30ee435a40e5884a032c12d8ae70d5e19a42d9862b193a13f203cc42f00f1038e18d8317094d038612d89b481bf085c06f817280a7085c02980df8c3a153206ec921037a262a06cc2df05c60f5c3124063868a13345b881e90a12018c06c894311fe161426c831706360b7c17784a681b30d140f482cb16ce32dc007855716a5018e2668063196d035e0308a4517ae0d2c22b809f028610e205fc3b70d0502ee01c832f0d3e321205cc32b06b1008601080a0816b10140bc40b3880602c61c181788157131413140a9863e2912050c2cb0e11026e0de8a0d0ba102561a484a68123096c5714089806a2d42043c0890076021a044c089121200c44664089806e00d4044408d971a051c24682e2811300b446b4087806a00bc4674083971e2ac203fc21309d901f612b8413079501ee08d815a80f310a42534075855a03fa039c485172101c6110810c80d3116414f401193ae0042032c4c519b90166065839280af00dc046400985960022029c03b02e10146291899e809f11fc6774045848623b2021c4070c4d01060c58575097d00160218005008211f4566404180820112026c10507c901160588043808601440268045000a12ac029804f00ae14240314053800a1694026404380a2013402280050252004c00584870b8a16f402182c5049e092402c4043800a01342de84870026002c0a7804307fe014a021c1290086129a02cc065094e0ffc07140578252003c25584a700d201640a8805680d30d0412f807280af0a942d4404f809e04a402b84a680cb12942eb81290026054400784ab0086093c08280650afa0f92032cacf08022f0c253809b070a074427c4051809a00140948051159e019424381e880cb04a400280510802129c255800f159e0e140268b8b008a2ad427c89ed0085018e242848709e9016627b837b09f9015e02680410956142c27a837709b90146575804d80a20af4026824300ae0b040028b110252130c20084a704ba013a02bc051009a090c0028b1103750146002804d17722c44020812902a2014415f8c25044a0f641e684a70956145c0d04051809a01040028129095a004c00584ab029e015c16382a3009e16642ce805900a2019403482df06ee018a034cb99070a1372028c4a500a2010400281290026002c007814f072e2824072813b18962a4a032c4a507be087c1ee4059894e33d40294057809a00145888129095a054400784ab05761c3411283d901fa0f341ea84a700b2)))) (q (q (ReplayFast.packedGroup 6 0x1384056890b1256031c0ce819b014e06220cec25b084e2c5c35b8a13190627f2056c32d038228445ac8968806b067c056819b006a025c4934035806a025c4b140ad833a242c4958927018e2c5c213825b0bb21adc509862f064e02b20cec95b033a26d20cfc917129a265c0cec25b0ba9066e0cd88d1006a23620cdc02d005e242a0c4cb4f195a2c545cd4175876623aa092c8fd024a239a0a0c0c9043904d637a8375110504762e885d90c32066a02cc09b192a0162007c3cf001d043e08e89ae814b0ca40df8ae0810f01740ba4059820601644d6407d8b2e083c2cd4059810e029402c801f003a26ac00c8135135223f447384a90136108c08789af028201f44d94141876e1a1c28485a7142904d609a88fc814b021c05289ab007e276c31780cb17d2196c2118a1317d6055c193830f02b626ba052c08700b226ac052814111ce06244d74141884626a44d78bc9028206fc193817f11f9056e5b8815b015506060df83290fa9035626380d5173e0c3c27f8adc82ff06ac50540b3865614240de82d50c5219540cf80b305f905e627f8bee82af0ca4650407380e626b2063c0c71215054610682c6811f2d34047861f0766281c1cf8413172d029e1e88c3080b3040c02c40938a46054202cc921135a016404380a7012502260448a4918bd042e0b0815d1465029e0b589ab01ba0cac2118a0b0602055c32a86191a01024e04980a593520b24265810b013712cc4d8409380b2021c4d589a900e6000c0bc407385e61af202cc9ad012601cc043892f007e12cc02c80a5126501ce04380930252032c631864d18ca187c01f818101362be40be8213014e27042848aeb14862f445c58072814f00fc4e080a7138504a6065842317b5029e1db80a705ad024e04984c713aa0b240bf40938126021c497892d059204a401886bd05e6234a094c423019605ac003865b05fe0c040ce830f064e02ac0948b73183d024e04380931356032c01b800718cd024e06589d3084600dc003865b05fe0c045d0830f01262eb2008c51b002105e649088e702f226ba0c0c32f0301028606280a0830306fc01b8ba1035e322404d85d100d606a414c86910302289c5f78a3b011506be01b81bd0bd1021e0438976833319b432583b70729021e043819918d229644d64087810e07140cc805f0596133c0d78131036e26ca0d7c3b90196017c01f81ae838b06640ddc05f004e0b2c09d895a836f05740dd41af800e27c20ccc8fd036e021c01f8199035e031455b89ac835f06ac00f85d90c5e28744d689af086a2f5a0ccc1b7010e133c01f8061003e032c5f48199059606ba0ddc03f0332188450f41b79242021c0db8103135906de47e81bd019600fc23241af826226ca0d3c03f065e1a7c50e419d833a249a0ccc3b713e1051e018803711a5021e0d381af010e0074538849d00c605ac26782cb021630e468b814703aa066425988ee831300c40ce4087834e06bc538849d00c606240b58c391a2e051c0ea8199010e06744d7419994e230e426782cb004230c4178840500f23154114819917fa0c7c2c7858b0b26137c15b81b4835f069c68b84cf059606bc01b810b096624ca0d7c189034e345c065806302d6133c165810b00f612cc2328906834f0b2c267810b1201068601888d48143009c050419d93b6187c0cdc62f13b2056450e4197806e2e840ac809a832300dc04d418b8046005a0c4c12d0596133c0bfc10b0966271a0bcc183116e32920bac027027503ce55e80f311d505162108329037e00fc1808a0b028a1952079c3b301e505c628484da82db00bc01e41638842284a0afc1c51609056e0d281b9033d00a61d984130051055619489f316160c020a8c42b1619003619382e50019036619e80d8829f063465a414d8a3a02120a5c6590601003e25382eb001d05261e88c2e821f0ca408786550601051630c815913b1050e0138134800b001457740a1800a02820a0c005166d04ee0028a1a827300144654137800a291a034c00500d104d600289fe826700145524131800a2982096c00515d904a60028c08824f00146054125800a2f52091c00516a504760028b80822300145594017800a005a087c1bf0652043a03ec5bd0a1207a4602832703720b543148655034601f4180410f8d1213aa084c32906b103ee2da810e816f2dc45d38c04816b0f4c033400f801e0b82059c30f012502c61e98b5b01a21152053c2e515d5027e0be8c26813300146494097831a0bcc5754093834a02aa047c32f038602da036c025032a2f240368b1b05da023c63f4085800a27e203cc005096101de0158b1c80d700dc50c40678a3a034422a8616801f003c16f40558a422a3a027c2090321012600282cb1951010e1108cac801b00340f485650a9500860028020807b284c4538a8c80270f4c0688398801f0f0c1a7400b89161722002c0050252003c2558125024600f40dc800b002605fc021830909f213f41c08481094e182c21c4043807a004c0bf800b024604940028129001e11fc02784390c1601e2009c00b024604a4002803d0372004c21c81250086182c04a40438016048c0948005007a06e40098439024a12ac0078309013a0e0c04b4013801e2b0a005c03d0372048c09280050252004c005800f08fa10e402483030086027c04e80b1078e052415d8ce90109010e09281230092) (ReplayFast.packedGroup 6 0x26b2038c02d00e2002c632862f007226d412d8ab1192e00cc0d289af11fa0c7c0554071995e026a032c1c1065e00e405d82d90256292a02dc0390242040c070405581ee26ba022c10f136900be4d680bf136500b606589ac80430b34010400b92ee002c4d44021819e1c52005c921008a002c0098069001e26d447389ad005a0152005c00b001e26b2005c045004226d4005806911ce028403189af005a096c090400b80c6008404880bd11ce23f44d7802f0356028c0e0817b0016012c45188a1128a2f8a02ac9ab019601aa010c00f00aa30c40c68cad05e632cc08080fd00b613040108c7e808b030c4d4402f935e07040174041898e0cb40e080d5034a2bf457f8629061e1a240bc8ca2803314240e58041036a02b200bc0190022011400880cf0022006409c8016808b0b3465f4033803e037a013c01f11f9006600881030022033c00880190047003c4d440198032005e4da80170022109c4bb82cd135e00cc4738b9b037226bc092832902fd005e4d5897709920044002c2cd000a026a008c017018626b40118027033a1a645d28011002d009e4d48045033a005c01389af166a26ca022c0231355004626380110b4e01140b840278b4e07240af821b02a21462011c017059602640ce4017935a008c00b8027130e0314066801312b626ac034816d11cd012e08389b2804f32c4011c02712ee26a400b804b039a26ac4da802311fa31d41dc81410d52283c034404b935626bc4da80f9065201940734027802e009c00a80c5136a03844d489af084a2d5c4d984c902220672013c1cd174a0d2c2668cfb172a01d200bc017135900660e680b71749005e4bb8017196226d40a189ab11fa06ac0414017936a25dc00c8017003226ac4d488fd0047096c00f86b101b218ba00bc261087a0174013801701c2261c40d401998de00640138023009626d407080fb00e218bc35888fc80e3109406586050cda276c0978ae7027a03d41d9807111f225ac55f88da81f7109406589af13522d5c4d940df94561ac2017c97712b6239c01780de81f326d44ad86671355039e4da89b3021226aa06fc95b11fa032423240d9940e19b44ed82d315c901960328c2281270ca4049409d81f22d62025c06106960734522809d009605da068c43900c2127c1a48b2e81872d1c0ce40b5975e004a00dc02d003502c616680d1016100ce01980f30339024e2da8427012502c60308016814b0cbc571409780720cbc3234095877a085c052409384b6052a044c32f0382022200dc01b0ba502360df89ee80e70ef407d406f8992018404a80e3061101b606c80aa80d7108401e4055986232b42aa814e802726ac039800f801e0f4c0098b7b135601ac0818013001e034402a83d306be26cc4da806f135d01ae0c4800f016a0672007c06b1366004c049808d00da257c007894d12c6040c0378968811b040c009808d0206025c08389b5135e06fc0b980df0c360ecc34588a4811b0d441af83cf0119025e007898a81270d7c1e78351020602365b8894303d101fe06781868017327c00582e2801f004c27d89af001e01b6009834716f60f0c1e7811309462f24086400f80ee033c007406583722d62007c9b3001e1384009814301c225dc4da89ab020e23f421381ab0b0618b4558400f8a46004c0678093001d004e4908065012e004c031806d0a4202c44ad406d80fe26ba032c06b1366004c031809700da01ec073822903aa098403280e117b22e3446088bd0a9222fa036c0e700da023204bc12d002501960ea806481230cdc17582de811b0234009c013135502360ce84c9029901fe4da895b01c226cc545832715c501be213863080d7033c02a4065935e262c10b88b88027040c03283d1186201ac17c80650a420f440678a5f07520e9c1ad82dd018612ec60e806700250196037807700ca03744da8b2116b101be035806507a630c2035c01300d325dc00e88e680cb24844ad8065004a26d44d98069042e0384517406980ca01a417c808d027e109c5b6826101c22eec45d4069802601dc472801b11f5019e473801b11f9019603289af136626d4196809080cb004c032810b12ed0196009898b12ee007404b88e680af187c3178c7c8027004c49040358592342a009c103002600d403289af136a109c0e18037172e015c32a813d0c322ae408d406580ca256a009c2c900ce0194262801312b50196034803500de01ac0628c03082601944d7406b8a420f4401b85d90d1e26bc19681c300fe01aa037c03500d2039c03740d397422c8c0c84069859205244d9806902a600d410b84c5006e05ac06e80d282a700d4034803702d6037405341498a422c9403440f18bba2bc2069c9f70a1200ac06940ef8412059a034c10301de0674034814881df248401a8069033a02d4037c9b312b626bc0838217065a070c06f806b01e2054a034c2c900ce0672032cb9700ae19540778c8c80272a2c61c80d107a60b24284833d00de02ac03284d9051201a4009419d813625da0cdcaad02d100d601a818980ee262a0c3c02b0a79034e0d2860280db2e8c0c3817705562d3c1138247184e075a012c0d3059200940368016806b040c01a4153806e2ba207bc2cd01ed031e1668004815b131c5cf405982a60162053c02b146d003e53f83c3001d019e28e8122806b25dc01a83d300ce026a01ac19f006a)) (q (ReplayFast.packedGroup 6 0xa4001800f004e23f40d58005124200b45d040058006001405a88e6800b00a447e81ab004e000c0078059135a00644da40038012000c4bb89210016001c002802c8017000c490800912ee01644da89a91356001c06280b3004a26bc00581451359002e28e808f002e056407840078216065a001c0070052000c4d4803f00b20314070803311fa02a44d7802102ba0472001c02900b2001c00a800b135226d44d5803f0842026c12d8185135e006c26280028017002c4d64007801600a402c89ad1352001c1658061013601244d9800d0192062c4ad88e7010e060c47e8013023226ba006c4c900c20b2c01f80590332187c00689af037e276423281830249001e0168009135a01644da89ab084200fc00389af023a05840384007935a26d44d5842101021384284800700d2007400f8027024a10f40578134805300244bb400782c6001c2ec83270cb618bc0ad830f1a21002e01482cd0012009428e89a912ee01644da802b001626bc02581bf19fa1c1a015c00912ee01644da89b31356048c04989ae805300940148abd11d610bc21483c500dd00a609c8025135626a44d7803f01e50096004819c804326d408a89ae803726bc09389b2802f0cac326865b0d0630a41804013899a2f5c52280d708ae2a8c068400d8596048c1a58bd7179e07a40dc84811286153c04f816e8017133406340098012003c4d48013194e005c4d5800b136a004c027800901c200942138185135e04e400640178056004c00480cf0266002c4da804f004a1324010806d001a26cc4ad8073135d00360ca800c80270024017807f12b6003c4d48013002e006c4d58039005226bc09c805b001a26cc2d9817d077a014a014c009001e26a4067802b012a0ca402b89b30c96281c4f980290601006e004802f12b6002c4da800f1352005c264801b004226bc03989b2805f005c004800f001600ac05889a9136a26ac0708427030a26bc02a805b16e216cc193814a804b1a8455e802f03622a1a00bc009001e0104005802b02d626a447389b51242037400b80a7041200944d980e1115a02940be800d135d00964908009001e26a4067802b0a42008409c84c9135e24944d58045011e015c02380ea80430b340104013807e00ec4ae4009935a004c015803512b6032401c8037124200240128bb5135206940d683b915e2069c31489af13f6344c5b940378992032401d802b00c2299c00d89a9135e0ee40218cc080132484004806701a500d6009802b019a04cc490806d0012019c01680d2803701545e7401380361a840d98012803300c400c401b935a26c40098bcb041630740be81b31356006c210800b006a017462485b101c210f413088c70a4e14bc46280ed118500d65da800b028e038445689208037002c4da4019819633fa009c00b003226a44da89ab135a004c21088e700ce00c4016803c8033002c47e89b5135626b42108019001603844d589ad001626d42108185135e015400d4019807e05ac49080dd0656282c00c81a501462ed4473401b80b62dc42d98327130e052a005c00b001e26a400580cf00362e7426784350a460b34098811700fa01441d38ab7001e00ac0b5807b0b5a00d406d8037042601342ce825704ba0a9c0d181050c520f9430c80ff1856135c563404d890e2eac0264037876610d4267852313de2b8430d83270c562ccc0d18b0f01c500d600b8920805f033c1d58a168037002c08b801b0046002a00dc00b019e00ac4d589af007e015c3258a0702a9002e00589ac801b2bac5368c26801700bc006800b00560be400988e70062019401b400b82d600bc00680351366131c17c801311ce00ac06e8921002e08240428063135e142402f81e9064e00b400d856111fa256c0d9800a80c7248447380310056015c5038d04806f319c02189ae805f00344d4802f007e00ac03289af00ae281c0ab402f935200fc00682f9005605ac49084c7016626bc0ea81d900ae06043258131005d003600680371a2e26aa01bc00d005626ac4908063006e26bc02b802500f2019c03a4079804a30745a08bb1031e0cdc0604075805a1762006c02b00ea003426389a9136626ac01f83b70596018409d895b0192085c660862113de02340dc8bcf135d003603a89a9136626ac0048921007e00340368bb512b6069410b8d06801b019c01683b7012e001c00689ae802f2a7400b816880eb147c4d582cb099e01e2038c1bf0652282a036cbb5032a04dc4d34065807200ac02d85c5035a05940b4818f1559017e26585c50b0a06b426d405b980a015601c802b039e071c0d6819a808b06f402b832d0bd5010e2ee862118f9010601b803f0341005e0d2817d1465000600b80008073064c07740118022000200cc01906010086290807880331954513808a80172dac61c806c800300044bb400394620edc19380e48003248402a805b0016009c000802100be26ac1958003013a26d2001c02100be045c0014001935a002c00089ab00b600644da80b9084226cc074804080330154013803900320672020c04312b500e60008003935626bc020809a8003002c02a80010006009c0dd83b900be0b2c04489af099a33040b0819d0bba2ac4022400589920012006c64d0d4600e41db811f001a318202dc06900ab248404d800b00e2016c02a817500c9016e02d805480e3002c03889ab0252) (q (ReplayFast.packedGroup 1 0x262c002c0290006003c0028921021600b40cb4005800602d40018005000e003c0148059135a26d400488e700d200c403586b31355001e0628142800b) (ReplayFast.packedGroup 0 0x144c5800300020042001c077000d0006011800f0006262c03b8000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21299 : (runProg 6 (evenMask 217) (s21299,get4 s21299 0) p21299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  intro h21 h25 h34 h50 h67 h74 h77 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u13 := (R (R (R (R (R Z7434 u25 25) u34 34) u77 77) u89 89) u98 98)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have good : Claims4 f s21299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4478,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1247 96),(R u112 Z2273 112),Z3439⟩,⟨⟨Z300,Z4694,Z300,Z300⟩,(R u96 Z1556 96),(R u112 Z2430 112),Z3760⟩,⟨⟨Z554,(R (R Z6985 u25 25) u89 89),Z554,Z554⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z2861 u52 52) u54 54) u64 64),Z4050⟩,⟨⟨Z991,(R (R Z7527 u34 34) u98 98),Z991,Z991⟩,(R u112 Z2070 112),Z3115,Z4242⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4546,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1406,Z2312,Z3506⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,(R u32 Z1582 32),(R u112 Z2477 112),Z3855⟩,⟨⟨(R u74 Z606 74),(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u118 Z1966 118),(R u113 Z2933 113),Z4106⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7609,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2136,(R Z3181 u64 64),Z4298⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,(R u96 Z1440 96),Z2348,Z3618⟩,⟨⟨(R Z404 u80 80),Z5541,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1648 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3877⟩,⟨⟨(R Z749 u16 16),Z7150,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2013,Z2999,Z4154⟩,⟨⟨(R u21 Z1164 21),(R (R Z7708 u25 25) u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2214,Z3250,Z4362⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4646,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1517 u77 77) u85 85) u89 89),(R u112 Z2387 112),Z3675⟩,⟨⟨(R u74 Z507 74),Z6775,(R u74 Z507 74),(R u74 Z507 74)⟩,(R (R Z1815 u67 67) u115 115),Z2787,Z3994⟩,⟨⟨(R u50 Z902 50),(R (R Z7346 u25 25) u89 89),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2030,(R Z3050 u115 115),Z4194⟩,⟨⟨(R u32 Z1210 32),Z7769,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2238,Z3335,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4494,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u74 Z1347 74),(R u112 Z2280 112),Z3452⟩,⟨⟨Z320,Z4706,Z320,Z320⟩,(R u96 Z1560 96),(R u112 Z2434 112),Z3820⟩,⟨⟨(R Z562 u67 67),Z7055,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1920,(R u118 (R u116 Z2867 116) 118),Z4064⟩,⟨⟨(R u116 Z1022 116),Z7551,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u112 Z2076 112),Z3135,Z4258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4558,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1410 u89 89),Z2326,Z3519⟩,⟨⟨(R Z377 u16 16),Z4931,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1602 96),(R u113 Z2516 113),Z3861⟩,⟨⟨(R u13 Z628 13),(R (R Z7126 u25 25) u89 89),(R u13 Z628 13),(R u13 Z628 13)⟩,Z1989,Z2958,Z4122⟩,⟨⟨(R u21 Z1100 21),(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u74 Z2169 74),Z3190,Z4314⟩⟩,⟨⟨⟨Z161,Z4614,Z161,Z161⟩,(R u96 Z1450 96),(R u48 Z2359 48),Z3645⟩,⟨⟨(R u1 Z421 1),Z5777,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u118 (R u113 Z2713 113) 118),Z3881⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7309 u25 25) u89 89),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2018,Z3018,Z4162⟩,⟨⟨Z1191,(R (R Z7716 u25 25) u89 89),Z1191,Z1191⟩,Z2223,(R Z3258 u128 128),Z4378⟩⟩,⟨⟨⟨Z263,Z4658,Z263,Z263⟩,(R u32 Z1521 32),Z2399,Z3701⟩,⟨⟨Z518,(R (R Z6832 u25 25) u89 89),Z518,Z518⟩,(R Z1843 u52 52),Z2807,Z4010⟩,⟨⟨(R Z934 u114 114),(R (R Z7352 u25 25) u89 89),(R Z934 u114 114),(R Z934 u114 114)⟩,(R u48 Z2039 48),(R (R Z3077 u52 52) u64 64),Z4210⟩,⟨⟨(R u32 Z1218 32),Z7781,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2242,Z3385,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4510,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1355 u89 89),(R u112 Z2287 112),Z3463⟩,⟨⟨Z334,Z4718,Z334,Z334⟩,(R u32 Z1574 32),(R u48 Z2456 48),Z3825⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z7061,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,Z1933,(R u116 Z2873 116),Z4074⟩,⟨⟨Z1029,(R (R Z7584 u25 25) u89 89),Z1029,Z1029⟩,(R (R Z2104 u33 33) u57 57),Z3147,Z4274⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1418 32),Z2333,Z3525⟩,⟨⟨Z382,Z5151,Z382,Z382⟩,(R u96 Z1606 96),(R (R (R u113 Z2521 113) u114 114) u115 115),Z3869⟩,⟨⟨Z671,(R (R Z7133 u34 34) u98 98),Z671,Z671⟩,Z1999,Z2965,Z4134⟩,⟨⟨(R u118 Z1139 118),(R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z2183 u98 98),(R Z3207 u128 128),Z4332⟩⟩,⟨⟨⟨Z187,Z4624,Z187,Z187⟩,(R u96 Z1457 96),(R u48 Z2363 48),Z3656⟩,⟨⟨(R u65 Z447 65),(R (R Z6737 u25 25) u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1770,(R u118 Z2774 118),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7323,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2022,Z3031,Z4170⟩,⟨⟨(R Z1195 u85 85),(R (R Z7732 u25 25) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2229,Z3319,Z4388⟩⟩,⟨⟨⟨Z287,Z4670,Z287,Z287⟩,(R u32 Z1532 32),(R u48 Z2406 48),Z3708⟩,⟨⟨Z525,Z6887,Z525,Z525⟩,Z1853,Z2822,Z4026⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z7375,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u48 Z2047 48),(R u116 Z3087 116),Z4218⟩,⟨(R u96 Z1232 96),(R u48 Z2249 48),Z3394,Z4450⟩⟩⟩,⟨⟨⟨⟨Z35,Z4534,Z35,Z35⟩,(R Z1382 u25 25),Z2303,Z3500⟩,⟨⟨(R Z347 u67 67),Z4734,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1578 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3830⟩,⟨⟨(R u74 Z593 74),(R (R Z7097 u34 34) u98 98),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1954,(R u113 Z2921 113),Z4090⟩,⟨⟨(R u116 Z1035 116),(R (R Z7594 u34 34) u98 98),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2131,Z3153,Z4282⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4582,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1425 32),(R Z2344 u77 77),Z3614⟩,⟨⟨Z392,Z5223,Z392,Z392⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u116 Z2673 116),Z3873⟩,⟨⟨(R u74 Z716 74),Z7141,(R u74 Z716 74),(R u74 Z716 74)⟩,Z2006,(R Z2993 u114 114),Z4144⟩,⟨⟨Z1148,(R (R Z7698 u25 25) u89 89),Z1148,Z1148⟩,Z2204,(R Z3235 u64 64),Z4348⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4634,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u21 (R u13 Z1480 13) 21),(R u112 Z2377 112),Z3668⟩,⟨⟨(R u74 Z498 74),(R (R Z6768 u25 25) u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R Z1791 u33 33) u51 51),(R u118 (R Z2781 u114 114) 118),Z3978⟩,⟨⟨(R u50 Z896 50),Z7330,(R u50 Z896 50),(R u50 Z896 50)⟩,Z2026,Z3044,Z4182⟩,⟨⟨(R Z1200 u85 85),(R (R Z7747 u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2234,Z3326,Z4398⟩⟩,⟨⟨⟨Z294,Z4686,Z294,Z294⟩,(R u96 Z1546 96),(R u48 Z2410 48),Z3719⟩,⟨⟨Z544,(R (R Z6922 u34 34) u98 98),Z544,Z544⟩,Z1871,(R Z2836 u115 115),Z4038⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z7515 u25 25) u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u112 Z2061 112),(R Z3101 u128 128),Z4230⟩,⟨(R u96 Z1241 96),(R u48 Z2259 48),Z3433,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4480,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1307,(R u112 Z2274 112),Z3446⟩,⟨⟨Z308,Z4696,Z308,Z308⟩,(R u96 Z1557 96),(R u112 Z2431 112),Z3761⟩,⟨⟨Z557,(R (R Z6990 u25 25) u89 89),Z557,Z557⟩,Z1899,(R (R (R Z2862 u52 52) u54 54) u64 64),Z4054⟩,⟨⟨Z992,Z7531,Z992,Z992⟩,(R u112 Z2071 112),(R (R Z3131 u53 53) u57 57),Z4246⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4548,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1407 u89 89),(R u13 Z2313 13),Z3510⟩,⟨⟨Z354,Z4825,Z354,Z354⟩,(R u96 Z1599 96),(R u112 Z2478 112),Z3857⟩,⟨⟨(R Z616 u80 80),(R (R Z7119 u25 25) u89 89),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u118 Z1970 118),(R u113 Z2936 113),Z4110⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7611,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R Z2159 u10 10),(R (R Z3182 u54 54) u64 64),Z4302⟩⟩,⟨⟨⟨Z158,Z4602,Z158,Z158⟩,(R u96 Z1444 96),(R u48 Z2349 48),Z3619⟩,⟨⟨(R Z405 u80 80),Z5733,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1649 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3878⟩,⟨⟨Z768,Z7156,Z768,Z768⟩,Z2014,Z3005,Z4156⟩,⟨⟨Z1167,(R (R Z7710 u25 25) u89 89),Z1167,Z1167⟩,Z2217,Z3251,Z4366⟩⟩,⟨⟨⟨Z247,Z4650,Z247,Z247⟩,(R (R (R Z1518 u77 77) u85 85) u89 89),(R u112 Z2388 112),Z3680⟩,⟨⟨(R u74 Z509 74),Z6778,(R u74 Z509 74),(R u74 Z509 74)⟩,(R (R Z1817 u67 67) u115 115),Z2795,Z3998⟩,⟨⟨Z920,(R (R Z7349 u25 25) u89 89),Z920,Z920⟩,(R u48 Z2032 48),(R Z3051 u115 115),Z4198⟩,⟨⟨(R u32 Z1212 32),Z7773,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2239,Z3337,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4498,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u74 Z1350 74),(R u112 Z2281 112),Z3454⟩,⟨⟨(R Z323 u5 5),Z4710,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1561 96),(R u112 Z2435 112),Z3821⟩,⟨⟨(R Z563 u67 67),(R (R Z7057 u25 25) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1922,(R u118 Z2869 118),Z4066⟩,⟨⟨(R u116 Z1024 116),(R (R (R (R Z7578 u25 25) u34 34) u89 89) u98 98),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2079,Z3137,Z4262⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4562,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1412 u89 89),Z2327,Z3521⟩,⟨⟨(R Z378 u16 16),Z4960,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1603 96),(R u113 Z2517 113),Z3862⟩,⟨⟨(R u13 Z630 13),(R (R Z7127 u25 25) u89 89),(R u13 Z630 13),(R u13 Z630 13)⟩,Z1990,Z2959,Z4124⟩,⟨⟨(R u21 Z1101 21),(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u74 Z2172 74),Z3191,Z4318⟩⟩,⟨⟨⟨Z179,Z4616,Z179,Z179⟩,(R u96 Z1451 96),(R u48 Z2360 48),Z3649⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z5800,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2718 113),Z3882⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z7316,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2019,(R (R Z3020 u51 51) u57 57),Z4164⟩,⟨⟨Z1192,(R (R Z7728 u25 25) u89 89),Z1192,Z1192⟩,Z2224,(R Z3260 u128 128),Z4382⟩⟩,⟨⟨⟨Z267,Z4662,Z267,Z267⟩,(R u32 Z1522 32),Z2401,Z3703⟩,⟨⟨Z519,(R (R Z6835 u25 25) u89 89),Z519,Z519⟩,(R u116 Z1850 116),(R (R Z2810 u51 51) u53 53),Z4014⟩,⟨⟨Z936,(R (R Z7353 u34 34) u98 98),Z936,Z936⟩,(R u48 Z2041 48),(R (R Z3078 u52 52) u64 64),Z4212⟩,⟨⟨(R u32 Z1219 32),Z7801,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2243 48),Z3388,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4514,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1360,Z2295,Z3464⟩,⟨⟨Z335,Z4722,Z335,Z335⟩,(R u32 Z1575 32),(R u48 Z2458 48),Z3826⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z7064,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R Z1948 u54 54),(R u118 (R u116 Z2878 116) 118),Z4078⟩,⟨⟨(R u116 Z1030 116),(R (R Z7585 u25 25) u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z2108 u33 33) u57 57),Z3150,Z4276⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4570,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1419 32),Z2335,Z3566⟩,⟨⟨Z383,Z5158,Z383,Z383⟩,(R u96 Z1607 96),(R u50 (R u49 Z2531 49) 50),Z3870⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z7134 u34 34) u98 98),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z2001,Z2984,Z4136⟩,⟨⟨(R u118 Z1140 118),(R (R (R (R Z7695 u25 25) u34 34) u89 89) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2189,Z3211,Z4334⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4626,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1458 96),(R u48 Z2364 48),Z3660⟩,⟨⟨(R u74 Z488 74),(R (R Z6738 u34 34) u98 98),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1783,(R u118 Z2775 118),Z3886⟩,⟨⟨Z883,Z7324,Z883,Z883⟩,Z2023,Z3032,Z4174⟩,⟨⟨(R Z1196 u85 85),(R (R Z7733 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2230,Z3321,Z4390⟩⟩,⟨⟨⟨Z288,Z4674,Z288,Z288⟩,(R u32 Z1533 32),(R u48 Z2407 48),Z3710⟩,⟨⟨Z528,(R (R Z6890 u25 25) u89 89),Z528,Z528⟩,(R u116 Z1854 116),Z2833,Z4030⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z7490 u25 25) u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u48 Z2048 48),(R u116 Z3092 116),Z4222⟩,⟨(R u96 Z1235 96),(R u48 Z2253 48),Z3395,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4536,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1395,(R u13 Z2304 13),Z3501⟩,⟨⟨(R Z348 u67 67),Z4737,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1579 32),(R u112 Z2472 112),Z3831⟩,⟨⟨(R u74 Z595 74),Z7098,(R u74 Z595 74),(R u74 Z595 74)⟩,(R u118 Z1958 118),(R u113 Z2924 113),Z4094⟩,⟨⟨Z1036,Z7598,Z1036,Z1036⟩,Z2133,Z3156,Z4286⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4584,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1426 32),(R Z2345 u77 77),Z3615⟩,⟨⟨Z398,Z5263,Z398,Z398⟩,(R u96 Z1643 96),(R u116 Z2674 116),Z3874⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z7143,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z2007,(R Z2994 u114 114),Z4146⟩,⟨⟨(R u21 Z1149 21),(R (R Z7701 u25 25) u89 89),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2205,(R Z3236 u64 64),Z4350⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4638,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u21 (R u13 Z1486 13) 21),(R u112 Z2378 112),Z3670⟩,⟨⟨(R u74 Z501 74),(R (R Z6769 u34 34) u98 98),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1796,(R u118 (R Z2782 u114 114) 118),Z3982⟩,⟨⟨(R u50 Z898 50),(R (R (R (R Z7343 u25 25) u34 34) u89 89) u98 98),(R u50 Z898 50),(R u50 Z898 50)⟩,Z2027,(R Z3046 u115 115),Z4184⟩,⟨⟨Z1201,(R (R Z7753 u34 34) u98 98),Z1201,Z1201⟩,Z2235,Z3327,Z4402⟩⟩,⟨⟨⟨Z295,Z4688,Z295,Z295⟩,(R u96 Z1547 96),(R u48 Z2411 48),Z3756⟩,⟨⟨Z545,(R (R Z6960 u25 25) u89 89),Z545,Z545⟩,Z1873,(R Z2838 u115 115),Z4042⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7518 u25 25) u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u112 Z2064 112),Z3105,Z4232⟩,⟨(R u96 Z1242 96),(R u48 Z2260 48),Z3434,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4482,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1330 u10 10) u25 25),(R u112 Z2275 112),Z3447⟩,⟨⟨Z309,Z4698,Z309,Z309⟩,(R u96 Z1558 96),(R u112 Z2432 112),Z3762⟩,⟨⟨(R Z559 u67 67),(R (R Z6991 u25 25) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1918,(R (R Z2865 u52 52) u64 64),Z4058⟩,⟨⟨(R Z1015 u52 52),Z7539,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u112 Z2073 112),Z3132,Z4248⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4550,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1408 u89 89),(R u13 Z2314 13),Z3512⟩,⟨⟨(R Z374 u16 16),Z4923,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1600 96),(R u112 Z2481 112),Z3859⟩,⟨⟨(R u13 Z621 13),(R (R Z7120 u25 25) u89 89),(R u13 Z621 13),(R u13 Z621 13)⟩,(R Z1972 u98 98),Z2946,Z4114⟩,⟨⟨Z1095,Z7616,Z1095,Z1095⟩,(R (R Z2162 u10 10) u34 34),(R (R Z3184 u54 54) u64 64),Z4306⟩⟩,⟨⟨⟨Z159,Z4606,Z159,Z159⟩,(R u96 Z1445 96),(R u48 Z2350 48),Z3620⟩,⟨⟨Z406,Z5744,Z406,Z406⟩,(R u96 Z1652 96),(R u118 (R u113 Z2708 113) 118),Z3879⟩,⟨⟨Z769,Z7168,Z769,Z769⟩,Z2015,Z3006,Z4158⟩,⟨⟨Z1180,(R (R Z7714 u25 25) u89 89),Z1180,Z1180⟩,Z2218,Z3252,Z4370⟩⟩,⟨⟨⟨Z261,Z4652,Z261,Z261⟩,Z1519,(R u112 Z2389 112),Z3684⟩,⟨⟨(R u74 Z510 74),(R (R Z6807 u25 25) u89 89),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1818,Z2796,Z4002⟩,⟨⟨(R Z932 u114 114),(R (R Z7350 u25 25) u89 89),(R Z932 u114 114),(R Z932 u114 114)⟩,(R u48 Z2035 48),Z3052,Z4202⟩,⟨⟨(R u32 Z1215 32),Z7774,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2240,Z3339,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4502,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u74 Z1352 74),(R u112 Z2285 112),Z3456⟩,⟨⟨(R Z326 u5 5),Z4714,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1572,(R u112 Z2436 112),Z3823⟩,⟨⟨(R Z564 u67 67),Z7059,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1923,(R u118 Z2870 118),Z4068⟩,⟨⟨(R u116 Z1025 116),(R (R Z7579 u25 25) u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2083,Z3141,Z4266⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4564,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1413,Z2329,Z3522⟩,⟨⟨(R Z379 u16 16),Z4971,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u96 Z1604 96),(R u113 Z2519 113),Z3863⟩,⟨⟨(R u13 Z634 13),(R (R Z7128 u34 34) u98 98),(R u13 Z634 13),(R u13 Z634 13)⟩,Z1993,Z2962,Z4126⟩,⟨⟨(R u118 Z1134 118),(R (R (R (R Z7690 u25 25) u34 34) u89 89) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u74 Z2178 74),(R u118 Z3193 118),Z4322⟩⟩,⟨⟨⟨Z184,Z4618,Z184,Z184⟩,(R u96 Z1452 96),(R u48 Z2361 48),Z3651⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6732,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2719 113),Z3883⟩,⟨⟨(R Z775 u80 80),(R (R Z7321 u25 25) u89 89),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2020,(R (R Z3025 u51 51) u57 57),Z4166⟩,⟨⟨Z1193,(R (R Z7730 u25 25) u89 89),Z1193,Z1193⟩,Z2225,(R Z3261 u128 128),Z4384⟩⟩,⟨⟨⟨Z276,Z4666,Z276,Z276⟩,(R u32 Z1523 32),(R u48 Z2402 48),Z3704⟩,⟨⟨Z522,(R (R Z6837 u25 25) u89 89),Z522,Z522⟩,Z1851,(R (R Z2813 u51 51) u53 53),Z4018⟩,⟨⟨Z941,(R (R Z7360 u34 34) u98 98),Z941,Z941⟩,(R u48 Z2044 48),(R u116 Z3080 116),Z4214⟩,⟨(R u32 Z1221 32),(R u48 Z2247 48),Z3392,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4522,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1369,Z2300,Z3465⟩,⟨⟨Z336,Z4726,Z336,Z336⟩,(R u32 Z1576 32),(R u48 Z2461 48),Z3828⟩,⟨⟨(R Z590 u16 16),(R (R Z7084 u25 25) u89 89),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1950 u34 34) u54 54),(R u118 (R u116 Z2879 116) 118),Z4080⟩,⟨⟨(R u116 Z1031 116),(R (R Z7586 u25 25) u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2109 u33 33) u57 57),Z3151,Z4278⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4574,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1420 32),Z2338,Z3579⟩,⟨⟨Z386,Z5163,Z386,Z386⟩,(R u96 Z1608 96),(R u116 Z2671 116),Z3871⟩,⟨⟨(R u74 Z714 74),(R (R Z7135 u34 34) u98 98),(R u74 Z714 74),(R u74 Z714 74)⟩,Z2002,Z2985,Z4138⟩,⟨⟨(R u118 Z1141 118),(R (R (R (R Z7696 u25 25) u34 34) u89 89) u98 98),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2198,Z3222,Z4340⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4628,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1463,(R u112 Z2375 112),Z3663⟩,⟨⟨(R u74 Z491 74),Z6739,(R u74 Z491 74),(R u74 Z491 74)⟩,(R (R Z1788 u33 33) u51 51),(R u118 Z2776 118),Z3974⟩,⟨⟨Z894,Z7325,Z894,Z894⟩,Z2024,Z3035,Z4176⟩,⟨⟨(R Z1197 u85 85),(R (R Z7734 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2231,Z3323,Z4392⟩⟩,⟨⟨⟨Z289,Z4678,Z289,Z289⟩,(R u32 Z1534 32),(R u48 Z2408 48),Z3716⟩,⟨⟨Z530,Z6892,Z530,Z530⟩,(R u116 Z1863 116),(R Z2834 u115 115),Z4032⟩,⟨⟨Z967,Z7493,Z967,Z967⟩,(R u48 Z2050 48),(R u116 Z3093 116),Z4226⟩,⟨(R u96 Z1236 96),(R u48 Z2254 48),Z3397,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4538,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1404,Z2306,Z3503⟩,⟨⟨(R Z349 u67 67),Z4743,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1580 32),(R u112 Z2473 112),Z3832⟩,⟨⟨Z600,Z7099,Z600,Z600⟩,Z1959,(R u113 Z2927 113),Z4098⟩,⟨⟨(R u21 Z1044 21),Z7603,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2134,Z3157,Z4290⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4586,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1430 32),(R Z2346 u77 77),Z3616⟩,⟨⟨(R Z401 u80 80),Z5521,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1644 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3875⟩,⟨⟨Z724,Z7145,Z724,Z724⟩,Z2009,(R Z2996 u114 114),Z4150⟩,⟨⟨(R u21 Z1160 21),(R (R Z7702 u25 25) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2209,Z3248,Z4354⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4642,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1513 u77 77) u85 85) u89 89),(R u112 Z2385 112),Z3672⟩,⟨⟨(R u74 Z504 74),Z6770,(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z1812 u115 115),(R u118 (R Z2783 u114 114) 118),Z3986⟩,⟨⟨(R u50 Z899 50),(R (R Z7344 u25 25) u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,Z2028,(R Z3047 u115 115),Z4186⟩,⟨⟨(R u32 Z1206 32),(R (R Z7763 u34 34) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2236,Z3328,Z4406⟩⟩,⟨⟨⟨Z296,Z4690,Z296,Z296⟩,(R u96 Z1548 96),(R u112 Z2428 112),Z3758⟩,⟨⟨Z548,(R (R (R (R Z6982 u25 25) u34 34) u89 89) u98 98),Z548,Z548⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z2839 u115 115),Z4044⟩,⟨⟨Z989,(R (R Z7520 u25 25) u89 89),Z989,Z989⟩,(R u112 Z2065 112),Z3108,Z4234⟩,⟨(R u96 Z1244 96),(R u48 Z2261 48),Z3436,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4490,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1333 u10 10),(R u112 Z2279 112),Z3449⟩,⟨⟨Z310,Z4702,Z310,Z310⟩,(R u96 Z1559 96),(R u112 Z2433 112),Z3763⟩,⟨⟨(R Z560 u67 67),(R (R Z6998 u34 34) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1919,(R (R (R Z2866 u52 52) u54 54) u64 64),Z4062⟩,⟨⟨(R u116 Z1019 116),Z7545,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u112 Z2074 112),Z3134,Z4250⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4554,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1409 u89 89),(R u13 Z2315 13),Z3515⟩,⟨⟨(R Z375 u16 16),Z4929,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1601 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3860⟩,⟨⟨(R u13 Z622 13),(R (R Z7124 u25 25) u89 89),(R u13 Z622 13),(R u13 Z622 13)⟩,Z1977,(R u50 Z2957 50),Z4118⟩,⟨⟨(R u21 Z1096 21),Z7617,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u74 Z2166 74),(R u118 Z3189 118),Z4310⟩⟩,⟨⟨⟨Z160,Z4610,Z160,Z160⟩,(R u96 Z1446 96),(R u48 Z2351 48),Z3644⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z5745,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u118 (R u113 Z2712 113) 118),Z3880⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7172,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2016,Z3009,Z4160⟩,⟨⟨Z1184,(R (R Z7715 u25 25) u89 89),Z1184,Z1184⟩,Z2219,Z3253,Z4374⟩⟩,⟨⟨⟨Z262,Z4654,Z262,Z262⟩,(R u32 Z1520 32),(R u112 Z2390 112),Z3699⟩,⟨⟨Z512,(R (R (R (R Z6829 u25 25) u34 34) u89 89) u98 98),Z512,Z512⟩,(R Z1840 u34 34),Z2797,Z4006⟩,⟨⟨(R Z933 u114 114),(R (R Z7351 u25 25) u89 89),(R Z933 u114 114),(R Z933 u114 114)⟩,(R u48 Z2038 48),(R Z3075 u64 64),Z4206⟩,⟨⟨(R u32 Z1216 32),Z7775,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2241,Z3384,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u74 Z1353 74),(R u112 Z2286 112),Z3460⟩,⟨⟨Z330,Z4716,Z330,Z330⟩,(R u32 Z1573 32),(R u112 Z2437 112),Z3824⟩,⟨⟨Z565,Z7060,Z565,Z565⟩,Z1924,(R u116 Z2872 116),Z4070⟩,⟨⟨(R u116 Z1028 116),(R (R Z7581 u25 25) u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2084,Z3143,Z4270⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4566,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1414 32),Z2332,Z3524⟩,⟨⟨Z380,Z5030,Z380,Z380⟩,(R u96 Z1605 96),(R u113 Z2520 113),Z3868⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R Z7129 u34 34) u98 98),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,Z1996,(R u50 Z2963 50),Z4130⟩,⟨⟨(R u118 Z1137 118),(R (R (R (R Z7693 u25 25) u34 34) u89 89) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u74 Z2181 74),(R u118 Z3201 118),Z4326⟩⟩,⟨⟨⟨Z185,Z4622,Z185,Z185⟩,(R u96 Z1456 96),(R u48 Z2362 48),Z3654⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6735,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1765,(R u113 Z2724 113),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7322 u34 34) u98 98),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2021,Z3026,Z4168⟩,⟨⟨Z1194,(R (R Z7731 u25 25) u89 89),Z1194,Z1194⟩,Z2226,(R Z3262 u128 128),Z4386⟩⟩,⟨⟨⟨Z286,Z4668,Z286,Z286⟩,(R u32 Z1531 32),(R u48 Z2403 48),Z3706⟩,⟨⟨Z524,(R (R Z6845 u34 34) u98 98),Z524,Z524⟩,(R u116 Z1852 116),Z2821,Z4022⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7363,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u48 Z2045 48),(R u116 Z3086 116),Z4216⟩,⟨(R u96 Z1229 96),(R u48 Z2248 48),Z3393,Z4446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4530,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1380,(R u13 Z2302 13),Z3467⟩,⟨⟨Z346,Z4730,Z346,Z346⟩,(R u32 Z1577 32),(R u48 Z2465 48),Z3829⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z7096 u25 25) u89 89),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u118 Z1953 118),(R u118 Z2882 118),Z4082⟩,⟨⟨(R u116 Z1034 116),(R (R Z7587 u25 25) u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2110,Z3152,Z4280⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4578,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1424 32),(R Z2343 u77 77),Z3613⟩,⟨⟨Z389,Z5176,Z389,Z389⟩,Z1624,(R u116 Z2672 116),Z3872⟩,⟨⟨(R u74 Z715 74),Z7138,(R u74 Z715 74),(R u74 Z715 74)⟩,Z2004,Z2988,Z4142⟩,⟨⟨(R Z1142 u85 85),(R (R Z7697 u25 25) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2203,(R Z3234 u64 64),Z4346⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4630,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1466,(R u112 Z2376 112),Z3665⟩,⟨⟨(R u74 Z497 74),Z6766,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z1789 u33 33) u51 51),(R u118 Z2780 118),Z3976⟩,⟨⟨Z895,Z7328,Z895,Z895⟩,Z2025,Z3037,Z4178⟩,⟨⟨(R Z1198 u85 85),(R (R Z7741 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2233,Z3325,Z4394⟩⟩,⟨⟨⟨Z293,Z4682,Z293,Z293⟩,(R u32 Z1535 32),(R u48 Z2409 48),Z3718⟩,⟨⟨Z531,Z6898,Z531,Z531⟩,(R Z1866 u98 98),(R Z2835 u115 115),Z4034⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R (R (R Z7512 u25 25) u34 34) u89 89) u98 98),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u112 Z2058 112),(R u116 Z3098 116),Z4228⟩,⟨(R u96 Z1238 96),(R u48 Z2255 48),Z3432,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4542,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1405,(R u13 Z2310 13),Z3505⟩,⟨⟨(R Z352 u67 67),Z4745,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u32 Z1581 32),(R u112 Z2474 112),Z3854⟩,⟨⟨Z601,Z7103,Z601,Z601⟩,(R u118 Z1960 118),(R u113 Z2930 113),Z4102⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7605,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2135,(R (R Z3179 u54 54) u64 64),Z4294⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4588,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1432 32),(R Z2347 u77 77),Z3617⟩,⟨⟨(R Z403 u80 80),Z5536,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1645 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3876⟩,⟨⟨(R u13 Z735 13),Z7148,(R u13 Z735 13),(R u13 Z735 13)⟩,Z2010,(R Z2997 u114 114),Z4152⟩,⟨⟨(R u21 Z1161 21),(R (R Z7703 u25 25) u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2212,Z3249,Z4358⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4644,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1514 u85 85) u89 89),(R u112 Z2386 112),Z3674⟩,⟨⟨(R u74 Z506 74),Z6771,(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R Z1814 u67 67) u115 115),(R u118 (R Z2785 u114 114) 118),Z3990⟩,⟨⟨Z900,(R (R Z7345 u25 25) u89 89),Z900,Z900⟩,Z2029,(R Z3049 u115 115),Z4190⟩,⟨⟨(R u32 Z1209 32),(R (R Z7764 u34 34) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2237,Z3333,Z4410⟩⟩,⟨⟨⟨Z298,Z4692,Z298,Z298⟩,(R u96 Z1549 96),(R u112 Z2429 112),Z3759⟩,⟨⟨Z550,(R (R Z6984 u25 25) u89 89),Z550,Z550⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2840,Z4046⟩,⟨⟨Z990,(R (R Z7521 u25 25) u89 89),Z990,Z990⟩,(R u112 Z2067 112),Z3109,Z4238⟩,⟨(R u96 Z1245 96),(R u112 Z2269 112),Z3437,Z4476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21299 ok21299)
