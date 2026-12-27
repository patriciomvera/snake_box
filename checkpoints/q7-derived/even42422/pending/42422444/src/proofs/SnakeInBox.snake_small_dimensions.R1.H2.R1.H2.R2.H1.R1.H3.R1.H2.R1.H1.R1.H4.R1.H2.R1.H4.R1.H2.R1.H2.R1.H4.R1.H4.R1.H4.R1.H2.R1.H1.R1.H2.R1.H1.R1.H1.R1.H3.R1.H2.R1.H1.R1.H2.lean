import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s14062 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 129749620686886) (lf 17314136068) (lf 17314136068)) (lf 57729259987013) (lf 9445854497302812229816) (lf 7527109338470707314718)) (node (lf 47832447049751) (lf 119861130461395) (lf 3490065) (lf 1098966829160628236)) (node (lf 101166882300040) (lf 1126021967331868874) (lf 3490145) (lf 111061479784522)) (node (lf 8254873651) (lf 66528037642313) (lf 8043618169236979400728) (lf 1125977980356329486))) (node (node (node (lf 13745036271623) (lf 134148204068914) (lf 13745036271623) (lf 13745036271623)) (lf 120410416455883) (lf 2072701) (lf 8855419026968287068190)) (node (lf 50031738740763) (lf 16443416787) (lf 3178789) (lf 1107967980363235350)) (node (lf 1433647) (lf 6376087639) (lf 3244411) (lf 74774172876808)) (node (lf 4094009373) (lf 139104127590573) (lf 9371657643955939688476) (lf 9076689879462610255894))) (node (node (node (lf 42334217707533) (lf 108859033976902) (lf 42334217707533) (lf 42334217707533)) (lf 130305886822541) (lf 115457138711701987074490430) (lf 9371909859828724056118)) (node (lf 52231030431771) (lf 135804116164807) (lf 3391803) (lf 115459526115364)) (node (lf 1482805) (lf 1056857) (lf 6715317483540607893520) (lf 891789696731136012)) (node (lf 516153) (lf 1153054011597390000) (lf 9150422815860589019164) (lf 7382286372))) (node (node (lf 9346855575561) (lf 999913480378728646) (lf 3260675) (lf 88519813152776)) (node (lf 30239724216359) (lf 14564270233) (lf 3342667) (lf 107762944606258)) (node (lf 3825655833) (lf 1990891) (lf 6420178589958019465240) (lf 882783596853903374)) (node (lf 1459208065542299652) (lf 9298262528114529304756) (lf 6862963501421172195358) (lf 135247849472038)))) (node (node (node (node (lf 2483134469) (lf 137447141605414) (lf 2483134469) (lf 2483134469)) (lf 119310502125765) (lf 69827377979483) (lf 8043618172535514284062)) (node (lf 117658348617879) (lf 1744981) (lf 3424537) (lf 88520215805966)) (node (lf 19998916654) (lf 6241869853) (lf 3457393) (lf 1108000967859552338)) (node (lf 12752224443) (lf 16846250187) (lf 6420178592157042720796) (lf 945838390623109142))) (node (node (node (lf 110511187435657) (lf 9224281871739832057924) (lf 110511187435657) (lf 110511187435657)) (lf 59928551710789) (lf 114852675792889672658419804) (lf 7896026211044618059816)) (node (lf 33537051025421) (lf 9003002018649834406084) (lf 3162411) (lf 108862456250394)) (node (lf 91277957943850287122137102) (lf 8523604055) (lf 3375485) (lf 74773770321928)) (node (lf 12685058205) (lf 9298226494919463764140) (lf 8043555121041219354652) (lf 111055640772634))) (node (node (node (lf 13758603405) (lf 1062960569982451786) (lf 13758603405) (lf 13758603405)) (lf 1695823) (lf 1056895) (lf 8043735281518988918842)) (node (lf 1318945) (lf 135804116066455) (lf 3440961) (lf 10804936742)) (node (lf 1499191) (lf 1827037) (lf 6420178585559972954128) (lf 891789696731332620)) (node (lf 1056825) (lf 16846348531) (lf 8043699236229295472668) (lf 115456103563300))) (node (node (lf 12080873624) (lf 5436448785) (lf 3350935) (lf 725157614727577612)) (node (lf 3691372583) (lf 52232909840411) (lf 3227987) (lf 135250735710258)) (node (lf 8120639513) (lf 16443547845) (lf 6715371531134182948888) (lf 78072707858446)) (node (lf 1026937276964864197) (lf 7986667575) (lf 6862972508620426952734) (lf 1107993268392067110)))) (node (node (node (node (lf 1543577607) (lf 137447141654566) (lf 1543577607) (lf 1543577607)) (lf 972891882211819716) (lf 1702428837122097210) (lf 9371783745845017919518)) (node (lf 10330573028833030774806) (lf 12544308438262711230546) (lf 3277083) (lf 88520216346638)) (node (lf 3020201997) (lf 6241755165) (lf 3252619) (lf 137449758998632)) (node (lf 16778756283) (lf 132507057873101) (lf 7526983236581629083676) (lf 945838390623125526))) (node (node (node (lf 1171597) (lf 107759522349124) (lf 1171597) (lf 1171597)) (lf 114912724082885) (lf 114852675792886373586534460) (lf 9298140892434703007788)) (node (lf 14832345229) (lf 103367511432038939215052822) (lf 3326251) (lf 10805379098)) (node (lf 7583703057) (lf 14967038159) (lf 3539325) (lf 909801898499457032)) (node (lf 4228341791) (lf 8523735087) (lf 8043591149838238384156) (lf 137447141064730))) (node (node (node (lf 43432789811215) (lf 1108000964973756498) (lf 43432789811215) (lf 43432789811215)) (lf 61028197523471) (lf 2105599) (lf 9298140900131284402234)) (node (lf 270353) (lf 5973401625) (lf 3547567) (lf 115459526115366)) (node (lf 65424633258007) (lf 1810649) (lf 6862963493724590800912) (lf 9002902897670079692812)) (node (lf 1564833) (lf 68727597867061) (lf 8855419025868775440412) (lf 7382827044))) (node (node (lf 116560313417880) (lf 14027448521) (lf 3547567) (lf 141296639705100)) (node (lf 1384489) (lf 67626072629275) (lf 3391829) (lf 107762944950340)) (node (lf 12416622745) (lf 860199) (lf 7895990173451506008088) (lf 891790798524825614)) (node (lf 125358554316997) (lf 140204444672183) (lf 8043591150937750011934) (lf 945866977925742630)))) (node (node (node (node (lf 2617434119) (lf 108858631045170) (lf 2617434119) (lf 2617434119)) (lf 1663051) (lf 9372081034555501002938) (lf 8043735266125826129950)) (node (lf 7969822190145161576584) (lf 121510330785989) (lf 3440925) (lf 88520753217558)) (node (lf 129754989985965) (lf 14832853149) (lf 3506553) (lf 137449758998638)) (node (lf 4094124061) (lf 139104396091597) (lf 8043492070646436053020) (lf 7748515298953851863062))) (node (node (node (lf 1155085) (lf 1126007667170328644) (lf 1155085) (lf 1155085)) (lf 130306155323589) (lf 9445872510601273245884) (lf 8043618184630142189620)) (node (lf 34636696870935) (lf 135804250415303) (lf 3309875) (lf 10804838436)) (node (lf 32439284441139) (lf 778329) (lf 3506559) (lf 1125974681821495304)) (node (lf 4228243487) (lf 111225898279995991730552880) (lf 7527109337371195686940) (lf 7382827034))) (node (node (node (lf 9961593105864873598982) (lf 134148204118120) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 114912858267791) (lf 3162371) (lf 725156514947497992)) (node (lf 1319057) (lf 14564384981) (lf 3162443) (lf 17247879206)) (node (lf 1107989974287310998) (lf 1777825) (lf 6862891440528599253016) (lf 1125976880844750860)) (node (lf 1515681) (lf 136905641074869) (lf 6862945487022662680606) (lf 107756703334438))) (node (node (lf 47830836387863) (lf 185823237144659) (lf 3375377) (lf 891801246301208588)) (node (lf 57727112224777) (lf 999920078253867210) (lf 3375457) (lf 108862456528966)) (node (lf 4094124059) (lf 974919) (lf 9371765728147973521432) (lf 1062927584633618446)) (node (lf 13826064583) (lf 1144050111280234678) (lf 8855256897381701435422) (lf 115455700910118))))) (node (node (node (node (node (lf 872488965) (lf 7382827046) (lf 872488965) (lf 872488965)) (lf 40136939708425) (lf 1153058410315055288) (lf 7600896314765679738910)) (node (lf 47832446984199) (lf 133055269994707) (lf 3227927) (lf 1125988426924900364)) (node (lf 163831125229612) (lf 6241869909) (lf 3514795) (lf 1062960573539254346)) (node (lf 67623924949019) (lf 66528037642281) (lf 8855401009271242670104) (lf 1107963581578461198))) (node (node (node (lf 13745036271621) (lf 891820485338775620) (lf 13745036271621) (lf 13745036271621)) (lf 13893214411) (lf 68727732084845) (lf 9150566932148176764958)) (node (lf 1270064574955225115) (lf 14564368581) (lf 3227941) (lf 10804838426)) (node (lf 3154436111) (lf 6376087631) (lf 3277179) (lf 74773770305544)) (node (lf 8389107757) (lf 139104127393965) (lf 8043537106642709839900) (lf 945838392099880982))) (node (node (node (lf 24740957888517) (lf 1098987168515031110) (lf 24740957888517) (lf 24740957888517)) (lf 8117504253868195217548) (lf 9445881521099733975230) (lf 8043681238323460374586)) (node (lf 86441664369572614550765582) (lf 118211661586583) (lf 3350935) (lf 10805379108)) (node (lf 64324987412517) (lf 729121) (lf 6862891436130552741904) (lf 891789696731217932)) (node (lf 499769) (lf 16577896691) (lf 9297996768450533867548) (lf 1062958370958917668))) (node (node (lf 82209907429036952849072140) (lf 8191291231262545068174) (lf 3293443) (lf 882794046778015752)) (node (lf 3154452519) (lf 1794139) (lf 3457357) (lf 108862456250418)) (node (lf 3825639449) (lf 16242262244) (lf 6862900447727854010392) (lf 891790796242862094)) (node (lf 1459212463588810756) (lf 2023543) (lf 7527046288075924013086) (lf 945863679390810150)))) (node (node (node (node (lf 4630618117) (lf 129749754937382) (lf 4630618117) (lf 4630618117)) (lf 110514274869385) (lf 69827377979451) (lf 8855274911780210950174)) (node (lf 117659959230615) (lf 48933972369477) (lf 3490073) (lf 88520215904270)) (node (lf 1417261) (lf 8389369941) (lf 3482023) (lf 10805428328)) (node (lf 137451705696443) (lf 137454793089226) (lf 6641539521041959993372) (lf 82470351699990))) (node (node (node (lf 92369178460297) (lf 9076743947946906239044) (lf 92369178460297) (lf 92369178460297)) (lf 42336231399437) (lf 114852675792889672658419772) (lf 8043618178033072422952)) (node (lf 51129237069837) (lf 1761367) (lf 3244331) (lf 111061479538714)) (node (lf 12752126127) (lf 8523603999) (lf 3391869) (lf 74774172975112)) (node (lf 16980091053) (lf 8523751535) (lf 9297933718055750565916) (lf 115454224154650))) (node (node (node (lf 918828892453732493) (lf 111058057232458) (lf 918828892453732493) (lf 918828892453732493)) (lf 61028197556295) (lf 1056893) (lf 8043744288718243676218)) (node (lf 270367) (lf 9076798002144061571222) (lf 3473729) (lf 107762944606246)) (node (lf 31339772796951) (lf 1827033) (lf 6862900443329807499280) (lf 882782499758440460)) (node (lf 96718788214909369626001440) (lf 16577880275) (lf 8043708243428550230044) (lf 1108000964973576228))) (node (node (lf 14228357272) (lf 5436416017) (lf 3449251) (lf 725162012774154252)) (node (lf 3154436103) (lf 67626072694859) (lf 3277139) (lf 137449758998578)) (node (lf 12416639145) (lf 909417) (lf 7895963151853741735960) (lf 7748515294555805351950)) (node (lf 116561924391109) (lf 140204444672243) (lf 7895990176750040891422) (lf 1126007667169984550)))) (node (node (node (node (lf 2617319431) (lf 1126035154961088550) (lf 2617319431) (lf 2617319431)) (lf 7969930299079227113608) (lf 1702429936633724986) (lf 8043681222930297585694)) (node (lf 84628054252200188107210760) (lf 12544308438262711230532) (lf 3293467) (lf 1062938032275816462)) (node (lf 7315234853) (lf 8389369885) (lf 3408249) (lf 1126029660020228204)) (node (lf 16778772667) (lf 132507057873069) (lf 7600770212876601507868) (lf 82470351716374))) (node (node (node (lf 1663117) (lf 1098986069003403332) (lf 1663117) (lf 1663117)) (lf 121509793849541) (lf 139105067245805) (lf 7600878309163263246382)) (node (lf 990895282853224588) (lf 119311441748167) (lf 3457327) (lf 10805428250)) (node (lf 11879702697) (lf 14967038111) (lf 3359103) (lf 1062924286098735112)) (node (lf 8523341883) (lf 69826438094895) (lf 6863008536317934354460) (lf 108856349179930))) (node (node (node (lf 43432789794823) (lf 1108000964973805650) (lf 43432789794823) (lf 43432789794823)) (lf 61029271330831) (lf 2105597) (lf 9371927876426256826426)) (node (lf 1319071) (lf 5973385241) (lf 3178821) (lf 10805379110)) (node (lf 93696104730989123407855638) (lf 1810641) (lf 6715398548333900709904) (lf 1062926485121990668)) (node (lf 1548465) (lf 139104664576213) (lf 9150566931048665137180) (lf 134148204068900))) (node (node (lf 1237015) (lf 14027432137) (lf 3211535) (lf 88520081588236)) (node (lf 22542605918217) (lf 138003542139091) (lf 3539285) (lf 1098986072023400516)) (node (lf 16711622837) (lf 974959) (lf 7896026202248525037592) (lf 891790798927478798)) (node (lf 1630279) (lf 136905775308983) (lf 6863008537417445982238) (lf 111057654333478)))) (node (node (node (node (lf 4764917767) (lf 1126008766681628722) (lf 4764917767) (lf 4764917767)) (lf 181424653697099) (lf 9372081034554964132026) (lf 8043744273325080887326)) (node (lf 32437673631771) (lf 14832804051) (lf 3473693) (lf 141297311350806)) (node (lf 129754184654988) (lf 14832804045) (lf 3539321) (lf 137447611514990)) (node (lf 8389107771) (lf 139104396091565) (lf 8855148809891132719132) (lf 882787997719232534))) (node (node (node (lf 42332338626565) (lf 9224480030123436720196) (lf 42332338626565) (lf 42332338626565)) (lf 114912724033677) (lf 115457138711704186634747966) (lf 8043618185729653817398)) (node (lf 52228882915351) (lf 122609976631495) (lf 3326259) (lf 107762944606244)) (node (lf 168228903354419) (lf 778321) (lf 3539327) (lf 639588115316588556)) (node (lf 8523341871) (lf 111225898279994892218925104) (lf 7822257242551085383708) (lf 134148204068890))) (node (node (node (lf 10671497359) (lf 135247849963624) (lf 10671497359) (lf 10671497359)) (lf 122609439695047) (lf 3195139) (lf 725157614459142152)) (node (lf 1315075283132653572) (lf 14564384969) (lf 3244363) (lf 134151224066086)) (node (lf 135252279746710) (lf 1712289) (lf 7526974227183351070744) (lf 7748308128972945932302)) (node (lf 1450145) (lf 139104664461525) (lf 7895963155152276619294) (lf 115454224252966))) (node (node (lf 47832447000599) (lf 185823505580115) (lf 3408145) (lf 909815644810723340)) (node (lf 101166882300040) (lf 1126021967399051474) (lf 3408225) (lf 108862456578118)) (node (lf 67624059232283) (lf 974887) (lf 7527109335172172431384) (lf 78072708399118)) (node (lf 14362935495) (lf 113643749955258445950812216) (lf 9150404802561591132190) (lf 1062964968028782630))))) (node (node (node (node (node (lf 2483101701) (lf 134148204068902) (lf 2483101701) (lf 2483101701)) (lf 57729259970569) (lf 1153058410180837560) (lf 7822257243650597011486)) (node (lf 10256777044239291965446) (lf 133055538430163) (lf 3277079) (lf 88520215707662)) (node (lf 19998818348) (lf 6241869901) (lf 3539297) (lf 1098989370558283850)) (node (lf 8254873627) (lf 16846266603) (lf 9371909843336049639448) (lf 1125977980356378638))) (node (node (node (lf 22541666230281) (lf 9076689904751377694788) (lf 22541666230281) (lf 22541666230281)) (lf 1679437) (lf 68727732084797) (lf 9298140884738121613342)) (node (lf 1270064576834273307) (lf 14832804037) (lf 3309861) (lf 10804936730)) (node (lf 7449468967) (lf 8523604059) (lf 3309947) (lf 74774172958728)) (node (lf 8389107741) (lf 9298240007368016167116) (lf 6862963500321660567580) (lf 945838392502534166))) (node (node (node (lf 42333143932933) (lf 1107994367904038982) (lf 42333143932933) (lf 42333143932933)) (lf 8707854109071898132620) (lf 1153061709118423230) (lf 8043699252721969889338)) (node (lf 999887088878010510) (lf 135804116164759) (lf 3375425) (lf 135250735710244)) (node (lf 11363716799950966136882) (lf 1056849) (lf 8043483056850111528976) (lf 76972793577484)) (node (lf 499761) (lf 16846332147) (lf 9371783744745506291740) (lf 111058056986660))) (node (node (lf 82209907429036952849072136) (lf 999913480378728590) (lf 3318163) (lf 891801246032773128)) (node (lf 3691323431) (lf 51133398212635) (lf 3539277) (lf 111061479538738)) (node (lf 8120639541) (lf 16443613413) (lf 8043492068447412797464) (lf 945833992576614414)) (node (lf 1459212463857246212) (lf 8523817079) (lf 8043555122140730982430) (lf 107759119400998)))) (node (node (node (node (lf 4630814725) (lf 134148204118054) (lf 4630814725) (lf 4630814725)) (lf 114912455598217) (lf 68727731871803) (lf 9150422816960100646942)) (node (lf 963870386419859607) (lf 51132995625029) (lf 3522841) (lf 882794047180668942)) (node (lf 3288703013) (lf 6241820701) (lf 3506545) (lf 17247879272)) (node (lf 137451705696443) (lf 1941613) (lf 6862900449926877265948) (lf 1125982378402283542))) (node (node (node (lf 109961364504713) (lf 9224317900536851087428) (lf 109961364504713) (lf 109961364504713)) (lf 59928551661581) (lf 114852675792889672658288700) (lf 7527109346167288709164)) (node (lf 85837127663781805736280076) (lf 47834326425623) (lf 3260715) (lf 115459526115354)) (node (lf 104465417232526) (lf 14967070935) (lf 3416479) (lf 882780300735184904)) (node (lf 4228341815) (lf 69826572574799) (lf 6862972507520915324956) (lf 6979633178))) (node (node (node (lf 1171471) (lf 1098989367538286666) (lf 1171471) (lf 1171471)) (lf 43435743043599) (lf 1056889) (lf 8855419042361449857082)) (node (lf 270365) (lf 9076798002144061472918) (lf 3506497) (lf 108862456250406)) (node (lf 30239992635415) (lf 1827025) (lf 7526983229984559317008) (lf 891789699013197836)) (node (lf 1564861) (lf 16846315731) (lf 8043735265026314502172) (lf 1126015363751493668))) (node (node (lf 14228553880) (lf 7583965201) (lf 3482023) (lf 88520081489932)) (node (lf 3691307015) (lf 50033349713947) (lf 3293523) (lf 107762944901188)) (node (lf 16711622839) (lf 974953) (lf 6862963498122637312024) (lf 882783599270068238)) (node (lf 125358017413317) (lf 136905775538359) (lf 8043564129339985739806) (lf 108858631045158)))) (node (node (node (node (lf 1543626759) (lf 945863679390810162) (lf 1543626759) (lf 1543626759)) (lf 972891882211819656) (lf 140204713140467) (lf 8043699237328807100446)) (node (lf 10330573028833030774792) (lf 119311307530437) (lf 3326235) (lf 88520216395790)) (node (lf 7315234829) (lf 14832853205) (lf 3424633) (lf 135250735710318)) (node (lf 4094124085) (lf 139104127639725) (lf 7822131141761518780444) (lf 82470754369558))) (node (node (node (lf 1663119) (lf 1126007667170279492) (lf 1663119) (lf 1663119)) (lf 130305886871749) (lf 9445872513900345000124) (lf 7896026214343152943150)) (node (lf 1302559) (lf 135804250415315) (lf 3227955) (lf 134151224066074)) (node (lf 16174686381) (lf 14966972575) (lf 3383707) (lf 74774173515784)) (node (lf 4228309023) (lf 62129856946281) (lf 8043600157037493141532) (lf 1126008766681628698))) (node (node (node (lf 9961593097067841052678) (lf 1099008059235991656) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 100948774286038799349235726) (lf 2105593) (lf 88520082333708)) (node (lf 1319069) (lf 5973286937) (lf 3293509) (lf 17247830054)) (node (lf 104465954168982) (lf 1810593) (lf 8043618164838932889616) (lf 76973196771340)) (node (lf 1548449) (lf 139104933028053) (lf 9298140883638609985564) (lf 135247849914404))) (node (node (lf 17044108140551) (lf 16174948553) (lf 3244303) (lf 88520081686540)) (node (lf 57727112241189) (lf 138003676356819) (lf 3359063) (lf 1126007669787672644)) (node (lf 16711622825) (lf 909383) (lf 8855256894083166552088) (lf 909805197034340366)) (node (lf 118211393167559) (lf 140204310421719) (lf 7527091324072197799966) (lf 111058056986662)))) (node (node (node (node (lf 4765048839) (lf 129749620686898) (lf 4765048839) (lf 4765048839)) (lf 181425459003467) (lf 9298289549712696230074) (lf 8855401012569777553438)) (node (lf 50029859676187) (lf 134704470319301) (lf 3490077) (lf 1062938032812687382)) (node (lf 1062952877965025420) (lf 16980353237) (lf 3187075) (lf 630578721601978376)) (node (lf 4094074909) (lf 132507057627309) (lf 9150296715071022415900) (lf 9076680872263355498518))) (node (node (node (lf 24740957921293) (lf 909835983359918150) (lf 24740957921293) (lf 24740957921293)) (lf 130306960629957) (lf 115457138711704186634616894) (lf 8855401025763917086774)) (node (lf 34636696870927) (lf 135804653068499) (lf 3391797) (lf 108862456250404)) (node (lf 168229171789875) (lf 761945) (lf 7526956208386795044880) (lf 8707502790911056789516)) (node (lf 8523341855) (lf 140753663525040) (lf 8043618171436002656284) (lf 115454224154660))) (node (node (node (lf 13892837519) (lf 137447141654632) (lf 13892837519) (lf 13892837519)) (lf 113813078204559) (lf 3227907) (lf 88519813054472)) (node (lf 1315079681179164676) (lf 14564384921) (lf 3260747) (lf 135250735710246)) (node (lf 135252682399894) (lf 9445732885817342951584) (lf 8043483061248158040088) (lf 945833992576598030)) (node (lf 9445588753034933305504) (lf 139104664461493) (lf 8043537107742221467678) (lf 6979731494))) (node (node (lf 30238650327047) (lf 185823505596499) (lf 3440913) (lf 88520082128908)) (node (lf 12349472937) (lf 1126021967399051466) (lf 3440993) (lf 1107994370789785670)) (node (lf 4228341787) (lf 581671) (lf 7822257240352062128152) (lf 1098956382189453326)) (node (lf 14362984647) (lf 113643749955258445145505848) (lf 9371765731446508404766) (lf 115456103563302))))) (node (node (node (node (node (lf 4630585349) (lf 135247849914406) (lf 4630585349) (lf 4630585349)) (lf 114912455614661) (lf 2056315) (lf 7896044219945569435678)) (node (lf 100066162573463) (lf 133055538446547) (lf 3408153) (lf 88520215789582)) (node (lf 19998916652) (lf 8389369947) (lf 3285391) (lf 115459526295634)) (node (lf 94905178124558541550665754) (lf 15906726091) (lf 6346391615862070296604) (lf 82465922514966))) (node (node (node (lf 40133852274697) (lf 7748542345840383574084) (lf 40133852274697) (lf 40133852274697)) (lf 44535388921925) (lf 68727329366109) (lf 9371927861033094037534)) (node (lf 1270064576834289691) (lf 16443416773) (lf 3309863) (lf 107762944606234)) (node (lf 7449468943) (lf 6376087583) (lf 3342715) (lf 74770146443272)) (node (lf 12685058221) (lf 8855504637150434525356) (lf 7527046286976412385308) (lf 82470754910230))) (node (node (node (lf 42334217805837) (lf 1126008766681956422) (lf 42334217805837) (lf 42334217805837)) (lf 8707854109071898083468) (lf 1153061708849987774) (lf 8043708259921224646714)) (node (lf 999903581619609742) (lf 135804653068487) (lf 3408193) (lf 137449758998564)) (node (lf 134153036562613) (lf 106390194915959185433296928) (lf 6346391609265000529936) (lf 76973196230668)) (node (lf 466993) (lf 16443662547) (lf 8043681221830785957916) (lf 115455700910116))) (node (node (lf 82209907429036952849055752) (lf 999913480378695822) (lf 3326211) (lf 88519813693448)) (node (lf 2751782919) (lf 52232909905947) (lf 3457359) (lf 10805379122)) (node (lf 3825541145) (lf 15906676933) (lf 8855148807692109463576) (lf 78072305205262)) (node (lf 117111747322053) (lf 69827109511255) (lf 6715398556030482104350) (lf 107759522054182)))) (node (node (node (node (lf 1006706695) (lf 135247849963558) (lf 1006706695) (lf 1006706695)) (lf 119310502109321) (lf 69827243499579) (lf 9297996769550045495326)) (node (lf 117659959279767) (lf 64327135158341) (lf 3244315) (lf 945844441963970574)) (node (lf 3288702989) (lf 8389369933) (lf 3539313) (lf 135250735710312)) (node (lf 137451705696443) (lf 68727060930605) (lf 7379409283991684235292) (lf 882787994900414486))) (node (node (node (lf 109962438312073) (lf 1062957271447568452) (lf 109962438312073) (lf 109962438312073)) (lf 100344827939109294114947084) (lf 114852675792889672121417788) (lf 8043618180232095678508)) (node (lf 10478164998020239958028) (lf 65426781003799) (lf 3309867) (lf 141301337702426)) (node (lf 3288702993) (lf 14967070927) (lf 3506557) (lf 891787499989942280)) (node (lf 4228341807) (lf 69826572574767) (lf 8043564128240474112028) (lf 7382286362))) (node (node (node (lf 25840603766799) (lf 115456103743570) (lf 25840603766799) (lf 25840603766799)) (lf 61028197556239) (lf 1056881) (lf 9150566947541339553850)) (node (lf 270361) (lf 5973401685) (lf 3522881) (lf 111061479538726)) (node (lf 65424633258023) (lf 1826977) (lf 8043492064049366286352) (lf 8707754992490189996044)) (node (lf 1564857) (lf 2007157) (lf 8043744272225569259548) (lf 129749620686884))) (node (node (lf 14228553884) (lf 14027448525) (lf 3514795) (lf 88520081571852)) (node (lf 10846928735012546469894) (lf 67626072694811) (lf 3342675) (lf 1062957275004371012)) (node (lf 12416622761) (lf 860231) (lf 7527046284777389129752) (lf 9076680867865308987406)) (node (lf 125358554284229) (lf 140204444672215) (lf 6862999530218191224862) (lf 108859033698342)))) (node (node (node (node (lf 2617368583) (lf 107759522054194) (lf 2617368583) (lf 2617368583)) (lf 972891882211803272) (lf 140204713140459) (lf 8043708244528061857822)) (node (lf 10268893321) (lf 14564368595) (lf 3391773) (lf 882794047717539862)) (node (lf 103365905588364) (lf 14832853197) (lf 3449251) (lf 137447141654561)) (node (lf 4094124077) (lf 139104396091621) (lf 7895918118056491204636) (lf 1125982378402299926))) (node (node (node (lf 13557153932) (lf 1107993268392411204) (lf 13557153932) (lf 13557153932)) (lf 130305886871693) (lf 9445872513899808129212) (lf 8043618181331607306286)) (node (lf 17044242358287) (lf 119311441748119) (lf 3277107) (lf 137449758998554)) (node (lf 11879653521) (lf 778333) (lf 3408255) (lf 1125974681821446152)) (node (lf 8523341879) (lf 111225898279995991998988336) (lf 7379535384781250838556) (lf 129749620686874))) (node (node (node (lf 9961593105863934074886) (lf 1126029657402867816) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 114912858300615) (lf 2105585) (lf 137449759055994)) (node (lf 1319065) (lf 8120901657) (lf 3342661) (lf 10805428262)) (node (lf 135252682408119) (lf 1777873) (lf 5829873772398985314328) (lf 1098955282677825548)) (node (lf 1515697) (lf 139104933028021) (lf 9371927859933582409756) (lf 135247849963556))) (node (node (lf 30238650343447) (lf 14027399313) (lf 3293455) (lf 882794047046451212)) (node (lf 57727112241161) (lf 138003407855819) (lf 3318163) (lf 945864784204152902)) (node (lf 1531963) (lf 909351) (lf 9150404799263056248856) (lf 9224317870850037137422)) (node (lf 117661570236615) (lf 140204310192311) (lf 8043600158137004769310) (lf 1126010965704917030)))) (node (node (node (node (lf 1122313) (lf 7382827058) (lf 1122313) (lf 1122313)) (lf 181425459019851) (lf 9372076526007534436538) (lf 9371909846634584522782)) (node (lf 50031738724379) (lf 14295916741) (lf 3490079) (lf 88520753266710)) (node (lf 129754989961356) (lf 14832738461) (lf 3219847) (lf 639585921259388936)) (node (lf 8389107765) (lf 139104127590605) (lf 9297870667660967264284) (lf 891795196571336726))) (node (node (node (lf 42333143965709) (lf 1062958370959196230) (lf 42333143965709) (lf 42333143965709)) (lf 121509793800333) (lf 115457138711704186097745982) (lf 9150548930943806783542)) (node (lf 52228882915343) (lf 122609976631447) (lf 3359031) (lf 111061479538724)) (node (lf 168229171806259) (lf 761937) (lf 5829873768000938803216) (lf 7305586270103599759372)) (node (lf 12819292319) (lf 140753663295664) (lf 8855274910680699322396) (lf 6979633188))) (node (node (node (lf 927837191354318991) (lf 1126035154961088622) (lf 927837191354318991) (lf 927837191354318991)) (lf 122609439662223) (lf 3252619) (lf 88519813136392)) (node (lf 1315079681447600132) (lf 14564368585) (lf 3293515) (lf 137449758998566)) (node (lf 3825655861) (lf 1990885) (lf 6198817661073102192664) (lf 1062927584633061390)) (node (lf 46734412128261) (lf 139104664330421) (lf 6420241643651337650206) (lf 7382384678))) (node (node (lf 47830836371463) (lf 120410953392339) (lf 3457297) (lf 88520082178060)) (node (lf 101166882300040) (lf 1126020867820241098) (lf 3473761) (lf 945866983227408458)) (node (lf 3959840795) (lf 8121098345) (lf 7896044216647034552344) (lf 1107963581578412046)) (node (lf 1646665) (lf 113643749955257345633878072) (lf 7379535385880762466334) (lf 1126015363751493670))))))
set_option maxRecDepth 524288 in
private def p14062 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22b627f88c086bb13fc45c426389fe22b20e6c4ff04c5064e27f835c832306440e6819291b7235431248d9813a170a46bc4bb027917262e48615013619122d3c62d0b4e026c2f144cd899a169a2f2c5870bca027c2f0413b829a04ea46ac65101361752469c2c3050d133604e85e283c300340f044778a2a133202cc47700b11846204861091a30f8c21e41e5801a0792467c26503f11c361b283628db3119408446d58a4612b22fcc513099513fe2fc84ff0e1917e61b583710db115d62ba80790bf113fe1bb86d48943044425084fe8d370604448469982da100a059c0b3035201b20eec69b0d320772466c42d0a26131a463c465020d1abe00588c68d5b1abc35681dc9197119408248c9826a0f02447c88f087512ae255821c84f309e40ff82ab03f5231e22e88b70956086a462c13f118721c423048c1879a0a1414182b3117122fe1b6884e917b128c431810682bb082c0fd415b82ba073c0ad40018002079245dc29b0509140e1e6829f05060a140f582b3040e22e210dc503043522e617982f506b922de00081e0916b087c43f827a88ef11dc25748b183fa07ec12481ff115f21a410d441b841607ba20cc20703f10d8620d83610831142e079850a9153049c082488984de07b243dc49f0395175e04b802e8003134c00045c582460412296c00f08c514ae20a8362847f08fc0f8450b800a036a283c21f055609240fe450585da07e40fd82490556087c43f84fc8a0707fc280c24903f113fe00480da896711bc29c4129825212cc22c44fd85da09f227cc50909f111fe066850084d709ac45740cf819e11fa27dc0cd0b8913de066887a89870b4c458443f889622a21ffc44d07fd0ff622683fc815b0334056443d889210f221dc449087d10ae224843a87f711341fd40d1889610aa031c0d100c5025606780948123033c0484093819e024a216c44b085910c622584308853112c214442f889610ba1dbc44f076d127e281849e88b7130c22d44bb898612ea24ac4c30929124e27b849289cf142c27344e38a16138a259c50b0965130629684c08923141c24843478a0a0d1a27cc4ff068d133627e8346899713ec1a3446789f20d1a0e5c4cd0395116626581ca80031164000445b88ce000222bc45b0001019606880648187032c061445581a2175a229c44f0a55084e16f8212848709cc121445182de2222059c0d501650efe22b83be877b115c1de443988a610e2202c4550809111e228844688071154201440188aa1002063c0d3018d1116228844488871144221443788a610da21ac4530869224609f84b7020d133e0e583471122133a262c4c5039513460e584d1099d221609f8109096f221425b446188c2000223bc4f708ed148e283852291670bc410f45a58c5a15462d2803f0aa118c6317840b0c6121b605b801508eb0164000886d08e922c60668167012922be013812f007a019a1e9c3d307b60d8a456c273062e0d721dcc44f077122ae229817307ae1002454c1a5085d229e1b381ec914b0d241a68244815f034401f8311015d228e06681a1007a02ba44fc3c705420a1223fc16905ae0d1c23f809088d703440b482d708d60192329c1eb03de0d9c1224497892e078a240c5030901175e098826d00c51716189889f086214bc24ec50309390f0e1e183628b43194c2eb85c501421682329c8a30c220274329486f83ce091a1ddc86f0775228e04f809b0c4d22860c281068a6b082c0164517819a02ba243c0cf090d122628b8488899313240e54067819e019a23ec4890a2e11f225fc535097d122e281848a913f0694057447f8912145c27e446d88da11fa44ec36703e1121e04a8487015d13b613c84ed0275226e13281fc9133025c04545ab85de16aa26ac2a71131125e26a80da890f125c29684868a1311b4284489986d207c2033c06708d711f42358489012914ae098826d0775144e296852a85230a44278851289ab1294246c4f709a911c6238848c8b57060428e44eb84fa0004275850708c1068e0d1819b032e16aa0d1c5a50346170a109c2730425140628080ae8427079c109426384e20cbc44c826306ba088416f81f08487079c18d82428783115c1e04899862a0c5c0f844c7898e072a131c27104c60d7244bc281050622561e682fc911f223c0e540c581a60312131c20904c5224e0c0813e912311c4282451588d61452280c347092e14b427d44f18a5a13c2237c46f0a020d1a447c4c50a6714d429944bd8a5a12f2288c0a709d2123e288848e911b0e141d446718ce219bc0ee488b87920d8a444c1a7028d221e0f382168abf034c06b855e910b141c256488386ce0d8a04cc0d705c20262440c0d7013121fe25584e890fb144423a44418892110243dc44b0626072c05784c710f314b424b486f8396142428584ca90d70a7c14245218a22148227ac53509e9121628384848a3f21bc10f445d88ba000226dc21f10d60422258c123021111a623484b088cb12bc231c00108ca118a239c51f08e512ae28884da88bf12ac06d845f09452196000886501bd21de09e84ed04f521d628384ea8a3b09f409f84ed89da13dc25c44a18a3a1282439c143027921c628384b690df000426d886d8a221172434c86903c121ae25784df89ee137a434c4d909a7147426940dd81ba219e00088658942147422c48638a2212aa430c1250211) (ReplayFast.packedGroup 6 0xb4c2fc442b82a60d6c0ed844f0c9506be0a9853909e606bc06b858101aa16f406c855501a61824167835903b203240e584c70916144c29b862b004a130c324842b080914de0a9853909e606bc06c8555059e23a429b826d0c9914e6069860901aa06f40da85a107ca18ea279c0d502a616f4069860903aa0d540ce81a50c7213cc46a453781ae160406a85bd01a618241ac80c90396131c245851302ea10ac324830d05a6133c05d80908887122c16a845088570f3c1ea88d5062610b20d7c0d90aaa04c4474864c82a70b3c06c80d3019203542598153013606642a781af06720d0419e82d305a20b5c30c861b0c46110c1f785a1098a146c26881310855146e1ac80d302ce058c2ee85f107b205d2262c35903b2034c29d8531087a0f8c20083cf07aa13121f7c34f03a20fbc223444381a603540d681b30bee0f942d041af81a6054c04d80d90a9e12cc16780c901aa07541aa8443035e07040b0816902c617dc31185f111d2188413683e50b420fc41f183f30c360ca421e853908de1594279c3d708710fc61ac81d908050f961a781d107e2111a0d7c1530136034c1f281af0bda109e0ed81d102550f960a9809b01b2034c2a7835b03b60f940988426898b10b431243e582a6026c06983e50be212cc06c854f0192110c0cc84c90912072c22888e90c42127426884f30a6207541aa84c508720f3c1ef8619061a0a4a1f2c0c902a6026c22181990992122425983e501290a4e04a80af0526008401188b6898b054c04d82cf01a603540ea81db0aca189421f838f871e04642f24451804e0252221c0d3089e10ae474862087cb034c0a9809b06b6076c1f2844f084f0f0431043e582a6034c04d84b301b2153c0138613003e05040cc8359019203541ad81cb093a02bc2e483e5110e18621f2c0d501ae0a24038415381aa07541aa80d702a6175421c83e507fb0f5c1ea807087cb0d540ea80d502a6175421b8439078a034c2cc81b109660d6c0ed85d3078217441f2841707fa06542d883dd06c50ff606a80d90a8a04c416b8169089a0f3c06484d10a360dfc1ff43e581aa03642a281db06b612cc2e9816907821744098844d01a616640d882cf01921684195817909a214ec0b2c3e50879054e06980d50b3206c4259819b02a6174c210816905ae05941b0844b01aa03642a2834f01920d6c0ed81d10782174409884d10a36109c1fe83e3088d109e06a81db06b60f041bf85d082cb112c06a80d90a8a034c2cc82cf069e03241ad81db03a21c4c0b284430b420cac21383c10ba204c41da888e884f034c06a85990656112c06c8545019223a42e8813104da1344267851b084e0ffa0b2c3e3059e1c4c22580d501b21514064835b03b60f0438885d102620e0c1c784d10b4616a428d83fb02ca0f3c22885b082a7066c225842101a603542cc81b101b2151425982cf06b20764064835b03b6054c1b085a10e260f0420184050e2217441f183cf076a04c421585370a76144c268842d02c60c2c2d884bf87b217320a9c34f03a2111c0cd844b01a603542cc81b101b2151425980c906b6076c1f183f10b6a01dc0b083c10ba204c40bf84c5097e054a167c34f03a2101c22282ce91930364069854b0262182a2e0c0d301aa183404e85c08ac7034c06a88d88ab3034c06a80d70ab202742b146318ba6026c311456581360c4c31244b381a6035406b856501361572220c44d02d20b5c23b83fc859f0d540ea8407086e036406980d506b6168447284090aaa239c167812f026218c4464864c859f03542de835503aa101c21b8651062606940698609065606f422480c906b6076c16784d10a7611041f184b30c970f0432644b38192035c2c080d90aaa0d640ec826d099e0b5c201864e859f034c304832b037a035c2c080d90aaa11241ac81d9019205840b481630c76193c31c88e90c9a09b4201817307c60fcc32484410c960b3c25948e986b6076c1e048e781a603542d0835503aa101c21b88e508120d6c0ed83c10756193243dc07702c221ec06148e581a60354207840b11b5102606980d50812236646c860e916b044406d46fd86ee0df436ec37110811b3613888b482e705cc1ec840484e307ec13881fc883f0f241c2841e80b301640844511823e0bbc2884641870a0f14219841c8c7b0c5c122461f852e0adc140461d86ea19fa2c1c0d301ae18f430e80770b05161606980d70c82187c03b858486f30de437e837b0d990de61be83790db903c6078802a8daf1bec1be83750dad1bee37d83770d99238e1bb869491c30694216447d81ee1b0a1dcc67306ee19fa13ec289028201c2100c2050402199208fc2ef04f9046e08d81d3023d09de017802b05b609dc0c94133826209b41dc409382d20b5c049847d00c903fe0b5813301fd0b7e0b483fa85b30b7c16c81fa91170e2444548b5842e07ea43fc361083e0f1421c4263865a098a386c2eb116917e62fc842c8d3309d41df43ed85d60fb2131c2db04c50fb610f887f04f905b60b68699080a0fb438648df846608240c944d389a6078246ec37d0d91233619980c4892f003424b48c182da10121a1c33d06820d0c20581b311990f4616283cb050505d60ba840482bf06b40af84c6815b0c4c2898879085e0614056416582ca0f441fd48b9859207f2281c2f7079a0a1218dc31706360a1227fc4ff0a05)) (q (ReplayFast.packedGroup 6 0x34c304808d00e20d640ec819d0526112c18980cf038e04c43268405073a098432282d704d200fc28b847f093202ec2448090819f0674149831301b21554069860900e20e341a7835b019e19341ce864504d200fc0d0846d09c6018c117804d00a205ca0d0c0d90aaa01c40ce8293019e19341ce86450152126c05740cf889603642aa80d70b02034c304808d06b2076406480cf080a09820cec0a901b21554038839b07461934322803f0622067424d8516833b03642aa826d026201c41c6834f06b611b4271850908aa08bc1db804d049e05ce10c82650c8d02a60468071038607140d080a9033a069431786390ca20e6c326834301b2155413680d70b020d6403382d305ae19240b98260868703642aa80d70b0207640ed801f004a04043154323826209b41dd432184da13e422941bd811a0c8c0388641079e0e3406980d501ae05e42d083fd01a603542c681bd064e0d640ec856308120c1c1908428864701c432083cf011a0e341ac81d901a6035404f80a102f21684207832503660b942cf819b01a20c86294853305cf10f41f1840285cb035c06a83fc828b034c06a808d00e219040bc85a10b3206c425983cf019205ec472818307ae16c40b184c7097a051216ac0d301aa174404d8620859f0d6c0ed83be84c30234130864e8527023406980d511b5098606980d50c6106de04680d301aa18ec2f9809d0b6506be1c2839f0a55067e1e582c1050d05e61a781d10889059e32e82050d61054e222813382661034205862682671844304407180e20236358836b0d6501c606a8153011a0284069809f11d2166c16781d506aa01c421c816701aa054c04680a101a6027c1aa81d50872167c0cd83070266036429f88e90b3609b422782cf0192076c0bc84cb0a260e3c217417981aa034c06b855705a20b5c2cb83ef0b3901c609980d502a6023405080d901a6027c29f88e90b3609b4098844f01ae155c16780c9079e01c42cf8307033610b4297846f05a60b4416b85950b2e16741ec83ef0b1616840b1834280e304cc06a8153011a028406c80d3013e14fc474859b04da04c422780d70aae03240ea8355086e0f1403883d707be0f742ce859506c605a416b8303082e11bc2d081b302f2072a038c35503aa10dc09980d502a6023405080d901a6027c29f88e90b3604c422780d70aae0b3c064835b03b607442c5819502c601c42d0887f03660e240e584d1090214ec21d83af0b1204b402684550072091408e859100821792038c0d506aa075421b80d7082e0f4c038413382a6023405080d501a6027c06b834f03aa0d540e88321064a0ba417383230b2e16842c98447088a0fd40d7838906c6107421c83db07ba01c2046c0d901a60d6c0ed808d0a960b941ad81db0782054c2ac819f0b820b5c06480d301aa02342c68309036e09842d0832508de143406c854b0c160a4c1d581328527034c0468153033e17041bf860a84c3054c2ac819f0b82034c06a808d0b1a0c241a780c906b6076c0e882610782111c30583e306fe1102148c471012909860a9819f0b82034c06a808d0b1a0c242ac832105d20b9c19186070c060b5c069834f03aa0d540e88447088a0f8c1fa81af071210741b18439079e0f6c16f82910c0906be1a7835b04c20b0437f419f836e034c046815301aa0ed40cf81af06420c9430383ef0b4106de069808d06b6076c2278292833f034c04680d50b1a054c2ac835903b20b4c16882d50c0a181c2ff83ef0b4223a446483fb080610140b983f307aa17bc2f98563033e058c0db84f687f7034c06c854b01aa16341ad8355007200fc4378600876b034c06c854b06b6076c172c26d052506be0a980d301aa02342c68309019211bc26583470a5e21e42788471035d0a4e1e0860a835f054c06980d5011a16341848559059e0d640ec81af079e10120d7c0d301b2152c06a858d03aa0d54470860f08720f541eb86050bde058c0ce8451052502360a980d503aa0d5406b81af087202341fe85c0811b03540a9809d11d216fc19380d3011a168422480d90a8609b41aa81d5035e10e41e7843710fe0e242ac816905ae0dfc064870107fe0b9423b41af81aa054c04e88e90b7e0234167816786c21c4c38c83b50e21023606a8153013a0d6c0ed808d078216fa046c153013a0d3c06a81d1088e11141f1808d0b82059c18385c3082e06ba0b3c1530ab20b5c0b480d901aa02742a1826d0262113c0b38327019207541aa81db099e11bc28c83fb079e10e408c81a2811b074406a809d0ab2076406981d503b6035c1f283ef0b66023403b869d0d3e0ed40ee41af81aa07541aa83070606170c2dd83d30871059e06a8153013a06e421385ac82a7054c1ad81db0c96035c0a9858102ce193c16b8169085603542de80d90aaa034c30480c903aa076c098826d035e03040d081190c5d06be06b858101b215540698609017a02e40dc81b5012618dc31d80ff803e009407f862a818303041368131099e072c05584810916115405b8090818304c406040cf82620b5c0b481a5019e030606080bb0396122c04840cf834a0c4c136813105ae05a426780b9019d059e215815301ae160406a80d90aaa034c30482cf06b213cc0d7816702c2058c315863b0c7223a41f2864d0b4209b4195817501ae160406a85bd01a6182406483cf07b20f5c32488d5061a) (q (ReplayFast.packedGroup 6 0xb942b181a5061201c41c684310a5214cc06a864102f21684204832506b2076403381c105cd019e1e78063011a008404f809d01a618341728563034a0c24038838d086214c406a864102f2168422480d30192076c0e884d1037604ac2f44063804202341ac81d900c606f42024065859207ea031c0d301aa1704050859c8043019c010808d01aa16f406c854502620b3c16a402181a6035403380ad0041008e0ed81d10259008601080d500ce16f404680d30b3206c406b855d019207541aa8023080e05ec21a83cf02f21684224814504c20b5c0b484c90a2a018a011c0d701aa019c2ae80d90a8a008c01285a3003e07640ed810080c70b7c1b683fe8047008404d80d500ce16f40698599036203642a2807106b2076406480650902018c03982610802008c45586410b62195c0ca81ca80e7035406c80670a8a026c069859901ae15740ec81d1012601cc03b81590b69018e06a80d900ce151404d806508f214cc24085bd01a616640d880d70aba02341f1806304c2024c03b8079017616d42e7843d07ee1682031c02101aa019c2de80d30b3206c403880c90046018c0e58197032a16a42d88395074202541f5836280c7035403385bd011a01c4069844f0892195c16a85a1070a10541cb83628047035c06a80670aba05840b185b50b620f9404a40218136035403385bd011a034c2cc81b101b2151414980a9066e0c3c18585c90b9a024403185a106c202bc010806508f202e429988d08043035c06a855d01b2151401380230042171c45b81e70de902e604880d500ce16f4149819b0896034c2cc81b101ae1574038838d06b20764064847b0902144c0e580d102d20f3c2008260815f034c06a8067015b166406c80ad0a89018e06a80d300ce166406c854500c602b602784270b5d018e03380d500c6172c14980a906161734069808d061e172419b85bd0336112c04d85990362035c2ae80d90a8a032443d85b507ca09840b48459039611b424f80650186007c01380790b8e173c0fa821280c70354033829301520c2c2e680d3011a0c3c2e483370b7a066c225809b0b3206c406b855d01b21514064805110f616d41f2826102d2116423684e700ca018c00f80270072171c1218213043207cc12a40a9852602a4048c407069e074406980d5011a0a4c03380910b7902a606a80670b7a066c225809b01a616640d880d70aba0234038838d06b20764064842f0a5214bc298853309a205840b481630b6a09842d883e50b420cac21e846f07c60b4c25f84008137035403385bd01a616640d880d70aba03642a2808d00e20e341ac80c9068a0cfc134826d0b920b541ce839107320a4c0d1809b085e14c4268816102d216d40b68260813702341a780d301aa07442038091881611142d04067811a019c054809b02fa024204dc0d901a60234033809b0a9e01c406a844f08960b54312839907361854025803f0ca902a606c80d3011a019c04d854f00e20d3c06a81d1025e04c42f282d507260e6c0548445088e02ae1e4841c81530364069808d00ce026c2a7813105aa01c406a812f0bca0e7430a839b0aca0a4c0cc838d026610fc297849d015d0246069808d00ce026c0cc84b3019203540ea835501220ce419e82d105a60b5c30d861904c20fbc28d85a109a2131420388e507aa10d2048c0d3011a019c04d84b300e20e3406a809102c205a40b185f704c217c41f285a1012a0a4c2b288e5087e14a429980a90652186c1f983f0815310f41f183f0812b01c41ac81d506aa22ac1eb841f0869024606c80d3011a019c04d854f033212cc1ac80c901aa0d6c22c84c70396138c284848b0886184c05480910156133c188830d0b9202540b9861881570234033809b01a6184c038838d06b6076c05583b7077e0b52055c337009a034c0468067013603642a78071071a0d3c06a835b03a2094c30b826504ce08641c381f50c360ca42d08445088e0f2420e81af0c2a00fc11740918192019c0cc84c701521344298845908da0364069808d0136153c038838d069e03540e8809100c60cdc01e803f0bca17241d18293085e101c0a940a981b2034c04680670136153c0cc8071071a0354134826d0b920b541cc839d0526179401e80ac81231164267846d0156018a033c0d70b02019c13082d7089a024405480d90aaa034c304808d01920b3c326813104da030405e80b9037206d4049863701fe06da033c35903b2101404685390122019c05480d90aaa035c2c080d30c1201c41c680c901aa19040bc85a108920b3c32681310182134419e82d30a62192421883d50ca1024603380a901b2155406b858101a618240468071071a032406a81c902c205a40b181b704c218e41f285a1065602441eb83d90526192418982d3086213ec297803d007e11bc31785c904da0e74326409181ae16040b4826102c206dc1ac88c080cf035c2c08359079e019c0b08169036e2304130406781b21554067862f025e02a406b8581011a03240338341067a0b5c4518261093a14e40e5406781b21554067862f007a04bc06b8581011a0d6406980d506b609ac3218091067e0c4418680670b9219240b9c01f110d024606c855501ae1604067862f007a04bc1e780a901a6182404683590192228c2438499093a0094244862b012205d405c8261089a072a067c3cf015203642aa80d70b02) (ReplayFast.packedGroup 6 0x142a0b0c28f02c10cae219888c86530ddc42343278016116a192c37706f62112191c85106d6214a190c3731021054e3eb836b0fa901f603e815286270dec1b8837710b50c461bb885c861f02dc053430d89760a4a136c01904d909e600c8278861720441b588088393123c43881c886130bb4182430785d60c1622d84eb09c2141a068c28f01a10c0e0c088c486030ecc20942ff88420ea216ac2d50f490ac627a82b085d31e541b5879285cf005c0c08290831b11a410d408d83a20d540ea818d01190b9617687f685bf049413342d7917e214a12ec25d03f90b561b587a2856f005405b82b708c10b4e1b5880685a30bbc0c181c7802a02dc0e38460859f002c23142b7890a0212159c36b0e890a6e1b587dc82db002c0b64293814e01f409f4229845222c2132c24f04c906ce430801908c9058e00b816282c3050c0b081b285231194258426b86da09aa0e1c371038509e60bf826d829a2312102c007040909ae1b987d0845f08bc4004205840a004445b42438486201202cc0b702fe0162134c7c906d61f1a133c1130209072e11281ca84cb049c43642618ef20d943be425f907e0d94421425984be09640c941c586e2071212ac37706e2213a129c7f906d61ff2125c7bf06d61f02121c36b101905a60b4813e845f0dac405421b85da13bc270850709f908661bb83711095084e3fa836b0fe507de1b8883c82c7118c0b141e783ce0dac1b887de83cf207c1bb87dc83c3005409388ca8397005445b41c9814e020409f41c78922029a0e2c3770f71070e1bb87d0815f02bc28284d903fe134a0e0c1c106d60dc43fa41c18fe60ddc42541bd826606e637e81ae836f1d140dac3770ea906be0d787ec836713bc26b80d0834f06cc0d387d083670dac1b887c0836304cc0d7c36b06e21fba0d3c3770f7d04ee089813a8347068c1b583710f5d069615c81fa83471ee41bb87ac82bf057c1b4836710a90686089819d82fe04ec25b887283371f3c1b287d2833320041b28804832f05fc463417d90920d94426417b903a0d94410417980120444432417586ca1d5a0b9c7bb06ca1eda0b6c22d000105a605384930971059608987fa82c712bc2e2416182fe235a0afc83306ca20ba0a9c1830a2105161ba837d100504ee0bf810682670df41ba813186de200a097c80706d6203a080c07d0a3903fe24684df04360782068c27903c5033e0d38118818705c416e88808183108c20840bd86be0acc16c8282817702ec1b9836d0ef502ee3bf836b0f0502e614d80b100dd01a606b80d500d102be176821c815b02b41bb83750ec502b63b4837d0ee502a605480ab86ee0dc43bd40a98ed20dac3b3409f88b613bc27e409d856e0a0a04dc315032502661b8877c812b050c09d409382fe230c4394091844a0792046c2fb003d01ce0a1818305de21da038c88101320b740fb4067844a07fc45b4063832a057a027c20711bd009e0d284fa804b002445a402386020d2417f40218ee21dec1258774803f0d3c06980d503a201c404680250b42007c2228447070a02aa00fc0d301aa023401285a10042007c050809f00e2009c01182e906760cdc03180d70aae05a406c853f089a0e340648179070a10540d783630b220e842f28041045e13940be804e804f101c0bc4023811a007c0be80d301aa023401285a100c6008400f809f01ae02842ab82d7089a01c41a781d1004e019c2f2819700460c1c182859f0b2206bc22240238a620e3406980c901aa0d1c21780230b3d019e06a80d901a614fc0648067068e09a41368591073a166a033c0d301aa019a013c063011a008400f809f01a6035c06a80a10aae05a406c853f089a01c4064804f0bca009c033c307060a167c1d18590804f023406a80d30042007c05080c900c6113404f80d90a7e035c2ab8169009e179401285a100e20d3c0e880270b3e0e541d0852b0889013e0cb812f09a1009e031808d0042007c04f80d301ae0354050855702d20b5c06c853f089a01c41c680c9033610bc268852f026204bc237859b0bca09a41ce8590804b018c0468021003e027c06980d701aa02842ab816905ae036429f844d00e20e34064840f064a06cc012859f060e066c217852f0a6211bc268826904da04bc2c8859b073a1792012c01f03660084192840f00c6023404f80d301ae0354050855702d2036429f844d00e20e341ac80c906b6009418283030b2216541cc83a30b3617940988197064613441c0853b0b1e10ec21e81e7075a0f9c108859303ea165a012c071011a008400f809f0142008c0d98325081e018c06980d701aa155c16b844d0192119c29981648047035406c80d30a7e09a413685910732166a00fc0d500420234012809d0ab2019c18283030b76007c0468021004a027406a80d90a860b3c2df80630ab2009c026804f004616b200fc0d5003e16e2013c0d901aa150c136813108d5007e06c80d50a860d641ad801f004e221c2db406781b20354010808d004a02742a182cf0b7e0c9c031855905ae1134038838d01920dfc190402581a6019c2ec806300420234038855901a603642a5802502d20b5c1c682910a1e01cc167860a80e70e0c229406783b2076c07e4063804202341ac81d901a6018c04e809f0c1a1014010808d00c6027404f835b03b6019c1df88c880cf0f3c031808d0042027c04e80d30c1a)))) (q (q (ReplayFast.packedGroup 6 0x1aaa01fc047007d017e06a80d70ab6036406b856f007a14f2023c0d901a603540238591007a1532023c0d901a6035402380410a7d0116022805f0086001c049818b064e138406980d5027a08ac0e482e305da133444f81110d8104f606a80d70e061afc0b6827d02f1024e04980d501ae01aa049c04500be0c9c26b8289027a0794115870501261b9209ec00104561afa02fc04503ba036406a813d000e012c33d805f029619a202fc67b03aa074402f818f85c60a8a0c5c3650655052e132867e827b036406a817f000e012c33a404583ba036406a8019000e012c09e80450ce605dc06980d50456169c08881dd00321ae209ec1dd00321b3a022c0d901aa001c02581dd003219cc115804502221ae2008c011002a196a090c2f1038d017e06c80d308b61b642708121043e092402f403f81b2034c06a85e30b0e00fc2a3404583ba034c06b81070ade178c02284ae8253044445e8024824b077400a8463095e0424093867e821f049435940c981aa035c22d846309de12e413d827d0279011603a84628077036406a804500761502046c133067219a2021c22d040607540e8818b031e010c01986810d0619b40c0801f052612e4439866e808708b410180430de61a9c35d81110339010e0ee800b00861ad40bf826d0db5010e04681d503a2062c00581dd06fe09b435186df0016077400f826d05c6035c18681df0086071c2258425021e104c0648493059e02940538075008e15ea064c1dd019212bc25c810911260ec40dd814b025108b60ea81d10316007c17181dd0dc21bac0c786a5045a0bfa101c08d03aa07440c5818f04060bfc1bf8381006619b21c0c381070b00cc33b4381870200cc341438183ba007c06c80d503be042c02582930972224c0a6867285270b8c0ee8493061e09fe01a866883bf077400f82e301ae228444884af095a124c43880a7052601dc04084630af615fc0ef827f0af90bfe0c780330ce9080e0c781d503a2062c00f82e303ba080c37086eb0d4a08b60058185038e00d4345420383ba0dfc10186a7001609b4351420386fe063c00f82e303ba0e3411686f50406010c1c08411070e0bfa021c5250a4e124c23484bb014a041c149804308c5080e01c8202845b063c1bf838d007207540ed822d070e045c1bf801f05c6077406c80d50752108418686c702221692186c4110a4a149c249830d059d08b600f82e3001600e40ea81db023a08b41c2438d8072007c17181d503b60d9408e8381045a002c1c2c1dd038e00d4349422d845a0454316438183ba034c06b86ef022a22442f080770ad90dfe0bf81810d6d0416088810486db0e144414361806600aa1a4c57700f218fa1a3c1330d4e1a340e3869683bb04cc0ec81d503b6074434f836b03b90cf633c80090d7903de19e80f70da50cf6079847c80a30364069805085cb0d9c1d4413385ca04cc46e86e285cb04cc19e82e50dd1055e0ea81d105ee0a8a099c13303b2034c0e880d702ae02221a2c00700950d0e06a80d7053e01aa1a0c235114d055e04382c502ad0cee00280f301b904ce099833a867f1bb41b586f086770cec06a80d700d601a4144814101a6035c043808902920aac276433b8dee0cf419d408d869e023219ec0d301ae0b24044433b8e120db438342e586da1b9a154c5770ae60f9c2bc411991c61a2206fc07b01021582028c6330aa601442f3402b869e0d54015400783aa076c08c800706ce037a003c1db03aa046400380df831e0e14172836280570be416840078216076c0ea81170062001c154802b0d22037c25188630b8a1b4a015c0d501ae00ac078c28900d500ae085802b03b6075408b8031000e0aa4078834f06b6233c19d40f186b203641ad80d703fe085c078849686770d6406c835b01ae08440168201092e03e419d42a98d0e058c35c400783b6075408b803102320d940158359069e036406a835b06aa035c003800d0cbe1b0c016806b04220aa444d82c106da1b12015c1db03aa045c085803100561a3206fc33d01bd00ae35d81d901b2076c06b833f000a00ac331433f82c61b2a0c7c34f06aa0bf40c7402b81fa00aa147c013051d0cf60a0806881ef03e407b86b886770dbc33243398cea19ac336817f038d0c7606c80d70059080e0ed81d5022d063e00f81d503a2063a100c2010cce080c37c42e5869e0d541688895069e0d5417c42d183aa074415142b7831e007a151c189003d06fe15182a50325022e0df808b0189028e17680a2855f0abc17682ef10510abe41682f1104d09e613c87ff0f560bc43f8427984f20bbc17587a884f30b943d8426386a20b320d5c3a7074a06ac12ec31d086906e60dc81ee839308ac10e41b983e2098c14241b78222058a013c44b004d06be1be8324828b0ddc38f407d80fa0dbc0a2807c82c30dc40db407d80fa0034125807d001a070a097c3710e390406091888480ff0dc4397407d80fa01fc0e0409f86d60db4407408382c2201a03fc17f05da01fc04f845d0392118203fc2ed00fe029c24784b509d204fc04184fc80ff01fc080407d80fa09e401a812f055e054415b80ba82c30dcc401407d84f2092c03e81b9006a09e4054817f02c2005422e8863021204ec093880d06ca202a03ec88b035e09e418582d100fa0aac12e80a880fb0bbc2d5807d09d506be13c81ae866f0ddc42f428f90ce) (q (ReplayFast.packedGroup 6 0x98407f8017033103fe0cc801d04c2066c0af800d02e6048c070817a803b066406c817d02be066c09a801d04be00c4099822b01fe04e209ac031026604d409cc4af094a066c01280e3020904d60cd815f001a118a06cc199006604cc06c803504c103660cd811101b2057a099c1750ea504b611d81ea82570b74066409186ca0f841d4828901210496127812709b504761b88786818b2334062833503f9016609380588233082c2824059802a016208bc83906e620ea08ac3770f35043e0c688a081e30534078410986ee20c203cc07900dd03ee16488b9008e025c19a805481ef0c5c45282fc80db082c036401986ce0062078c1510fd1035606a87228193032408881130e7903860bf86d881bf053408040d9801a058a06bc2b900210356089873280c706b403140d38562119a066c317065a0042065c32d059a0d4417e407980f20a0a064c73b022a1d7a059c7410ea21d243a781a10e8500b604b802c808b0da4022401b800a14b2003c8b905920f2c1e8800711a6006c05940c3850e0a1415d8299002100ee119823104b600ec0d2801081670b643664087812e021a051c1ef013b0d7c141409b819a032c051406d82ba01b40fc4093816a0aac047408d85820a1c14181fd04e20cbc18a82d90021018e0ca813900c613040c3406d866201b2045c297013901b60f681ef04de010201ec097050a0a0c036806b057e06a418c814702de00f2040c1d303ae051a03dc0b300d501e6061806a80ef082c0fc407586be0a12034c35f03e1019e1e382a10505018603087c3022a1d0a030c11302221d3a02fc2eb03021c3413d84e910c61484180810880af044400488ca80ab022c06340518fb20ddc40b404f826a0efa01fc2b30e8d000614f800080370cbc18a8295007e004400d8888808f025c0444045878e0a74000404388be041a000c0010505001e1af88d30586001a000c0010371010600081be807f000412c403d800209da01dc001009d00e600084fe80570004456401f80020d7200dc001039900460008192800f00040fe832f04e20a0c05e809a800708d444e400180060de40ea81d1054600041a78355000e00441a7813306b2000c17b82cb006a07440ec815901ae000406c853506b6076c1df801f01f604b401581db03b203ec0ee801b007600e4040807b0abd00ee07080f70cc100e60ee80d301ae15ac03b85da80570d640ec840303a20d3c22381dd0056161431a863f0c520ebc1c1870a80570d640ec840303a20d3c22380d30056179c2fe85fb075e0f9c38a402b86b2076420181dd01ae01e41a482a90ad20e0c387401f83ba034c06b801f0aea160a00dc1dd01a6035c00d8038803f077406980d70b06020403d85668037077406980d701bd006611a8387074900460e881d5056e00041a7835506860bea001c003005604cc0ec81d102aa1b5c1e5834f03a20b041fc81570889000e015803503b607540ee802b0066004408c8003022e00fc05b81a28007077408c8015000200ac019801103aa07440c4801f05c6000c0ed8221046a047400c801b0d921b440bf80c88037076c0e8812b03ba036406980d5016e048c2a48589007a177a00cc1db03a204ac09981d902aa077434286a30d4a043c0a68050802307540e88189003e0b8c001808c800f0d0c17c400380020d0c1b0800101b2035c0018009000a19f40038658800700040ec80d903aa076c0e880d70ce21b0c001865f000f14d41b7833c800300ac003803b046e00d419f80010cfa1a440058011003207fc18e401983ba0cfc0e5800680230cfc0ee80410056006c01a80010d220054003803b046e19f4005845d10fa02dc1ac835b042e199c0308042800300ac01a801903fe0c7400881dd067e001c1128205005600ec11b80d501ae196400580f100010066015803503ba011400c80150d1101160158007007608dc19f8225116e002c1dc404181b2035c020865d005a0cfc0158007007608dc336800b03ba00d4342801500cd010e280805480830cfc0ee8007044a0814358403b80560d541ad803b000d006e015800706b60d5400d803b8066091a00dc6fb0056001c11b833f0036002c30e401b83ba006c003833f044a22dc19f835b06b2084418e8200802300440ee402b83b203540ea80d7005601a403582a1028d00e62f580770ae1001e01c8007070a07540e8818f03ba00e435380410d1a02dc09981d901a6074437080430d9605540a6803b0be9010e01c80410d4e05fc1a34041806a001e0038039008619dc37080d901a603540ea81d100821a9c0c4817f0aa2169a020c03902221aea01cc039001601041dc804381b203541a240418072002c00680330cdd00e60ee81d503b6011c01c805f008202dc08b803e8083017c02180450082140c14481dd002a116c26b80d901ae078c0ff802d02cd01060ee805f002a011c0ec81d503b60744356804100ea0b8c168404183ba005422b847305560ab435481fb03fa1acc0ff8249024e078445b804100ad01d60e881d503b2076c27586ac80bf011402f80350d09017e021804503ba00d402f868f00fa1a2a02fc2f7003e05dc0ee868903661a52023c045008e09fc099805f003e05dc092405f85c60ce2023c033008b036406a8045008e0d143364047808a07740ea81d1000e00fc023805f00ea116c27086ab031e0872023c0450456) (ReplayFast.packedGroup 6 0xe001802d005600640e9825c80330064061802480ab06140604053830a0bbc0604039892221c401c4051853e01a4435404f85c2085201cc87503060bbc08f813f0072029a012c025009e0062013c241004d011e022829f012e00f402d807b06be0c7c0f840398292024a013c2a71139007609381348013002400e400b8016068a00fc0ed01d62212005c01f0016086200fc2130017008408c8021003e008c01880270a0a07fc176800b02c1009e28281ff05da002c01f40238122020a010c08504aa023200fc1e7003e00e401382ed00fa008401181830436125425d80a7027e02d40a4815900aa0bb424a80a7016a05240ac807d001a116c07682e8804701f4011805d0f19008e03e800d0436116c011801706e21e02011c05d0f2d008601c801f004e008404580bb001a060c03e82ed03e6141410d81ff092a12ec22d809b014e008c09f40218072015c0104027810a009c3de875d0f9a011c3c480ff00ba1f2a013c00d01120144178818300a622e403282c9049207fc114821f00fe137424888710a46029443980270821014e0c1800d010a014c3b2826d0eb5014e006808502420b52028c00d010a1ddc06487fe8047052405a800d017e014c1f6870d115e0aac1f4828d0516089c04786a101a5007e042803900460abc0288095003e021c0388760810f086c24a813903060c3c02e8114803f04cc04a821b092a12ec00f81170306029c09f80b50292021a00fc0c502b6007c07880b70bed0256042882d0ed620543f1837b1056011c02e8798808f05340234055823a1e2a01cc1a7000e015404c8095007201f4003809f80ba0ba204cc007010502560428269000e02360428252807300e4045c26b02a500e6003803881130214191808506e60b5a042c0fb00ed002e005807e81071f9c1b587e480ef01dc189809f100501fe1158869039101de1bb837305a501b61b8831080cf1cac1b5872880b3093c02c405786f60cda02ac29b0fbd011e05b818305e205a201cc09f010500b611a807680571a640af4025846a058a010c3211025007e3cd83730f39001e1b88007003e001c00e80310369007e01880090369007600e8463094a015c0718024803b03ac07380c70209001e0d180ab06fa001c002801d0042007c03f829f007200ac11d8098803f0034002810080030d9c000400786fa079c00b801d00420ddc0b5837b08c221c41b8885b000e0b043d38067012a216200ec37d003a008402a80a101a2002400680db002e0f34016837b008e0a7c435828305c60bd4155814b00da07ac112801f016e053404284ab0905007e3d0801f0e7d011e1e6837702a2023441b402d81b60f3402380970116051c016834d041a022416280ff1049034602a80c9802e0342050c01d043101561be805501420084064829f02590326006809081430154004800d004205441b8874d003e0c9202ac01d043202841b8824f103d011e1e688d30586025c02382f500a9011e16180468143005c09180c90db2028428f40db879a03f2010c2550042007410c8377000a036c37e837102321cd206dc00d06e220c2010c37d04aa008405540d182fe0a42010c01d0042007406882188043005c0fb82ed08b6138410f8371004103661e4836c81a3005c184401d838600740e240c9802e048c23a401d86fa007204cc009000a04ba048c3710211007601986fd006a00740068009000a024404c812e803b00d400e80c90026005c0a240c9806a118c257837706e202a42e281110ea9007637e80350132007400b80aa8133082c0fc82230081007601a801d01230dc4064401d829e1bf401a8463095e116c26b84ef01a2007404c812306e21d5c0888102803b00d41c483c506c6036404880f5003a0b7c3bd40d98246099c1b880d881931d2c0ae876c81230034231845b01ba129426b814101b6042c06484330121040e454810302fe207a0b5c3770db9057600481b682a30dc4411414f86ee0dc4420884f05ee067c1bd885a825b053c015401f87920a7c141886b057a0ad4179801f029604b209bc00f060903f617988ba8183041c36a80c0817b0da41e140798482227203ac3cb053e21ac1e8828300f20af40b5406f80260cea017c111027900b6016802e80db01bc14f806d02ba053c0a880bd0576033403a8010805f021c44c8333005d00b601685d7026e03f201ec29f007905ae18c82fc81f70f2c046405d859222e407d805d008d052e107814a804300840b5884b049a21020b5c251049e20f20b3c1110d3503f60b580fc811301540444163870e0b920acc2c9011d030e13a834080ef0d9c1c381aa808301dc0ae825b008101be14f809d03d6082c037404184ae07d402081ea80df056414f82bb058607ac0f8820703ea0d7c0618011063201ba04ec29f013a07c20afc3410779056614a8209017a07a2051c29f0145055e0ab817f030a206a0abc7b303021ed20aac29f05010546105814f083607ac329835f063501d614c8075053208fa0a7c20703d609bc20c40d7858e035a0a5c20d0021051e1e68011003e0afc143413d800a0a3a09cc83506e21faa08ac1150f1d01c61b8876c80df01bc038806a81bf060406f4135801e015a099c76f06f61d82080c3710e5901c60b88070818f1284254405b812e01aa017c097005a00bc09b805b01fa073c06340ff829e05fc080401d803a))) (q (ReplayFast.packedGroup 5 0xc1258001037a003c00480350151003e0e081a3004208ac0574009809a092c00181110002003400781a30012065a007c24b00060444000800d037a1f7c1b9801d03c21f8404f87268007079c000824b001a06f401f8031000602a401981c103460084176817f024a04dc3954009802a003c17481bd00ee017403340058f8a004439240018046000403b81bd041607e4005803b008100060d38009003200040de8067007e001440181e7003a02a401a81a3038205fc0144005800a03e4088804303ce05fc0d14009801200041294019834e01dc000801901b2009a00cc00900ee00cc000830b04f20064120838b007a02f41214019801200cc0008279061606f403b81a303821354121803d06ce009400c80d703fa092445984dd006e008401c81e6807b069c0d1822f008a00f201bc00109aa090c01880a9034e00cc0e081a303e20a2401b807303cd01160898052807b00243fd8055001205943de403780121f6c3c880590ff900b60c0816701ca04a2015c2e703cd009e01381e6804b0d9c103823903d900260428009004900a6088818d020d005600a80a8803f007c0f34027804a08bc0198021034604ec0c681c0804b009409887ee804b06c41ba87ec803f060400f8181060603a436c4011802608ac3574009810a1bf2001c033001500060008007038500060048003006a00040428075035d000600480850002000c0048031006a0044023829f010a00b41a9834d06ae0b3444b40118012011414f8003006a00c404283cb050621ac15e80f705fa07ac18c806b00520df408d819102ae01842d280b28007000c00480850003013c00040038012000c0088353069a00dc11d82fd00a10046008800300120a7c013806b006e02c4015802506be0a0c43582bf05f900ae03a808500920144065809c80230024022829f010a004410681ef06be00f41b8837d005602b440c80df0f3d00460048003006e016c0088009010a06ba008c045053e0f2c15a82bd10d6033400881eb063202e40358081019e00a4025405b853e0214141804f879606ba016c02d010a011c0658051114a098c122402d813a18f40aa4027853e021402780a303de07ac1af812b10d5009614f808503e207bc139821506a20d2c30f82db004900260048003800600b2004c255038600b40138371001206d2013c079004e0a240e0806d03ce0bac0c0837100be21dc0a18858805b1bf40168057806a070c019837106ee02a40ae8754805b008400581c306e2068c02b811301aa215c42480130059015e005813d0e6e043c398402d800a0c1a001c23509aa000a015c37d0651009644b82f880330d9c11e82a503e1) (q (ReplayFast.packedGroup 2 0xddc00081a7000e001400b8008800b06f40008003001e00141bb8007001a0044018801f0f0900461bb801f0eb100160f3837700160014003802d005e1ce2002c3770009003e02b80028013048c0f3800d00120384390400983ce004c09180e101e6006c037813d00561b64253810d0e361c5c03180ee8007) (ReplayFast.packedGroup 0 0x6f4001800f0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14062 : (runProg 6 (evenMask 217) (s14062,get4 s14062 0) p14062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s14062 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R Z7618 u83 83) u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1821,Z3101,Z5259⟩,⟨Z531,(R (R Z2131 u73 73) u97 97),Z3397,Z6090⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z2347 u77 77),Z3762,(R Z6606 u116 116)⟩,⟨(R u21 Z1484 21),Z2645,Z5007,(R Z7162 u116 116)⟩⟩,⟨⟨⟨Z146,(R (R Z7720 u89 89) u116 116),Z146,Z146⟩,Z1899,Z3158,Z5303⟩,⟨Z634,(R u74 Z2172 74),Z3488,Z6287⟩,⟨Z1148,(R u48 Z2402 48),Z3869,(R (R Z6789 u77 77) u119 119)⟩,⟨(R u32 Z1533 32),Z2778,Z5072,Z7368⟩⟩,⟨⟨⟨Z263,(R (R Z7783 u116 116) u119 119),Z263,Z263⟩,Z1969,Z3236,Z5697⟩,⟨Z740,Z2229,Z3591,(R Z6374 u82 82)⟩,⟨Z1307,(R u48 Z2466 48),Z4756,(R Z6937 u77 77)⟩,⟨(R u32 Z1628 32),(R Z2892 u116 116),Z5145,(R (R (R Z7497 u82 82) u83 83) u119 119)⟩⟩,⟨⟨Z354,(R Z2024 u119 119),Z3323,(R Z5978 u83 83)⟩,⟨Z941,(R u112 Z2286 112),Z3670,(R Z6494 u89 89)⟩,⟨(R u32 Z1419 32),(R u113 Z2515 113),Z4923,(R Z7097 u83 83)⟩,⟨(R (R Z1735 u33 33) u50 50),Z2997,Z5211,(R (R Z7586 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7622 u83 83) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1846,Z3108,Z5263⟩,⟨(R (R Z560 u67 67) u73 73),Z2136,Z3434,(R Z6118 u83 83)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u48 Z2352 48),Z3829,Z6646⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R u113 Z2724 113),Z5059,(R Z7313 u82 82)⟩⟩,⟨⟨⟨Z185,Z7747,Z185,Z185⟩,Z1930,Z3179,Z5357⟩,⟨Z679,Z2183,Z3517,(R Z6314 u77 77)⟩,⟨Z1173,(R u48 Z2407 48),Z3873,(R (R Z6812 u83 83) u116 116)⟩,⟨(R u96 Z1557 96),Z2785,Z5097,(R (R Z7415 u77 77) u83 83)⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z7803 u116 116),(R u69 Z282 69),(R u69 Z282 69)⟩,Z1977,(R u48 (R u32 Z3274 32) 48),Z5733⟩,⟨Z777,Z2235,Z3616,(R (R Z6406 u83 83) u89 89)⟩,⟨Z1360,(R u112 Z2472 112),Z4770,(R Z6983 u89 89)⟩,⟨(R u32 Z1638 32),(R u113 Z2930 113),Z5160,(R (R Z7548 u82 82) u119 119)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2045 48),Z3328,Z6030⟩,⟨(R u51 Z954 51),Z2310,Z3701,(R Z6526 u89 89)⟩,⟨(R u32 Z1432 32),(R u113 Z2556 113),Z4940,(R (R Z7103 u83 83) u119 119)⟩,⟨(R Z1759 u97 97),(R u51 Z3019 51),Z5224,(R Z7595 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z7629 u83 83) u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1865 u116 116),(R (R Z3130 u53 53) u57 57),Z5267⟩,⟨(R Z588 u10 10),(R Z2159 u10 10),Z3446,(R Z6146 u116 116)⟩,⟨(R u21 Z1101 21),(R u48 Z2363 48),Z3854,(R Z6670 u116 116)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z2763,Z5064,(R Z7325 u83 83)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z7755 u116 116) u119 119),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1951,Z3184,Z5501⟩,⟨(R u74 Z715 74),Z2214,Z3525,(R (R Z6326 u77 77) u116 116)⟩,⟨(R u32 Z1221 32),(R u112 Z2432 112),Z3879,(R Z6857 u116 116)⟩,⟨(R u32 Z1575 32),(R u51 Z2805 51),Z5122,(R (R Z7422 u77 77) u83 83)⟩⟩,⟨⟨⟨Z309,(R Z7821 u116 116),Z309,Z309⟩,Z1996,(R u112 (R u96 Z3300 96) 112),Z5745⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2249 48),Z3620,(R Z6422 u83 83)⟩,⟨Z1376,(R u112 Z2477 112),Z4802,Z7006⟩,⟨(R u96 Z1646 96),Z2959,Z5183,(R (R (R Z7553 u82 82) u116 116) u119 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u112 Z2061 112),Z3339,(R Z6048 u82 82)⟩,⟨Z989,Z2315,Z3708,(R Z6554 u119 119)⟩,⟨(R u96 Z1451 96),(R u51 (R u49 Z2579 49) 51),Z4973,(R Z7139 u116 116)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3032,Z5242,(R Z7605 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z7699 u89 89) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1871,Z3154,Z5293⟩,⟨Z616,Z2167,Z3454,(R Z6270 u116 116)⟩,⟨(R (R Z1143 u82 82) u85 85),(R u112 Z2378 112),Z3863,(R Z6698 u119 119)⟩,⟨(R u32 Z1522 32),Z2774,Z5068,Z7355⟩⟩,⟨⟨⟨Z247,(R Z7765 u119 119),Z247,Z247⟩,Z1962,Z3210,Z5603⟩,⟨Z736,Z2223,Z3560,(R (R Z6350 u82 82) u83 83)⟩,⟨Z1255,(R u48 Z2457 48),Z3885,(R Z6880 u119 119)⟩,⟨(R u32 Z1580 32),Z2865,Z5139,(R (R (R Z7475 u77 77) u116 116) u119 119)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z7837 u116 116) u119 119),(R Z326 u5 5),(R Z326 u5 5)⟩,Z2010,Z3317,Z5954⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2269 112),Z3661,(R (R Z6436 u83 83) u119 119)⟩,⟨(R Z1409 u89 89),(R u112 Z2483 112),Z4910,(R Z7033 u119 119)⟩,⟨(R u96 Z1653 96),Z2988,Z5197,(R (R Z7578 u83 83) u89 89)⟩⟩,⟨⟨Z519,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3392,Z6066⟩,⟨Z1005,(R Z2343 u77 77),Z3758,(R Z6578 u116 116)⟩,⟨(R u21 Z1474 21),(R u51 (R u49 Z2589 49) 51),Z5001,(R Z7158 u116 116)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3051 u115 115),Z5254,(R (R Z7612 u83 83) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1822,(R Z3103 u116 116),Z5260⟩,⟨Z532,(R (R Z2133 u73 73) u97 97),Z3425,Z6098⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u48 Z2349 48),Z3763,Z6610⟩,⟨Z1485,Z2646,Z5043,(R Z7168 u119 119)⟩⟩,⟨⟨⟨Z152,(R Z7735 u116 116),Z152,Z152⟩,(R u69 Z1901 69),Z3163,Z5304⟩,⟨(R (R Z640 u5 5) u9 9),(R u74 Z2177 74),Z3491,(R (R Z6298 u77 77) u83 83)⟩,⟨(R u21 Z1160 21),(R u48 Z2403 48),Z3870,(R (R Z6800 u82 82) u116 116)⟩,⟨(R u32 Z1534 32),Z2780,Z5083,(R Z7377 u116 116)⟩⟩,⟨⟨⟨Z264,(R Z7784 u116 116),Z264,Z264⟩,Z1972,Z3260,Z5712⟩,⟨Z749,Z2230,Z3613,(R (R Z6378 u82 82) u116 116)⟩,⟨Z1316,(R u48 Z2467 48),Z4757,(R Z6950 u82 82)⟩,⟨(R u32 Z1632 32),(R u113 Z2921 113),Z5146,(R Z7534 u82 82)⟩⟩,⟨⟨Z377,Z2025,Z3325,Z5990⟩,⟨(R u51 Z943 51),Z2295,Z3675,(R Z6498 u89 89)⟩,⟨(R u32 Z1425 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z4926,(R Z7098 u83 83)⟩,⟨(R (R Z1736 u33 33) u50 50),Z2999,Z5213,(R Z7590 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7623 u83 83) u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1848,Z3109,Z5264⟩,⟨(R (R Z562 u67 67) u73 73),Z2138,Z3437,(R Z6126 u89 89)⟩,⟨Z1095,(R u48 Z2360 48),Z3830,(R (R Z6658 u116 116) u119 119)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z2731 u85 85) u119 119),Z5060,(R (R Z7314 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z7752,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1931,Z3180,Z5368⟩,⟨Z680,Z2189,Z3521,(R Z6318 u77 77)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u48 Z2411 48),Z3874,(R (R Z6814 u83 83) u119 119)⟩,⟨(R u96 Z1560 96),(R u51 Z2792 51),Z5100,(R (R Z7416 u77 77) u83 83)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7804 u116 116) u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1989,(R u48 (R u32 Z3280 32) 48),Z5738⟩,⟨(R u48 (R u32 Z787 32) 48),Z2238,Z3617,(R Z6410 u83 83)⟩,⟨Z1363,(R u112 Z2473 112),Z4773,(R Z6995 u116 116)⟩,⟨(R u32 Z1642 32),(R u113 Z2933 113),Z5167,(R Z7550 u82 82)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2048 48),Z3333,Z6038⟩,⟨(R u51 Z955 51),Z2312,Z3703,(R Z6530 u89 89)⟩,⟨(R u96 Z1444 96),(R u51 (R u49 Z2576 49) 51),Z4946,Z7130⟩,⟨(R (R Z1760 u66 66) u97 97),Z3026,Z5229,(R Z7596 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7632 u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1866,(R (R Z3131 u53 53) u57 57),Z5272⟩,⟨Z590,(R Z2162 u10 10),Z3447,Z6150⟩,⟨(R u21 Z1102 21),(R u48 Z2364 48),Z3859,Z6686⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z2764,Z5065,(R (R Z7326 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z7756 u116 116),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1955,Z3189,Z5524⟩,⟨(R Z721 u77 77),Z2217,Z3540,(R (R Z6334 u77 77) u119 119)⟩,⟨(R u96 Z1232 96),(R u112 Z2434 112),Z3880,(R Z6869 u116 116)⟩,⟨(R u32 Z1576 32),Z2807,Z5127,(R (R Z7435 u77 77) u89 89)⟩⟩,⟨⟨⟨Z318,(R Z7828 u119 119),Z318,Z318⟩,Z1997,(R u112 (R u96 Z3306 96) 112),Z5746⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2255 48),Z3632,(R (R Z6426 u83 83) u116 116)⟩,⟨Z1383,(R u112 Z2478 112),Z4814,(R Z7022 u116 116)⟩,⟨(R u96 Z1649 96),Z2978,Z5184,(R (R Z7554 u82 82) u116 116)⟩⟩,⟨⟨Z512,(R u112 Z2067 112),Z3384,(R Z6050 u83 83)⟩,⟨Z992,Z2327,Z3715,Z6558⟩,⟨(R u96 Z1452 96),(R u51 (R u49 Z2586 49) 51),Z4996,(R Z7141 u119 119)⟩,⟨Z1765,Z3035,Z5247,(R (R Z7606 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z7704 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3155,Z5298⟩,⟨Z621,(R u74 Z2169 74),Z3455,(R Z6272 u116 116)⟩,⟨(R (R Z1144 u82 82) u85 85),(R u112 Z2385 112),Z3864,(R Z6699 u119 119)⟩,⟨(R u32 Z1523 32),Z2775,Z5069,(R Z7358 u119 119)⟩⟩,⟨⟨⟨Z260,Z7768,Z260,Z260⟩,Z1963,Z3233,Z5658⟩,⟨Z737,Z2226,Z3561,(R Z6362 u82 82)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2458 48),Z3886,(R Z6887 u82 82)⟩,⟨(R u32 Z1581 32),Z2866,Z5141,(R (R Z7476 u77 77) u116 116)⟩⟩,⟨⟨⟨(R u69 Z328 69),(R (R Z7838 u116 116) u119 119),(R u69 Z328 69),(R u69 Z328 69)⟩,Z2014,Z3319,Z5958⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2273 112),Z3665,(R Z6438 u83 83)⟩,⟨(R (R Z1410 u83 83) u89 89),(R u112 Z2485 112),Z4912,Z7061⟩,⟨(R u96 Z1655 96),Z2989,Z5202,(R (R Z7581 u83 83) u89 89)⟩⟩,⟨⟨Z522,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3393,Z6070⟩,⟨(R (R Z1036 u82 82) u83 83),(R Z2344 u77 77),Z3759,(R Z6586 u119 119)⟩,⟨Z1476,(R u51 (R u49 Z2590 49) 51),Z5003,(R (R Z7159 u116 116) u119 119)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3075,Z5255,(R Z7613 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7620 u83 83) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1834,(R Z3104 u116 116),Z5261⟩,⟨(R Z538 u9 9),(R (R Z2134 u73 73) u97 97),Z3427,(R Z6110 u77 77)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u48 Z2350 48),Z3764,Z6618⟩,⟨(R u21 Z1486 21),(R u113 Z2712 113),Z5046,(R Z7169 u119 119)⟩⟩,⟨⟨⟨Z158,Z7739,Z158,Z158⟩,Z1924,Z3165,Z5305⟩,⟨(R (R Z643 u5 5) u9 9),(R u74 Z2180 74),Z3495,(R (R Z6306 u77 77) u89 89)⟩,⟨(R u21 Z1161 21),(R u48 Z2404 48),Z3871,(R (R Z6802 u82 82) u119 119)⟩,⟨(R u32 Z1535 32),Z2781,Z5091,(R Z7379 u119 119)⟩⟩,⟨⟨⟨Z265,(R Z7792 u119 119),Z265,Z265⟩,Z1974,(R Z3261 u119 119),Z5720⟩,⟨(R Z772 u77 77),Z2231,Z3614,(R Z6394 u82 82)⟩,⟨(R Z1330 u10 10),(R u48 Z2468 48),Z4763,(R (R Z6965 u83 83) u116 116)⟩,⟨(R u32 Z1633 32),(R u113 Z2924 113),Z5147,(R (R Z7542 u82 82) u119 119)⟩⟩,⟨⟨Z378,(R Z2027 u119 119),Z3326,Z5994⟩,⟨(R u51 Z945 51),Z2304,Z3679,(R Z6502 u89 89)⟩,⟨(R u32 Z1426 32),(R u113 Z2553 113),Z4932,(R Z7100 u83 83)⟩,⟨(R (R Z1737 u33 33) u50 50),(R u51 Z3004 51),Z5217,(R (R Z7591 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7627 u83 83) u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1857,Z3115,Z5265⟩,⟨(R Z563 u67 67),Z2141,Z3439,Z6130⟩,⟨(R u21 Z1096 21),(R u48 Z2361 48),Z3831,(R (R Z6660 u116 116) u119 119)⟩,⟨(R (R Z1515 u77 77) u89 89),Z2734,Z5062,(R Z7319 u82 82)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z7753,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1943,Z3181,Z5455⟩,⟨Z695,Z2204,Z3522,(R Z6322 u77 77)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u112 Z2428 112),Z3875,(R Z6842 u116 116)⟩,⟨(R u32 Z1573 32),Z2795,Z5104,(R (R (R Z7417 u77 77) u83 83) u116 116)⟩⟩,⟨⟨⟨Z300,(R Z7805 u116 116),Z300,Z300⟩,Z1990,(R u48 (R u32 Z3283 32) 48),Z5743⟩,⟨(R u48 (R u32 Z793 32) 48),Z2240,Z3618,(R Z6414 u83 83)⟩,⟨Z1374,(R u112 Z2474 112),Z4775,(R Z7003 u116 116)⟩,⟨(R u96 Z1643 96),(R u113 Z2936 113),Z5173,(R Z7551 u82 82)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2050 48),Z3335,(R Z6042 u77 77)⟩,⟨(R u51 Z956 51),Z2313,Z3704,(R Z6546 u116 116)⟩,⟨(R u96 Z1446 96),(R u51 (R u49 Z2577 49) 51),Z4955,(R Z7131 u116 116)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3029,Z5230,(R (R Z7599 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z7690 u89 89),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1869 u116 116),Z3132,Z5280⟩,⟨(R Z591 u10 10),Z2164,Z3449,(R Z6154 u119 119)⟩,⟨(R u21 Z1105 21),(R u112 Z2375 112),Z3860,(R Z6694 u119 119)⟩,⟨(R u32 Z1520 32),Z2769,Z5066,(R (R Z7328 u83 83) u119 119)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z7758 u116 116),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1956,Z3207,Z5526⟩,⟨Z724,Z2218,Z3557,(R Z6338 u77 77)⟩,⟨(R u96 Z1242 96),(R u112 Z2436 112),Z3881,(R (R Z6870 u116 116) u119 119)⟩,⟨(R u32 Z1578 32),Z2841,Z5133,(R Z7460 u77 77)⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z7834 u116 116),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1999,(R u112 (R u96 Z3309 96) 112),Z5879⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2260 48),Z3639,(R (R Z6428 u83 83) u116 116)⟩,⟨(R (R Z1407 u83 83) u89 89),(R u112 Z2480 112),Z4854,(R (R Z7023 u116 116) u119 119)⟩,⟨(R u96 Z1650 96),Z2984,Z5185,(R (R Z7555 u82 82) u116 116)⟩⟩,⟨⟨Z517,(R u112 Z2073 112),Z3385,(R Z6058 u89 89)⟩,⟨Z993,Z2333,Z3716,Z6566⟩,⟨(R u96 Z1457 96),(R u51 (R u49 Z2587 49) 51),Z4998,(R Z7146 u116 116)⟩,⟨Z1796,Z3037,Z5249,(R (R Z7608 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7718 u89 89) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3156,Z5299⟩,⟨Z622,Z2170,Z3456,Z6274⟩,⟨(R Z1145 u85 85),(R u112 Z2386 112),Z3866,(R Z6725 u116 116)⟩,⟨(R u32 Z1531 32),Z2776,Z5070,Z7360⟩⟩,⟨⟨⟨Z261,(R Z7770 u116 116),Z261,Z261⟩,Z1967,Z3234,Z5694⟩,⟨Z738,Z2227,Z3564,(R Z6366 u82 82)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2461 48),Z4742,Z6896⟩,⟨(R u32 Z1582 32),(R (R Z2888 u116 116) u119 119),Z5143,(R (R Z7494 u82 82) u83 83)⟩⟩,⟨⟨⟨(R u69 Z341 69),(R (R Z7839 u116 116) u119 119),(R u69 Z341 69),(R u69 Z341 69)⟩,Z2016,Z3321,(R Z5970 u77 77)⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2275 112),Z3666,(R Z6442 u83 83)⟩,⟨(R (R Z1412 u83 83) u89 89),(R u112 Z2487 112),Z4916,(R Z7088 u82 82)⟩,⟨(R u96 Z1658 96),Z2990,Z5203,(R (R (R Z7582 u83 83) u89 89) u116 116)⟩⟩,⟨⟨Z529,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3394,(R Z6078 u116 116)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z2345 u77 77),Z3760,Z6594⟩,⟨(R u21 Z1480 21),(R u51 (R u49 Z2591 49) 51),Z5005,(R Z7160 u116 116)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3077,Z5257,(R (R Z7614 u83 83) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7621 u83 83) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1845,Z3105,Z5262⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z2135 u73 73) u97 97),Z3433,(R Z6114 u82 82)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u48 Z2351 48),Z3823,(R Z6630 u116 116)⟩,⟨Z1489,(R u113 Z2713 113),Z5058,(R (R Z7307 u82 82) u83 83)⟩⟩,⟨⟨⟨Z159,Z7741,Z159,Z159⟩,Z1925,Z3175,Z5306⟩,⟨(R (R Z644 u5 5) u9 9),(R u74 Z2182 74),Z3505,(R Z6310 u77 77)⟩,⟨(R u21 Z1164 21),(R u48 Z2405 48),Z3872,(R (R Z6807 u83 83) u89 89)⟩,⟨(R u96 Z1556 96),Z2783,Z5093,(R (R Z7384 u116 116) u119 119)⟩⟩,⟨⟨⟨Z267,(R Z7793 u119 119),Z267,Z267⟩,Z1976,(R Z3262 u119 119),Z5727⟩,⟨(R Z774 u77 77),Z2232,Z3615,(R Z6398 u82 82)⟩,⟨(R (R Z1355 u82 82) u89 89),(R u48 Z2471 48),Z4769,(R (R Z6967 u83 83) u119 119)⟩,⟨(R u32 Z1636 32),(R u113 Z2927 113),Z5152,(R (R Z7546 u82 82) u116 116)⟩⟩,⟨⟨Z379,(R Z2028 u119 119),Z3327,(R Z6006 u116 116)⟩,⟨(R u51 Z946 51),Z2308,Z3684,(R (R Z6510 u89 89) u116 116)⟩,⟨(R u32 Z1430 32),(R u113 Z2554 113),Z4933,(R (R Z7101 u83 83) u116 116)⟩,⟨Z1749,Z3005,Z5223,(R (R Z7593 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7628 u83 83) u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1859,Z3121,Z5266⟩,⟨(R (R Z564 u67 67) u73 73),Z2144,Z3445,Z6142⟩,⟨(R u21 Z1098 21),(R u48 Z2362 48),Z3832,(R Z6666 u116 116)⟩,⟨(R (R Z1516 u77 77) u85 85),Z2749,Z5063,(R Z7322 u83 83)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7754 u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1948,Z3182,Z5459⟩,⟨(R Z697 u10 10),Z2205,Z3524,(R Z6324 u77 77)⟩,⟨(R u32 Z1215 32),(R u112 Z2429 112),Z3878,(R Z6850 u116 116)⟩,⟨(R u32 Z1574 32),Z2796,Z5110,(R (R (R Z7419 u77 77) u83 83) u119 119)⟩⟩,⟨⟨⟨Z308,(R (R Z7819 u116 116) u119 119),Z308,Z308⟩,Z1993,(R u48 (R u32 Z3284 32) 48),Z5744⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2243 48),Z3619,(R Z6418 u83 83)⟩,⟨Z1375,(R u112 Z2476 112),Z4779,Z7004⟩,⟨(R u96 Z1644 96),Z2946,Z5178,(R (R Z7552 u82 82) u116 116)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u112 Z2058 112),Z3337,(R Z6046 u82 82)⟩,⟨(R Z957 u17 17),Z2314,Z3706,Z6550⟩,⟨(R u96 Z1450 96),(R u51 (R u49 Z2578 49) 51),Z4957,Z7135⟩,⟨(R (R Z1762 u66 66) u97 97),Z3031,Z5236,(R (R Z7601 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z7693 u89 89) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1870 u116 116),Z3133,Z5287⟩,⟨(R u74 Z593 74),(R u74 Z2166 74),Z3452,Z6254⟩,⟨(R (R Z1142 u82 82) u85 85),(R u112 Z2376 112),Z3861,(R Z6697 u119 119)⟩,⟨(R u32 Z1521 32),Z2771,Z5067,(R Z7331 u83 83)⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u77 77) u85 85),(R Z7764 u119 119),(R (R (R u69 Z244 69) u77 77) u85 85),(R (R (R u69 Z244 69) u77 77) u85 85)⟩,Z1960,Z3208,Z5537⟩,⟨Z735,Z2219,Z3559,(R Z6346 u77 77)⟩,⟨(R u96 Z1244 96),(R u48 Z2456 48),Z3882,(R Z6873 u116 116)⟩,⟨(R u32 Z1579 32),Z2864,Z5138,(R (R Z7474 u77 77) u116 116)⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z7836 u116 116),(R Z323 u5 5),(R Z323 u5 5)⟩,Z2004,(R u112 (R u96 Z3310 96) 112),Z5951⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2261 48),Z3641,(R (R Z6434 u83 83) u119 119)⟩,⟨(R (R Z1408 u83 83) u89 89),(R u112 Z2481 112),Z4904,(R Z7024 u116 116)⟩,⟨(R u96 Z1652 96),Z2985,Z5186,(R (R Z7562 u82 82) u119 119)⟩⟩,⟨⟨Z518,(R u112 Z2074 112),Z3388,Z6062⟩,⟨Z999,Z2338,Z3756,Z6574⟩,⟨Z1466,(R u51 (R u49 Z2588 49) 51),Z4999,Z7157⟩,⟨(R (R Z1812 u97 97) u115 115),Z3044,Z5253,(R Z7611 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z7719 u89 89) u116 116) u119 119),Z141,Z141⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3157,Z5302⟩,⟨Z628,(R u74 Z2171 74),Z3465,(R Z6278 u119 119)⟩,⟨(R (R Z1146 u82 82) u85 85),(R u112 Z2389 112),Z3868,(R Z6744 u119 119)⟩,⟨(R u32 Z1532 32),Z2777,Z5071,(R Z7364 u116 116)⟩⟩,⟨⟨⟨Z262,(R Z7782 u116 116),Z262,Z262⟩,Z1968,Z3235,Z5695⟩,⟨Z739,Z2228,Z3572,(R Z6370 u82 82)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 Z2462 48),Z4751,Z6923⟩,⟨(R u96 Z1604 96),(R (R Z2891 u116 116) u119 119),Z5144,(R (R (R Z7495 u82 82) u83 83) u116 116)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7851 u119 119),(R Z351 u67 67),(R Z351 u67 67)⟩,Z2021,Z3322,(R Z5974 u82 82)⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2279 112),Z3668,(R Z6446 u83 83)⟩,⟨(R u32 Z1414 32),(R u113 Z2508 113),Z4921,(R Z7090 u82 82)⟩,⟨Z1730,Z2991,Z5208,(R (R (R Z7584 u83 83) u89 89) u119 119)⟩⟩,⟨⟨Z530,Z2110,Z3395,(R Z6086 u119 119)⟩,⟨(R (R Z1040 u83 83) u116 116),(R Z2346 u77 77),Z3761,Z6602⟩,⟨(R u21 Z1483 21),(R u51 Z2633 51),Z5006,(R Z7161 u116 116)⟩,⟨Z1818,Z3078,Z5258,(R Z7617 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14062 ok14062)
