import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30136 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 918841536836894748) (lf 1062939682348564516) (lf 1138823)) (node (lf 7583703085) (lf 6715398552731947221016) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 725156514947497992) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 1044912086343532556) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 43433863667727) (lf 963864889196724268) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 12416622761) (lf 954848891365916700) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356763) (lf 10805788714) (lf 138003676356763) (lf 138003676356763)) (node (lf 3490077) (lf 1107970180258906126) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281669775372) (lf 109964250038344) (lf 945866985576153156) (lf 1279055281669775372)) (node (lf 1548449) (lf 954855488435683368) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 9933225992) (lf 16577798375) (lf 16577798375)) (node (lf 3244363) (lf 135250266194038) (lf 3244363) (lf 3244363))) (node (node (lf 128104984289445) (lf 7379472327789397770256) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 9298239972726016966702) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521123394619293742) (lf 9224263824355973709832) (lf 13503521123394619293742) (lf 13503521123394619293742)) (node (lf 3539325) (lf 107763145932836) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1188989886728962057) (lf 878304192522305566) (lf 129752707727402) (lf 1188989886728962057)) (node (lf 450613) (lf 7822320290746845429784) (lf 450613) (lf 450613)) (node (lf 134704470204565) (lf 81373256753164) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067180221) (lf 945864782794768396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7600842271574514024582) (lf 981880387217866798) (lf 9224480012531250675748) (lf 7600842271574514024582)) (node (lf 1548349) (lf 927828393113272350) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 107756703236129) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 882783596853936142) (lf 3309863) (lf 3309863))) (node (node (lf 105014032031887) (lf 113260637438030) (lf 1108000970342580294) (lf 105014032031887)) (node (lf 954875284611965122) (lf 7527091331768779194412) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16175145161) (lf 9127149576) (lf 16175145161) (lf 16175145161)) (node (lf 3375457) (lf 107762072191018) (lf 3375457) (lf 3375457))) (node (node (lf 1417261) (lf 7527082309176361648144) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 918833288486420532) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 666610819571761164) (lf 2007157) (lf 2007157)) (node (lf 819744752043212816) (lf 16509747238) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 9597722763) (lf 878300894658461736) (lf 1126008768829538374) (lf 9597722763)) (node (lf 134702591025317) (lf 711654511487467548) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 882783600947789838) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 84672328613902) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 1135006073083625524) (lf 891820483057057834) (lf 117108525703317)) (node (lf 12685058205) (lf 7822203205952626606120) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 891820483057057825) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 9224281842053018107918) (lf 3391797) (lf 3391797))) (node (node (lf 1319057) (lf 131952335110256) (lf 9224471026222716846154) (lf 1319057)) (node (lf 8486466154191170060422) (lf 918828890439909420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1062934183582466056) (lf 16846266603) (lf 16846266603)) (node (lf 3309929) (lf 1098987170662613062) (lf 3309929) (lf 3309929))) (node (node (lf 130304007577741) (lf 7822347307946563190800) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 9298122883533751631926) (lf 44535523139599) (lf 44535523139599)) (node (lf 113039213249465437307715638) (lf 9395552268) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (node (lf 734173610880778264) (lf 135253084520516) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 112709673787531) (lf 1135014319756378152) (lf 1126035157108605046) (lf 112709673787531)) (node (lf 11437512784544570728486) (lf 7527082315773431414812) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384921) (lf 1318950) (lf 14564384921) (lf 14564384921)) (node (lf 3375377) (lf 108861181181966) (lf 3375377) (lf 3375377))) (node (node (lf 828750302635262088) (lf 900827140340645946) (lf 1098989367538040874) (lf 828750302635262088)) (node (lf 8523341855) (lf 7527172394363048755240) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 630578717441228808) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 13557203018) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912193109426215) (lf 6198808649475800924176) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 128107668906183) (lf 7600878309163263246382) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 1107960283042988040) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309941) (lf 1126029659147812972) (lf 3309941) (lf 3309941))) (node (node (lf 4228243499) (lf 6641584554839210524696) (lf 4228243499) (lf 4228243499)) (node (lf 122059683872910) (lf 8043735291414593568844) (lf 122059683872910) (lf 122059683872910)) (node (lf 135256306679992) (lf 115459056828428) (lf 135256306679992) (lf 135256306679992)) (node (lf 954870333587488792) (lf 16376283252) (lf 954870333587488792) (lf 954870333587488792))))) (node (node (node (node (lf 1597579) (lf 954870333855924252) (lf 10335109158) (lf 1597579)) (node (lf 11879702701) (lf 7822203197156533583896) (lf 11879702701) (lf 11879702701)) (node (lf 1531287651155116117) (lf 738665114336788488) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 138555311210682) (lf 1125976880844161036) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 113809185431687) (lf 1135001675037114412) (lf 8560181053094384680996) (lf 113809185431687)) (node (lf 1515689) (lf 7895963155152276619294) (lf 1515689) (lf 1515689)) (node (lf 138003407790235) (lf 129753177866348) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440927) (lf 7305649321597894688782) (lf 3440927) (lf 3440927))) (node (node (lf 86322065875085) (lf 963882481382768716) (lf 1044950575425060932) (lf 86322065875085)) (node (lf 855787295642878112) (lf 1080956278002286632) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1908841) (lf 81372987605000) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 882795696850763812) (lf 3457357) (lf 3457357))) (node (node (lf 128104984289417) (lf 7895981161854204739600) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 7527091336166825705524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111225898279994892218925104) (lf 9002920909869565952008) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3441023) (lf 127554355527716) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92919001325703) (lf 954852741804097566) (lf 891820488694218820) (lf 92919001325703)) (node (lf 942133) (lf 918817895323631640) (lf 942133) (lf 942133)) (node (lf 1098997070629994644) (lf 88520081588236) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139105000063164) (lf 945866981818056716) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 82209907429036952849072136) (lf 95668451393582) (lf 129749620178982) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 1134993975972691998) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 127550328455201) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 1062927584633110542) (lf 3522857) (lf 3522857))) (node (node (lf 855771900802187406) (lf 1080980469741125716) (lf 9224471024023693590598) (lf 855771900802187406)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 14093975560) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 127553281785898) (lf 3490145) (lf 3490145))) (node (node (lf 33538124898341) (lf 7379517363785671557136) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 981883683269722164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549813) (lf 639588115450806284) (lf 16980549813) (lf 16980549813)) (node (lf 918823943845543952) (lf 13556596778) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 13624270987) (lf 878304193193394216) (lf 134154512711796) (lf 13624270987)) (node (lf 134702859460757) (lf 7600815248872875294748) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568621101254) (lf 1044923633766301710) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3482023) (lf 891794099609845774) (lf 3482023) (lf 3482023))) (node (node (lf 116558702772373) (lf 900827140072210486) (lf 1062957271447273514) (lf 116558702772373)) (node (lf 16980091037) (lf 6715425583125804515368) (lf 16980091037) (lf 16980091037)) (node (lf 761945) (lf 1044942874347372612) (lf 761945) (lf 761945)) (node (lf 3506487) (lf 1108000966584483854) (lf 3506487) (lf 3506487))) (node (node (lf 160531650773029) (lf 6198790635077291409424) (lf 1126027464285306984) (lf 160531650773029)) (node (lf 57729259987013) (lf 8043735273822407524396) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 738665108498317320) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211631) (lf 1062960572666839114) (lf 3211631) (lf 3211631))) (node (node (lf 130304812884109) (lf 9298239956233342550032) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 8855355991966666555450) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805122822326) (lf 111060070252556) (lf 135805122822326) (lf 135805122822326)) (node (lf 783715955561054232) (lf 129755660517446) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 112710479126669) (lf 810742501865848876) (lf 115459727081508) (lf 112710479126669)) (node (lf 135252682408119) (lf 9297996768450533867548) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777865) (lf 13154656324) (lf 1777865) (lf 1777865)) (node (lf 3490065) (lf 129751902421006) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161560200) (lf 963872585778118714) (lf 134154512400426) (lf 7969822190145161560200)) (node (lf 12819292335) (lf 900812292907139112) (lf 12819292335) (lf 12819292335)) (node (lf 128658297077922) (lf 9076428662987640897544) (lf 128658297077922) (lf 128658297077922)) (node (lf 3293509) (lf 16375775348) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 702640715162943504) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 7822320302841473335342) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127393965) (lf 909801896485928968) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277175) (lf 1261606) (lf 3277175) (lf 3277175))) (node (node (lf 104465417232526) (lf 7600815246673852039192) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 981896877409255500) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 1107970180124688396) (lf 2056315) (lf 2056315)) (node (lf 1135014318682636312) (lf 135255500439656) (lf 1135014318682636312) (lf 1135014318682636312))))) (node (node (node (node (lf 13355835527) (lf 89620667678748) (lf 127553684439078) (lf 13355835527)) (node (lf 11879686313) (lf 7379508360984463310872) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 882780302412906504) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732084845) (lf 1062926485121482764) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 113810124955783) (lf 900815593925050414) (lf 1044950573277577252) (lf 113810124955783)) (node (lf 11585104751533025091626) (lf 7379481342685233922078) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1126021967331803290) (lf 90162503909409) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178789) (lf 9002749776382260445198) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 1135019269370642508) (lf 9224471022924181962820) (lf 6936696433977169445004)) (node (lf 1728707) (lf 7527055302971760164908) (lf 1728707) (lf 1728707)) (node (lf 13282160193960348811304) (lf 115458654142472) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424597) (lf 1062939681945911332) (lf 3424597) (lf 3424597))) (node (node (lf 1044936279962452104) (lf 7379481334988652527632) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 7527109350565335220276) (lf 1679437) (lf 1679437)) (node (lf 16175136944) (lf 1062964969908043784) (lf 16175136944) (lf 16175136944)) (node (lf 878285499884830736) (lf 344102) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 110511187435657) (lf 1134996726899245086) (lf 1098986071553638468) (lf 110511187435657)) (node (lf 942139) (lf 954846692342661144) (lf 942139) (lf 942139)) (node (lf 1540295950055702615) (lf 10805690382) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 8523800639) (lf 1062964970176479244) (lf 8523800639) (lf 8523800639))) (node (node (lf 97316511015049) (lf 900827139937992756) (lf 1044942872669356070) (lf 97316511015049)) (node (lf 4094009373) (lf 7527046293573482151976) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 108862456250410) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 8707745986390446866446) (lf 3309867) (lf 3309867))) (node (node (lf 999903581619609742) (lf 981902377450422358) (lf 1108000970611015754) (lf 999903581619609742)) (node (lf 1468229559387750471) (lf 7822320301741961707564) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7315742795) (lf 135249057988616) (lf 7315742795) (lf 7315742795)) (node (lf 3195235) (lf 891820488291565636) (lf 3195235) (lf 3195235))) (node (node (lf 59926403964941) (lf 7527172381168909221904) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 900819989488533558) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 8559928838321111941132) (lf 2023543) (lf 2023543)) (node (lf 954870333050617872) (lf 16375513130) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 24740957921293) (lf 918841537642201128) (lf 1099005862762938472) (lf 24740957921293)) (node (lf 1098981675520925844) (lf 756690507761254428) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5973401673) (lf 9933168678) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 1062930885450235918) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 954863187500105782) (lf 909835981346619434) (lf 1253401)) (node (lf 4228341807) (lf 7896017203845363302440) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 135254024134774) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 9224470993237368012814) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 6715299469142098378768) (lf 1108019662845558900) (lf 99517413531813)) (node (lf 57730333745221) (lf 963864886713696300) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309935) (lf 129756466151532) (lf 3309935) (lf 3309935))) (node (node (lf 1062952877965025420) (lf 702645113209454616) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100948774286038799349235726) (lf 918844283602698312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577798361) (lf 134149814779916) (lf 16577798361) (lf 16577798361)) (node (lf 878301993096364056) (lf 14094516298) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 918820095555379338) (lf 900814494413422636) (lf 1125990074983694372) (lf 918820095555379338)) (node (lf 3825655849) (lf 7896125283639350624284) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978123) (lf 13557309514) (lf 67626206978123) (lf 67626206978123)) (node (lf 3424537) (lf 738675010813853710) (lf 3424537) (lf 3424537))) (node (node (lf 120409073885339) (lf 102265521160250) (lf 1108013059601661994) (lf 120409073885339)) (node (lf 401441) (lf 8043699242826365239336) (lf 401441) (lf 401441)) (node (lf 7047274567) (lf 639585916427550728) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 10335977510) (lf 3227975) (lf 3227975))) (node (node (lf 31338833174537) (lf 7379454313390888255504) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 7896125293534955274286) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135037413930401964) (lf 1125974681820938248) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3244411) (lf 13557252170) (lf 3244411) (lf 3244411))) (node (node (lf 12752117902) (lf 756688308737998872) (lf 12752117902) (lf 12752117902)) (node (lf 5436448785) (lf 1135020364251758670) (lf 5436448785) (lf 5436448785)) (node (lf 69827243696219) (lf 8560027917512914272268) (lf 69827243696219) (lf 69827243696219)) (node (lf 774708756574732316) (lf 137455329034356) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 40133852274697) (lf 783715955963707422) (lf 107762474844202) (lf 40133852274697)) (node (lf 16174686377) (lf 7527091320773662916632) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319253) (lf 1044923633363648520) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672121417788) (lf 945863683283124236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600770206283894702214) (lf 927837191689322542) (lf 8707908128071660404772) (lf 7600770206283894702214)) (node (lf 137451705696443) (lf 7600959365160463040542) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 882795691481792545) (lf 6241869853) (lf 6241869853)) (node (lf 3326245) (lf 909805195020779534) (lf 3326245) (lf 3326245))) (node (node (lf 846764701413179532) (lf 963883580894396494) (lf 9224281872839343685702) (lf 846764701413179532)) (node (lf 178125984563269) (lf 6862999537914772619308) (lf 178125984563269) (lf 178125984563269)) (node (lf 132506789404841) (lf 1125981279830884360) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 108861583835174) (lf 3359067) (lf 3359067))) (node (node (lf 10994736881380318609451) (lf 9297942718657935556624) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551710789) (lf 7896107282434980642868) (lf 59928551710789) (lf 59928551710789)) (node (lf 958579) (lf 9076842994153359736840) (lf 958579) (lf 958579)) (node (lf 878294295977984016) (lf 1720358) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 900803498022609030) (lf 878296496611885096) (lf 1044943975536721990) (lf 900803498022609030)) (node (lf 4094074917) (lf 1134990677437808664) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415303) (lf 88520215805966) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056881) (lf 8707908114877520871436) (lf 1056881) (lf 1056881))) (node (node (lf 792721505079378060) (lf 954862087988478004) (lf 1107996566926999590) (lf 792721505079378060)) (node (lf 12685107373) (lf 6715398561528040243240) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 129753177489450) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 9076689875064563744782) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 117658683949142) (lf 9003074068540780544074) (lf 270353)) (node (lf 127008023109831) (lf 7822338316140471222316) (lf 127008023109831) (lf 127008023109831)) (node (lf 876587) (lf 882790198487318536) (lf 876587) (lf 876587)) (node (lf 3342691) (lf 909835986312708166) (lf 3342691) (lf 3342691))) (node (node (lf 90673421238059478307651596) (lf 8855337954478412857360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129756131049612) (lf 9298086854736732602422) (lf 129756131049612) (lf 129756131049612)) (node (lf 69826975162455) (lf 738671712144752652) (lf 69826975162455) (lf 69826975162455)) (node (lf 1134996725959720976) (lf 111063828348996) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 1207006483456327693) (lf 963862690173468712) (lf 1108015261040951404) (lf 1207006483456327693)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 135249863385206) (lf 5973286937) (lf 5973286937)) (node (lf 3293453) (lf 90169483231246) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028833030774792) (lf 1135007172595253302) (lf 1126008766681628714) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 7822239234749645635624) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 666609719791681544) (lf 942187) (lf 942187)) (node (lf 3473729) (lf 1212454) (lf 3473729) (lf 3473729))) (node (node (lf 98967590576290) (lf 7600743184681767469072) (lf 9076897092324469669996) (lf 98967590576290)) (node (lf 99135754527527676485877768) (lf 7896017207143898185774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314407980) (lf 891787497707978760) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3482023) (lf 1099005862360285288) (lf 3482023) (lf 3482023))) (node (node (lf 3288719403) (lf 8855148807692109463576) (lf 3288719403) (lf 3288719403)) (node (lf 122609439662223) (lf 9298122893429356281928) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443580601) (lf 84671790891020) (lf 16443580601) (lf 16443580601)) (node (lf 900827138058944536) (lf 135253487173706) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 1171471) (lf 927836092177694764) (lf 1044925280483098660) (lf 1171471)) (node (lf 3825541145) (lf 9298086840443081441308) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356819) (lf 16509747233) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375389) (lf 891797398144729102) (lf 3375389) (lf 3375389))) (node (node (lf 981886983952629915) (lf 981894680869027912) (lf 1108019656671526954) (lf 981886983952629915)) (node (lf 1564849) (lf 9298086847040151207976) (lf 1564849) (lf 1564849)) (node (lf 843815) (lf 945833996200296456) (lf 843815) (lf 843815)) (node (lf 3490121) (lf 14094123156) (lf 3490121) (lf 3490121))) (node (node (lf 89462576903014139050622984) (lf 7895963147455695224848) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 7896161322331974303790) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523751471) (lf 9002893888271801679880) (lf 8523751471) (lf 8523751471)) (node (lf 3416479) (lf 16510042230) (lf 3416479) (lf 3416479))) (node (node (lf 3288719377) (lf 7822194189957278826520) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739748034) (lf 1080980467258097748) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 114248139091603013227069498) (lf 882782497342275596) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (node (lf 819744752848519196) (lf 882795697253416996) (lf 819744752848519196) (lf 819744752848519196)))))) (node (node (node (node (node (lf 1335431) (lf 927831143905607708) (lf 1098968479367594020) (lf 1335431)) (node (lf 3288670225) (lf 7379481339386699038744) (lf 3288670225) (lf 3288670225)) (node (lf 64327403610181) (lf 725157614459142152) (lf 64327403610181) (lf 64327403610181)) (node (lf 138004481663163) (lf 1062926485121449996) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1216014783430770703) (lf 963877534184423468) (lf 8707745998485074772004) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 107762945310788) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 738668406764765198) (lf 3522845) (lf 3522845))) (node (node (lf 1279072875734892573) (lf 927853684363739212) (lf 9002920942854914785348) (lf 1279072875734892573)) (node (lf 1515697) (lf 8855401018067335692328) (lf 1515697) (lf 1515697)) (node (lf 15638257863) (lf 84672328564744) (lf 15638257863) (lf 15638257863)) (node (lf 3293515) (lf 137449289449594) (lf 3293515) (lf 3293515))) (node (node (lf 101716168319113) (lf 7527046280379342618640) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314784459) (lf 1080959576537169966) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584173789402480686) (lf 945866981549621256) (lf 13503584173789402480686) (lf 13503584173789402480686)) (node (lf 3359103) (lf 108862657576996) (lf 3359103) (lf 3359103)))) (node (node (node (lf 84122371432583) (lf 900827138461597726) (lf 134150754304042) (lf 84122371432583)) (node (lf 7717969973) (lf 7896107267041817853976) (lf 7717969973) (lf 7717969973)) (node (lf 1098997070630109380) (lf 10805673996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104664527037) (lf 8707754992490189996044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 107756703268902) (lf 1187857)) (node (lf 4094124085) (lf 7896161313535881281566) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 107762944606246) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 891790796242894862) (lf 3326247) (lf 3326247))) (node (node (lf 122606218076303) (lf 963886879429279828) (lf 1126015368852095046) (lf 122606218076303)) (node (lf 112163609419970) (lf 7822239236948668891180) (lf 112163609419970) (lf 112163609419970)) (node (lf 16175145129) (lf 107761266884616) (lf 16175145129) (lf 16175145129)) (node (lf 3408225) (lf 108861583835178) (lf 3408225) (lf 3408225))) (node (node (lf 26941055131685) (lf 7822230214356251344912) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 927840487741177908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675403390463148084) (lf 78074720927756) (lf 1675403390463148084) (lf 1675403390463148084)) (node (lf 837759150552727568) (lf 16778215462) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 10403029131) (lf 819747502097350696) (lf 1126010967852793930) (lf 10403029131)) (node (lf 134702591025301) (lf 6715371533333206204444) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 891801246435426318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 81373390225422) (lf 3350935) (lf 3350935))) (node (node (lf 117110136316053) (lf 98966986276916) (lf 909834881834975274) (lf 117110136316053)) (node (lf 16980091061) (lf 7895990182247599030312) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 891820487016497220) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 1044950571801182222) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 138549404876924) (lf 1062977069502005352) (lf 1351843)) (node (lf 8486466157489704943750) (lf 7822347323339725979692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1107970179856252936) (lf 15906726091) (lf 15906726091)) (node (lf 3342697) (lf 1107994369917370438) (lf 3342697) (lf 3342697))) (node (node (lf 103915460010125) (lf 9298086833846011674640) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 981884782781349942) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 9395585036) (lf 16577781975) (lf 16577781975)) (node (lf 756694357796782104) (lf 111063962566726) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 95118293049483) (lf 92369916510248) (lf 90162772361252) (lf 95118293049483)) (node (lf 12752191671) (lf 7379517370382741323804) (lf 12752191671) (lf 12752191671)) (node (lf 14564368585) (lf 1056806) (lf 14564368585) (lf 14564368585)) (node (lf 3408145) (lf 111060204470286) (lf 3408145) (lf 3408145))) (node (node (lf 972865490711117960) (lf 918836589504331834) (lf 1126010965704917034) (lf 972865490711117960)) (node (lf 12819325111) (lf 7600959370658021179432) (lf 12819325111) (lf 12819325111)) (node (lf 1925315) (lf 945832896688652296) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 1720468) (lf 3195205) (lf 3195205))) (node (node (lf 1324114368627277863) (lf 7600761199080276983824) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 119310502125705) (lf 7822239238048180518958) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091597) (lf 1125974681820905480) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342709) (lf 1126034057194324084) (lf 3342709) (lf 3342709))) (node (node (lf 3154468879) (lf 6715371531134182948888) (lf 3154468879) (lf 3154468879)) (node (lf 122059683840142) (lf 9298113888429124780108) (lf 122059683840142) (lf 122059683840142)) (node (lf 135256306548920) (lf 1044919785341386764) (lf 135256306548920) (lf 135256306548920)) (node (lf 963859940656201752) (lf 16510500982) (lf 963859940656201752) (lf 963859940656201752))))) (node (node (node (node (lf 106663500660870) (lf 963859940924637212) (lf 107762474844198) (lf 106663500660870)) (node (lf 11879702697) (lf 7895990173451506008088) (lf 11879702697) (lf 11879702697)) (node (lf 1531287651155091524) (lf 74769341095944) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1135045110511911098) (lf 891789696731267084) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 96217938927759) (lf 810743601377476654) (lf 8707755005684329529380) (lf 96217938927759)) (node (lf 1515673) (lf 9297915704756752678942) (lf 1515673) (lf 1515673)) (node (lf 1126021967331868874) (lf 134151224377460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473695) (lf 945846091231035406) (lf 3473695) (lf 3473695))) (node (node (lf 103914386186389) (lf 963882483530252364) (lf 1098993770953605188) (lf 103914386186389)) (node (lf 1614019) (lf 1134999473530830888) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 882786899952435208) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457359) (lf 891802896105521188) (lf 3457359) (lf 3457359))) (node (node (lf 828759099802157192) (lf 774698309201002512) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8634004080183119200394) (lf 7822239241346715402292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057856689) (lf 9076707886164538376200) (lf 132507057856689) (lf 132507057856689)) (node (lf 3506559) (lf 129753378816036) (lf 3506559) (lf 3506559)))) (node (node (node (lf 110511187370119) (lf 954870333990141982) (lf 115461875515460) (lf 110511187370119)) (node (lf 483383) (lf 7896134288639582126104) (lf 483383) (lf 483383)) (node (lf 1761367) (lf 88520081621004) (lf 1761367) (lf 1761367)) (node (lf 139104597409980) (lf 9002920912068589207564) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 82209907429036952849055752) (lf 819754099167117364) (lf 135247849406502) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 6641602578033813061672) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 127554154201126) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 1098956382188945422) (lf 3162411) (lf 3162411))) (node (node (lf 999887088878043278) (lf 1135023665269669972) (lf 1044950575827714122) (lf 999887088878043278)) (node (lf 47834058006599) (lf 7822257251347178405932) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 129752305074218) (lf 3514795) (lf 3514795))) (node (node (lf 24741897609229) (lf 7527091316375616405520) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 837769594705231926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443416757) (lf 639588115719241740) (lf 16443416757) (lf 16443416757)) (node (lf 918841536031588368) (lf 1720362) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 13624369291) (lf 900812295390167080) (lf 135254024339574) (lf 13624369291)) (node (lf 134702322458773) (lf 7822176177757792567324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1319060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 909808498119360526) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519273109) (lf 918834390481076278) (lf 1098986069003108394) (lf 954862087519273109)) (node (lf 9298010295745849426076) (lf 7379508369780556333096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 729169) (lf 909835987185123398) (lf 729169) (lf 729169)) (node (lf 3522871) (lf 1126015365093998606) (lf 3522871) (lf 3522871))) (node (node (lf 160532187643941) (lf 6346364587667236257808) (lf 1099008065544290412) (lf 160532187643941)) (node (lf 40136939708425) (lf 954857687458938924) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 7231862342004387381256) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244399) (lf 1098989369685868618) (lf 3244399) (lf 3244399))) (node (node (lf 846773498580074636) (lf 6420169582758764707864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 9298077849736501100602) (lf 6375989323) (lf 6375989323)) (node (lf 16577896681) (lf 14094008332) (lf 16577896681) (lf 16577896681)) (node (lf 810737553325326360) (lf 134153707094086) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 112711552868493) (lf 819749701120606252) (lf 1044925280483065892) (lf 112711552868493)) (node (lf 16510337207) (lf 7896107269240841109532) (lf 16510337207) (lf 16510337207)) (node (lf 14564270233) (lf 13288128545) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 134149948997646) (lf 3522833) (lf 3522833))) (node (node (lf 102815008792731) (lf 981886984287633466) (lf 135254024044586) (lf 102815008792731)) (node (lf 12819292319) (lf 7600977385056530694184) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 16509993078) (lf 3342661) (lf 3342661))) (node (node (lf 26940786663461) (lf 6198817656675055681552) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 9298059828740921819182) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399416012) (lf 1044909887320309768) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3449251) (lf 1261610) (lf 3449251) (lf 3449251))) (node (node (lf 12752126127) (lf 7822176175558769311768) (lf 12752126127) (lf 12752126127)) (node (lf 5436465169) (lf 7896161339924160348238) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 738667307253137420) (lf 69827377979483) (lf 69827377979483)) (node (lf 89620399243288) (lf 135255768875116) (lf 89620399243288) (lf 89620399243288))))) (node (node (node (node (lf 108861181722759) (lf 756694358199435294) (lf 129752707727398) (lf 108861181722759)) (node (lf 11879686289) (lf 7527082313574408159256) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 891801246032773128) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792889672658419804) (lf 1098955282677317644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 113811198697607) (lf 900827139535339566) (lf 1062964971787092004) (lf 113811198697607)) (node (lf 138001394393243) (lf 783713205037154334) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 90170758316068) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 9076536752677232869390) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 112161125810252) (lf 945866985710370886) (lf 720662262378037388)) (node (lf 1613893) (lf 7822203208151649861676) (lf 1613893) (lf 1613893)) (node (lf 1621353597059530792) (lf 1044916486538067976) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3539285) (lf 1098968478964940836) (lf 3539285) (lf 3539285))) (node (node (lf 1044936280432255112) (lf 7527055287578597376016) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 44535388921925) (lf 7527172400960118521908) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990739632) (lf 1098993766927073288) (lf 132506990739632) (lf 132506990739632)) (node (lf 734172510832263184) (lf 13153894438) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 110512261177481) (lf 1135014319085289502) (lf 1107993270808395844) (lf 110512261177481)) (node (lf 1378164162030911540) (lf 9298122867041077215256) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 12618104422856315822150) (lf 88521021964302) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 115457138711704186634616894) (lf 1098993767195508748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97316510998665) (lf 918833290969448500) (lf 909835981346619430) (lf 97316510998665)) (node (lf 8389107757) (lf 7822194198753371848744) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 108860308766762) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 7453376396575170412558) (lf 3326251) (lf 3326251))) (node (node (lf 270367) (lf 1080981569252753494) (lf 1126015369120530506) (lf 270367)) (node (lf 1468229559387799623) (lf 7896107278036934131756) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7315742763) (lf 137448081276936) (lf 7315742763) (lf 7315742763)) (node (lf 3228003) (lf 115461875466308) (lf 3228003) (lf 3228003))) (node (node (lf 33538124849165) (lf 7600959357463881646096) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 7822338321638029361206) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975260759) (lf 8707502790911056789516) (lf 69826975260759) (lf 69826975260759)) (node (lf 963859940119330832) (lf 16509747242) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 42333143965709) (lf 927833893154439208) (lf 1108013062017695848) (lf 42333143965709)) (node (lf 1098979476296204436) (lf 7527046286976412385308) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401625) (lf 107762945261636) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 1107966881724022798) (lf 3326217) (lf 3326217))) (node (node (lf 1261038684137005064) (lf 963870386754863158) (lf 115462009045034) (lf 1261038684137005064)) (node (lf 4228341791) (lf 810740300359565352) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 1099005863232700520) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 9224480000436622770190) (lf 3375425) (lf 3375425))) (node (node (lf 810742502202319010) (lf 6862873421732043227152) (lf 1126034061355073652) (lf 810742502202319010)) (node (lf 48933166948361) (lf 7379508373079091216430) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 9076536749378697986056) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342703) (lf 134154512662644) (lf 3342703) (lf 3342703))) (node (node (lf 1062952877763625100) (lf 6420178589958019465240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609439695047) (lf 9298086864632337252424) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577798329) (lf 135249326424076) (lf 16577798329) (lf 16577798329)) (node (lf 837759151089598488) (lf 127556905664586) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 918828891648401546) (lf 900827139401121836) (lf 891802890870800420) (lf 918828891648401546)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195851) (lf 1720481) (lf 67626341195851) (lf 67626341195851)) (node (lf 3473689) (lf 84671925108750) (lf 3473689) (lf 3473689))) (node (node (lf 120409073901723) (lf 954873085252239432) (lf 1126027458379579434) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 918826691416653864) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7047274535) (lf 639585916695986184) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 10335977514) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241161) (lf 7527028265980833103888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 918829989951537198) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135039063399170220) (lf 945863683014688776) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3277179) (lf 1720474) (lf 3277179) (lf 3277179))) (node (node (lf 1450033) (lf 6715389545532692463640) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 9298122900026426048596) (lf 7583965257) (lf 7583965257)) (node (lf 69827243696187) (lf 8707601870102859120652) (lf 69827243696187) (lf 69827243696187)) (node (lf 783715955829489692) (lf 137455463252086) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 40134926016521) (lf 810737553727979550) (lf 108861986488362) (lf 40134926016521)) (node (lf 16174686353) (lf 7896026202248525037592) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771141) (lf 1098966828892192776) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792886373586534460) (lf 8707745985290935238668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7600842263877932630150) (lf 954858789453594670) (lf 9076843009546522525732) (lf 7600842263877932630150)) (node (lf 1126004373065261210) (lf 7600977379558972555294) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 882795695575695396) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 115458250686478) (lf 3162407) (lf 3162407))) (node (node (lf 1288081174635479071) (lf 1080977171206242382) (lf 1044950575559278662) (lf 1288081174635479071)) (node (lf 178126521434181) (lf 7527082324569524437036) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638257865) (lf 10335879176) (lf 15638257865) (lf 15638257865)) (node (lf 3490139) (lf 14094073894) (lf 3490139) (lf 3490139))) (node (node (lf 1342130966160048171) (lf 783705508455759888) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 900818889976905780) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255365235) (lf 9224416946743304585224) (lf 8255365235) (lf 8255365235)) (node (lf 774708755769425936) (lf 15570108454) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 900812294115631238) (lf 783718705078321192) (lf 1062958374046236742) (lf 900812294115631238)) (node (lf 7852171301) (lf 6862900449926877265948) (lf 7852171301) (lf 7852171301)) (node (lf 122609976631495) (lf 78073982926862) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 9076861010750892507148) (lf 3187075) (lf 3187075))) (node (node (lf 792721505079378056) (lf 954870335466537012) (lf 127557442535462) (lf 792721505079378056)) (node (lf 12685107357) (lf 7379481348182792060968) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 134151224066090) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 945866981952274446) (lf 3227955) (lf 3227955))) (node (node (lf 1319071) (lf 117660831432790) (lf 9076861044835752968266) (lf 1319071)) (node (lf 8486466157489772093634) (lf 7896125292435443646508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266891) (lf 891797397742075912) (lf 8255266891) (lf 8255266891)) (node (lf 3178857) (lf 115462009684038) (lf 3178857) (lf 3178857))) (node (node (lf 90673421238059478307602444) (lf 9298059812248247402512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129756131000460) (lf 927841587252805686) (lf 129756131000460) (lf 129756131000460)) (node (lf 69826975031351) (lf 81373256007692) (lf 69826975031351) (lf 69826975031351)) (node (lf 1135014318145765392) (lf 14094467140) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 1207006484530069517) (lf 981877088682983464) (lf 1126029659550466156) (lf 1207006484530069517)) (node (lf 3825655847) (lf 7895990175650529263644) (lf 3825655847) (lf 3825655847)) (node (lf 14564384981) (lf 1319066) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 9529769998) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 1135014320695902262) (lf 115462277513258) (lf 101715094446217)) (node (lf 8523341879) (lf 9297978760649094119464) (lf 8523341879) (lf 8523341879)) (node (lf 194621209395302) (lf 76974940848136) (lf 194621209395302) (lf 194621209395302)) (node (lf 3506497) (lf 1212458) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 9224480056511715786868) (lf 30239724216359)) (node (lf 119310502125765) (lf 810743598894448686) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429734148749316948012) (lf 115457848033288) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3506545) (lf 1108013061615042664) (lf 3506545) (lf 3506545))) (node (node (lf 34637770743847) (lf 9297870665461944008728) (lf 34637770743847) (lf 34637770743847)) (node (lf 122059683872966) (lf 963880279876485192) (lf 122059683872966) (lf 122059683872966)) (node (lf 16443449529) (lf 84671790923788) (lf 16443449529) (lf 16443449529)) (node (lf 918823944382414872) (lf 137452510462026) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 25840603766799) (lf 927848737165393964) (lf 1125990074983727140) (lf 25840603766799)) (node (lf 12416639157) (lf 7896161312436369653788) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 16510099574) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 115459056844814) (lf 3391773) (lf 3391773))) (node (node (lf 981886983818403978) (lf 1135017068199903304) (lf 1126034055449444394) (lf 981886983818403978)) (node (lf 1564833) (lf 927833890671411240) (lf 1564833) (lf 1564833)) (node (lf 7986798663) (lf 8559928836122088685576) (lf 7986798663) (lf 7986798663)) (node (lf 3539273) (lf 127553684799592) (lf 3539273) (lf 3539273))) (node (node (lf 89464347826477860678582280) (lf 756683910691487760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 9298113871936450363438) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7583948847) (lf 945864782526332936) (lf 7583948847) (lf 7583948847)) (node (lf 3441021) (lf 16778477690) (lf 3441021) (lf 3441021))) (node (node (lf 7583703087) (lf 7895981166252251250712) (lf 7583703087) (lf 7583703087)) (node (lf 117661972979906) (lf 1135023662786642004) (lf 117661972979906) (lf 117661972979906)) (node (lf 114248065300118170422165562) (lf 891789696731234316) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (node (lf 837759151358033948) (lf 891802896508174372) (lf 837759151358033948) (lf 837759151358033948)))))) (node (node (node (node (node (lf 1597575) (lf 927848736091652124) (lf 1107975678622351396) (lf 1597575)) (node (lf 7583703081) (lf 7527055291976643887128) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045637) (lf 10805641224) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555311341786) (lf 1098955282677284876) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 113809185431691) (lf 981891932693938220) (lf 9224254832549881741348) (lf 113809185431691)) (node (lf 1515701) (lf 1134992876461064220) (lf 1515701) (lf 1515701)) (node (lf 120410684874907) (lf 108861986488353) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 738668407033200654) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020239958028) (lf 954875282128011340) (lf 9076707919149887209540) (lf 10478164998020239958028)) (node (lf 1515681) (lf 9298122875837170237480) (lf 1515681) (lf 1515681)) (node (lf 16577781959) (lf 738671711876317192) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 90169885900836) (lf 3342667) (lf 3342667))) (node (node (lf 128105521160357) (lf 7600833256674315042832) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410282221707) (lf 1135002772065714222) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 8560199052099731406856) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 111061680865316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 918841536971112478) (lf 135250265948202) (lf 92918464454791)) (node (lf 483381) (lf 900803496814116888) (lf 483381) (lf 483381)) (node (lf 972894631594852500) (lf 738667307118895116) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139105000128748) (lf 9002902897670079692812) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 108856349114406) (lf 9346855575561)) (node (lf 4094124077) (lf 9298239963929923944478) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 107760797122598) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 909805195020812302) (lf 3424553) (lf 3424553))) (node (node (lf 122608365592731) (lf 963886881576763476) (lf 9003074066341757288518) (lf 122608365592731)) (node (lf 116561655931074) (lf 8855256905078282829868) (lf 116561655931074) (lf 116561655931074)) (node (lf 132506789159081) (lf 108860778528776) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440993) (lf 111060607123498) (lf 3440993) (lf 3440993))) (node (node (lf 26941055131661) (lf 7896017190651223769104) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781667380) (lf 693632417335984140) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 900809545336029200) (lf 13153894442) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 13624254603) (lf 878301994170105896) (lf 127557442945128) (lf 13624254603)) (node (lf 103915996881045) (lf 7379454319987958022172) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962176198) (lf 909815644944941070) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3416479) (lf 81373390258190) (lf 3416479) (lf 3416479))) (node (node (lf 117110136348821) (lf 837769597188259894) (lf 115461874810922) (lf 117110136348821)) (node (lf 12684992669) (lf 9297942731852075089960) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 115461875572804) (lf 14966972575) (lf 14966972575)) (node (lf 3359031) (lf 1062964970310696974) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 138551552360572) (lf 1099005866521034856) (lf 1351717)) (node (lf 1646665) (lf 927836089694666796) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 1125984578365767688) (lf 16846250187) (lf 16846250187)) (node (lf 3178861) (lf 1126008768426885190) (lf 3178861) (lf 3178861))) (node (node (lf 130304812884133) (lf 954842294296150032) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 1080963974583681078) (lf 5436465167) (lf 5436465167)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943)) (node (lf 878294296514854936) (lf 14094483526) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 112711552835723) (lf 783720904101576748) (lf 882795691481808932) (lf 112711552835723)) (node (lf 135252682408119) (lf 7822239228152575868956) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777877) (lf 344097) (lf 1777877) (lf 1777877)) (node (lf 3440913) (lf 14094024718) (lf 3440913) (lf 3440913))) (node (node (lf 972878685320454292) (lf 927843788759089210) (lf 127557442535466) (lf 972878685320454292)) (node (lf 12819325103) (lf 7822320299542938452008) (lf 12819325103) (lf 12819325103)) (node (lf 1925283) (lf 8559919828922833928200) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 15570468968) (lf 3227973) (lf 3227973))) (node (node (lf 1324114369164148775) (lf 7895909104260166680592) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128106595147913) (lf 819750798149206062) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 882780298319052808) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211639) (lf 1126035156705951862) (lf 3211639) (lf 3211639))) (node (node (lf 3154436111) (lf 7379454317788934766616) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 8043744298613848326220) (lf 5436465229) (lf 5436465229)) (node (lf 135255501242552) (lf 1062934183850901516) (lf 135255501242552) (lf 135255501242552)) (node (lf 1080953530968047640) (lf 16778936442) (lf 1080953530968047640) (lf 1080953530968047640))))) (node (node (node (node (lf 9597689991) (lf 1080953531236483100) (lf 108861986488358) (lf 9597689991)) (node (lf 11879702673) (lf 8855220865286147522584) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230532) (lf 88519813152776) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 138004414546106) (lf 909804095509184524) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 113810124972175) (lf 819750800632234030) (lf 9224263839749136498724) (lf 113810124972175)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 135250736005238) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490079) (lf 8560027918612425900046) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 1080976071694614604) (lf 1108000970208362564) (lf 103914386186381)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800392) (lf 891794099207192584) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3375445) (lf 115459727982628) (lf 3375445) (lf 3375445))) (node (node (lf 1044936280432255140) (lf 6641611572038928285712) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8634058123378647646346) (lf 7896026217641687826484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175169768) (lf 9224281838754483224584) (lf 16175169768) (lf 16175169768)) (node (lf 3539327) (lf 135250937036836) (lf 3539327) (lf 3539327)))) (node (node (node (lf 110512261111943) (lf 963859941058854942) (lf 1044942876025094212) (lf 110512261111943)) (node (lf 7718002743) (lf 8855364980474223640600) (lf 7718002743) (lf 7718002743)) (node (lf 65426915254343) (lf 882782501436162060) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523833463) (lf 9076707888363561631756) (lf 8523833463) (lf 8523833463))) (node (node (lf 79724190736521) (lf 837768497676632116) (lf 891820483057057830) (lf 79724190736521)) (node (lf 4094074909) (lf 6715389554328785485864) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 134151224066086) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 1125977980355821582) (lf 3195179) (lf 3195179))) (node (node (lf 999903581619609754) (lf 1135023667417153620) (lf 1062964974337228874) (lf 999903581619609754)) (node (lf 12027736550504854519879) (lf 8043618180232095678508) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 893035) (lf 129751499767816) (lf 893035) (lf 893035)) (node (lf 3539297) (lf 135249863295018) (lf 3539297) (lf 3539297))) (node (node (lf 59926403964965) (lf 7822239221555506102288) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 7527172402059630149686) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 7305550241306580729868) (lf 139104664330421) (lf 139104664330421)) (node (lf 927831143100301328) (lf 15570108458) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 909811796654784651) (lf 900827139132686376) (lf 137453047595130) (lf 909811796654784651)) (node (lf 846777897163456660) (lf 7895963154052764991516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777753) (lf 10805788820) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 115458654191630) (lf 3547567) (lf 3547567))) (node (node (lf 116560313385109) (lf 918841538581725238) (lf 1107993268392067114) (lf 116560313385109)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 1044943976006484038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440955) (lf 9224434964440348983310) (lf 3440955) (lf 3440955))) (node (node (lf 160532187676709) (lf 6420151563962208682000) (lf 1108015264799047788) (lf 160532187676709)) (node (lf 57729259986953) (lf 8855401020266358947884) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564993069) (lf 7305649318299359805448) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260783) (lf 1126010967450140746) (lf 3260783) (lf 3260783))) (node (node (lf 1062952877965025444) (lf 6862891440528599253016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302214671) (lf 918836587021303866) (lf 5302214671) (lf 5302214671)) (node (lf 16577896665) (lf 127552744914956) (lf 16577896665) (lf 16577896665)) (node (lf 878300893584719896) (lf 135253218738246) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 112711552966797) (lf 878301994438541356) (lf 1062939679260983332) (lf 112711552966797)) (node (lf 1515577) (lf 900805695837372444) (lf 1515577) (lf 1515577)) (node (lf 1777817) (lf 13288874054) (lf 1777817) (lf 1777817)) (node (lf 3375385) (lf 135249460641806) (lf 3375385) (lf 3375385))) (node (node (lf 120407194837147) (lf 1080966176089964602) (lf 137453047332906) (lf 120407194837147)) (node (lf 12819226783) (lf 7822338313941447966760) (lf 12819226783) (lf 12819226783)) (node (lf 860263) (lf 693632417067548680) (lf 860263) (lf 860263)) (node (lf 3162439) (lf 16778428538) (lf 3162439) (lf 3162439))) (node (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 900815591442022446) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135039063399415980) (lf 1098953083654062088) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3187075) (lf 13154598980) (lf 3187075) (lf 3187075))) (node (node (lf 11812593806) (lf 7895963151853741735960) (lf 11812593806) (lf 11812593806)) (node (lf 5436448841) (lf 963883578411368526) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 7305649320498383061004) (lf 69827377979451) (lf 69827377979451)) (node (lf 756694358065217564) (lf 137454792163436) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1122313) (lf 878294296917508126) (lf 135250265948198) (lf 1122313)) (node (lf 16174686381) (lf 7822230218754297856024) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 909815644542287880) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419772) (lf 1125976880844193804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 113811198828687) (lf 918829992434565166) (lf 1098993768806121508) (lf 113811198828687)) (node (lf 138001528610971) (lf 7527082316872943042590) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869901) (lf 90168610832420) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 9224110705267177717774) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228692) (lf 954876381639639118) (lf 8560199086184591867974) (lf 846764701413228692)) (node (lf 46734412161093) (lf 783720901618548780) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145191) (lf 1098959682066612232) (lf 16175145191) (lf 16175145191)) (node (lf 3359063) (lf 1125990076729212964) (lf 3359063) (lf 3359063))) (node (node (lf 8560118009301034107016) (lf 7600842263873569800208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162635) (lf 7600959377255090946100) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986913395) (lf 1108000966181830664) (lf 7986913395) (lf 7986913395)) (node (lf 734173610343907344) (lf 13288128550) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 110512261243017) (lf 89620801896478) (lf 1126007669317910596) (lf 110512261243017)) (node (lf 1482805) (lf 963853891597418520) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 738678859104550926) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 1108000966450266124) (lf 1056895) (lf 1056895))) (node (node (lf 6493974569610265067656) (lf 918841538447507508) (lf 115462009045030) (lf 6493974569610265067656)) (node (lf 8389107741) (lf 7895981175048344272936) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 111061479538730) (lf 8523604047) (lf 8523604047)) (node (lf 3391789) (lf 945864782928986126) (lf 3391789) (lf 3391789))) (node (node (lf 270365) (lf 1135024764781297750) (lf 9003056054142271029322) (lf 270365)) (node (lf 127007486189767) (lf 900814491930394668) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007723) (lf 84671522455560) (lf 1007723) (lf 1007723)) (node (lf 3260771) (lf 1098986071150985284) (lf 3260771) (lf 3260771))) (node (node (lf 59926403915789) (lf 7822320286348798918672) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049668) (lf 918834387998048310) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826975260727) (lf 9002650696090946486284) (lf 69826975260727) (lf 69826975260727)) (node (lf 963877532305375248) (lf 16778215466) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 42334217707533) (lf 954855490918711336) (lf 1126027460527210600) (lf 42334217707533)) (node (lf 1098981675319459988) (lf 774704906270769180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385289) (lf 14094073889) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 1125981280233537550) (lf 3178765) (lf 3178765))) (node (node (lf 1261056277933719577) (lf 981884785264377910) (lf 1062958370958917674) (lf 1261056277933719577)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 14899937440) (lf 1108013062487457896) (lf 14899937440) (lf 14899937440)) (node (lf 3408193) (lf 1261716) (lf 3408193) (lf 3408193))) (node (node (lf 94569275629730) (lf 7379382255796850196496) (lf 1126035160866701430) (lf 94569275629730)) (node (lf 57729259970569) (lf 7527082325669036064814) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 9224110701968642834440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3441009) (lf 135254024290422) (lf 3441009) (lf 3441009))) (node (node (lf 1433647) (lf 7600770210677578252312) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 7896161336625625464904) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577667257) (lf 137448349712396) (lf 16577667257) (lf 16577667257)) (node (lf 878304192119652376) (lf 129755928952906) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 918828892453707914) (lf 918828892922937388) (lf 909817289648717860) (lf 918828892453707914)) (node (lf 3825639465) (lf 9298077833243826683932) (lf 3825639465) (lf 3825639465)) (node (lf 1558312547588472923) (lf 15839010924) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3490073) (lf 84671925141518) (lf 3490073) (lf 3490073))) (node (node (lf 837756402579759242) (lf 963880282359513160) (lf 1099008059235991594) (lf 837756402579759242)) (node (lf 1564861) (lf 7822347321140702724136) (lf 1564861) (lf 1564861)) (node (lf 974951) (lf 7305550239107557474312) (lf 974951) (lf 974951)) (node (lf 3342663) (lf 107762475499588) (lf 3342663) (lf 3342663))) (node (node (lf 57727112224777) (lf 7600815242275805528080) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296242312) (lf 9298086850338686091310) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523751527) (lf 8560172030501967134728) (lf 8523751527) (lf 8523751527)) (node (lf 3375485) (lf 15570518120) (lf 3375485) (lf 3375485))) (node (node (lf 3288719405) (lf 7379472332187444281368) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 963886876946251860) (lf 5436416017) (lf 5436416017)) (node (lf 69827243499579) (lf 9224110704167666089996) (lf 69827243499579) (lf 69827243499579)) (node (lf 878297595318222876) (lf 90170288554020) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 40134926082057) (lf 819744752982736926) (lf 14094123050) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 819738703521300504) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307415701) (lf 1107974028146950152) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067245805) (lf 9002893890470824935436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7600842271574581174410) (lf 963865988708352046) (lf 9224416962136467374116) (lf 7600842271574581174410)) (node (lf 137451571470490) (lf 7896125284738862252062) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369941) (lf 1044925280483049505) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 1044913185855160334) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613844549646) (lf 1135020366734786638) (lf 1062964974068793414) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 7822230229749414133804) (lf 178126521466949) (lf 178126521466949)) (node (lf 15638257833) (lf 90169080578056) (lf 15638257833) (lf 15638257833)) (node (lf 3539291) (lf 127553281785894) (lf 3539291) (lf 3539291))) (node (node (lf 1342130966965354539) (lf 6715425569931664982032) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 59929625469003) (lf 7822338320538517733428) (lf 59929625469003) (lf 59929625469003)) (node (lf 974963) (lf 9003074032256896827400) (lf 974963) (lf 974963)) (node (lf 783715955024183312) (lf 15838576678) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 900812294652502150) (lf 878297596123529256) (lf 1098987171065266246) (lf 900812294652502150)) (node (lf 11363716799950966136868) (lf 7526983236581629083676) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068499) (lf 88520215838734) (lf 135804653068499) (lf 135804653068499)) (node (lf 3219847) (lf 9224434963340837355532) (lf 3219847) (lf 3219847))) (node (node (lf 792721505079361672) (lf 963869287243235380) (lf 134154512400422) (lf 792721505079361672)) (node (lf 16980091067) (lf 7527055300772736909352) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 135250735710250) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 8707773007988211138574) (lf 3277107) (lf 3277107))) (node (node (lf 1319069) (lf 1135039058432458864) (lf 9224434997425697816650) (lf 1319069)) (node (lf 7896134315035445444742) (lf 8043699245025388494892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 115459056795656) (lf 8255266859) (lf 8255266859)) (node (lf 3211625) (lf 1044943975134068806) (lf 3211625) (lf 3211625))) (node (node (lf 97318390243469) (lf 900799098767605776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7896161326730020814902) (lf 1695823) (lf 1695823)) (node (lf 13798732086116386390070) (lf 81373256040460) (lf 13798732086116386390070) (lf 13798732086116386390070)) (node (lf 89619862372368) (lf 127556503011396) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 1207006484530167821) (lf 1080956280485314600) (lf 1108019659087462516) (lf 1207006484530167821)) (node (lf 4228309031) (lf 9297942725255005323292) (lf 4228309031) (lf 4228309031)) (node (lf 14564384969) (lf 11007172644) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 9529802766) (lf 3211535) (lf 3211535))) (node (node (lf 119307280490633) (lf 100066497904694) (lf 1044946171204288554) (lf 119307280490633)) (node (lf 4228243487) (lf 819747499614322728) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 6051162634893771505672) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 13154549828) (lf 3522881) (lf 3522881))) (node (node (lf 56628003282983) (lf 7895891089861657165840) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 7379517380278345973806) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845393964) (lf 1044909887320277000) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539313) (lf 1126027460124557416) (lf 3539313) (lf 3539313))) (node (node (lf 25841409253391) (lf 6346436649659320827928) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 9298239987019668127816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15638143161) (lf 882790198755753996) (lf 15638143161) (lf 15638143161)) (node (lf 927831143637172248) (lf 15570976872) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 43432789811215) (lf 954857689941966892) (lf 7305793448880598712356) (lf 43432789811215)) (node (lf 12416639129) (lf 8043735265026314502172) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 16778535034) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440925) (lf 1044919785475604494) (lf 3440925) (lf 3440925))) (node (node (lf 981886983952621706) (lf 1135017070347386952) (lf 1126035154961088554) (lf 981886983952621706)) (node (lf 1548473) (lf 7896161319033439420456) (lf 1548473) (lf 1548473)) (node (lf 7986798631) (lf 9002650693891923230728) (lf 7986798631) (lf 7986798631)) (node (lf 3162443) (lf 129752708055148) (lf 3162443) (lf 3162443))) (node (node (lf 89464347826477860678565896) (lf 6420241635954756255760) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 954858786970566702) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8523472943) (lf 9002902895471056437256) (lf 8523472943) (lf 8523472943)) (node (lf 3473789) (lf 11006165028) (lf 3473789) (lf 3473789))) (node (node (lf 3288703017) (lf 8855211858086892765208) (lf 3288703017) (lf 3288703017)) (node (lf 119860996235458) (lf 9298239994716249522262) (lf 119860996235458) (lf 119860996235458)) (node (lf 114248139087094465260372026) (lf 909804095509151756) (lf 114248139087094465260372026) (lf 114248139087094465260372026)) (node (lf 900809546141335580) (lf 115459728031780) (lf 900809546141335580) (lf 900809546141335580)))))) (node (node (node (node (node (lf 1335435) (lf 954852741669879836) (lf 1125990077131866148) (lf 1335435)) (node (lf 7583703057) (lf 7600842268271616311320) (lf 7583703057) (lf 7583703057)) (node (lf 1531274456747122756) (lf 738665108095639560) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 138555311341754) (lf 1107962482066243596) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 87420906365063) (lf 1080958479508570156) (lf 945864784405381156) (lf 87420906365063)) (node (lf 12416524441) (lf 7527028273677414498334) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 108861986971718) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408159) (lf 7231862345302922264590) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020239958028) (lf 954875284275494988) (lf 9224281871739832057924) (lf 10478164998020239958028)) (node (lf 1450145) (lf 963862687690440744) (lf 1450145) (lf 1450145)) (node (lf 135255501365446) (lf 81372987572232) (lf 135255501365446) (lf 135255501365446)) (node (lf 3391821) (lf 90169885933604) (lf 3391821) (lf 3391821))) (node (node (lf 128104447385737) (lf 7822194185559232315408) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 7379517383576880857140) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194665) (lf 8707773004689676255240) (lf 7584194665) (lf 7584194665)) (node (lf 3408255) (lf 14094204964) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110510650499207) (lf 927831144039825438) (lf 137449289236522) (lf 110510650499207)) (node (lf 7718002741) (lf 7822338305145354944536) (lf 7718002741) (lf 7718002741)) (node (lf 1098997070630109332) (lf 738678858970333196) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139105000128700) (lf 9224263826554996965388) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 82209907429036952849072140) (lf 1135014320159031342) (lf 14093205542) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 1080950780444147742) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 108862456250406) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 115458250719246) (lf 3457321) (lf 3457321))) (node (node (lf 122608365592719) (lf 981901277938794580) (lf 9076897071433748742214) (lf 122608365592719)) (node (lf 116561924366530) (lf 819749698637578284) (lf 116561924366530) (lf 116561924366530)) (node (lf 15638012073) (lf 111059801817096) (lf 15638012073) (lf 15638012073)) (node (lf 3473761) (lf 14094073898) (lf 3473761) (lf 3473761))) (node (node (lf 59926672416811) (lf 810727106220032016) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 954862085505450036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549845) (lf 6051171644292049518604) (lf 16980549845) (lf 16980549845)) (node (lf 900827137522073616) (lf 13288128554) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 10403045515) (lf 837761900606865448) (lf 129756466200684) (lf 10403045515)) (node (lf 134702859460773) (lf 7527028272577902870556) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068102) (lf 115459526606862) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3449251) (lf 882786900355088398) (lf 3449251) (lf 3449251))) (node (node (lf 98966516727957) (lf 900819991971561526) (lf 1044942872669356074) (lf 98966516727957)) (node (lf 16980091053) (lf 783718702595293224) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 115461875310660) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 1098993767329726478) (lf 3424567) (lf 3424567))) (node (node (lf 29140078370853) (lf 5829855753602429288464) (lf 1108013065775792232) (lf 29140078370853)) (node (lf 48933166964805) (lf 7896161321232462676012) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 738665108229881864) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 115462278119498) (lf 3244397) (lf 3244397))) (node (node (lf 130303739076749) (lf 9298122862643030704144) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 7896125300132025040954) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 108861046964236) (lf 16577650871) (lf 16577650871)) (node (lf 774708756306296856) (lf 127556637229126) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 95118293082253) (lf 878297596391964716) (lf 891802890870767652) (lf 95118293082253)) (node (lf 16510288055) (lf 819740902544556060) (lf 16510288055) (lf 16510288055)) (node (lf 14564368537) (lf 1318954) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 127552879132686) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320454280) (lf 954865386523361338) (lf 129756465823786) (lf 972878685320454280)) (node (lf 12819325087) (lf 7896107275837910876200) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 8707493781512778776584) (lf 1597603) (lf 1597603)) (node (lf 3260741) (lf 15838904428) (lf 3260741) (lf 3260741))) (node (node (lf 1324114369164197927) (lf 8855139796094808195088) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128107668906181) (lf 7600959373956556062766) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057627309) (lf 891787497708011528) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 11007115300) (lf 3252619) (lf 3252619))) (node (node (lf 91276186993368266130636814) (lf 7527028270378879615000) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465225) (lf 963882478899740748) (lf 5436465225) (lf 5436465225)) (node (lf 134155989614776) (lf 1098962980869931020) (lf 134155989614776) (lf 134155989614776)) (node (lf 1134996726496591896) (lf 134155988795496) (lf 1134996726496591896) (lf 1134996726496591896))))) (node (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 14094123046) (lf 13355786375)) (node (lf 16174686383) (lf 6715425574329711493144) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 88519813185544) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 115458116501516) (lf 2072701) (lf 2072701))) (node (node (lf 113811198713999) (lf 837765199141748782) (lf 8707773020082839044132) (lf 113811198713999)) (node (lf 8254873643) (lf 7822194193255813709854) (lf 8254873643) (lf 8254873643)) (node (lf 1126021967331868826) (lf 137449759260794) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522847) (lf 8707601871202370748430) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 1135019267223158860) (lf 9224416979728653418564) (lf 103914386137229)) (node (lf 1663171) (lf 7379481350381815316524) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800360) (lf 909808497716707336) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3391829) (lf 1044925283436396580) (lf 3391829) (lf 3391829))) (node (node (lf 1044931881915941000) (lf 6715398548333900709904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8634058124478159274122) (lf 819754096684089396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175169712) (lf 1044950571398529032) (lf 16175169712) (lf 16175169712)) (node (lf 734170311808974864) (lf 137449960325156) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 92919001391241) (lf 963877533244899358) (lf 1062957274534608964) (lf 92919001391241)) (node (lf 942135) (lf 927825094578389016) (lf 942135) (lf 942135)) (node (lf 65427317907527) (lf 891801246301208588) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523833407) (lf 1044950571666964492) (lf 8523833407) (lf 8523833407))) (node (node (lf 97316511015053) (lf 900818892459933748) (lf 115461874810918) (lf 97316511015053)) (node (lf 8389107765) (lf 7379472340983537303592) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 135250735710246) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 7453367389375915655182) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104910) (lf 116559172321364) (lf 1098993771356258378) (lf 8191210140627843104910)) (node (lf 1468229558850879559) (lf 7527172396562072010796) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8255283307) (lf 134149546344456) (lf 8255283307) (lf 8255283307)) (node (lf 3162467) (lf 137448886583338) (lf 3162467) (lf 3162467))) (node (node (lf 59927477723179) (lf 819734305474789392) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713566560397) (lf 7822320307239519846454) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554908508340) (lf 945833996468731916) (lf 138554908508340) (lf 138554908508340)) (node (lf 954852740864573456) (lf 15838576682) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 1155085) (lf 918826693899681832) (lf 1062977065743908968) (lf 1155085)) (node (lf 1098981675520925860) (lf 9297915703657241051164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 10805739558) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 1044916486940721166) (lf 3178761) (lf 3178761))) (node (node (lf 116560313417877) (lf 927841589735833654) (lf 1126007667169984554) (lf 116560313417877)) (node (lf 4228341815) (lf 7822230227550390878248) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 1044946175029739594) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 9076897040647423164430) (lf 3506491) (lf 3506491))) (node (node (lf 1315079681447624741) (lf 6641512492847125954576) (lf 1126029663308562540) (lf 1315079681447624741)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 945846090828382216) (lf 68727060930637) (lf 68727060930637)) (node (lf 3285391) (lf 127557442895976) (lf 3285391) (lf 3285391))) (node (node (lf 1062946280693858444) (lf 7600761203478323494936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302181903) (lf 7822338331533634011208) (lf 5302181903) (lf 5302181903)) (node (lf 16577896633) (lf 129751768203276) (lf 16577896633) (lf 16577896633)) (node (lf 819744752580083736) (lf 137452242026566) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 774704907479523466) (lf 837764099630121004) (lf 1098968476816818212) (lf 774704907479523466)) (node (lf 3825655861) (lf 7822338307344378200092) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 13288611910) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 137448483930126) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603019) (lf 1135009371618508858) (lf 1099005860212703274) (lf 120407060603019)) (node (lf 860289795624386718) (lf 7896125290236420390952) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7986815079) (lf 6051171642093026263048) (lf 7986815079) (lf 7986815079)) (node (lf 3211591) (lf 90170289455140) (lf 3211591) (lf 3211591))) (node (node (lf 57727112241189) (lf 6420223621556246741008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258756) (lf 7822338317239982850094) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080994218401956012) (lf 1107960283043020808) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3219847) (lf 13288816710) (lf 3219847) (lf 3219847))) (node (node (lf 104465417232526) (lf 9297915701458217795608) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 9298239990318203011150) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 945846091096817676) (lf 68727731871803) (lf 68727731871803)) (node (lf 878294296783290396) (lf 135256305746036) (lf 878294296783290396) (lf 878294296783290396))))) (node (node (node (node (lf 22541666230281) (lf 774708756708950046) (lf 137449289236518) (lf 22541666230281)) (node (lf 11879653521) (lf 7379517368183718068248) (lf 11879653521) (lf 11879653521)) (node (lf 117112149942421) (lf 1044909887320236040) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6420178585566483398790) (lf 918841538044854318) (lf 1126015366570393636) (lf 6420178585566483398790)) (node (lf 104466222637210) (lf 819742002056183838) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369947) (lf 90170758348836) (lf 8389369947) (lf 8389369947)) (node (lf 3309861) (lf 891790796242862094) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413228684) (lf 954876383787122766) (lf 9002920943954426413126) (lf 846764701413228684)) (node (lf 1459212463857270853) (lf 6715425585324827770924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132506789404873) (lf 1107966881321369608) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 107762072191014) (lf 3424599) (lf 3424599))) (node (node (lf 32438747504683) (lf 7822203192758487072784) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 7822320306140008218676) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255348851) (lf 1126015364691345416) (lf 8255348851) (lf 8255348851)) (node (lf 756694357259911184) (lf 13556596774) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 756688309946753158) (lf 774711505823563816) (lf 115462009733190) (lf 756688309946753158)) (node (lf 3825639461) (lf 1080947481909264408) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415315) (lf 738668412871671822) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056893) (lf 1126015364959780876) (lf 1056893) (lf 1056893))) (node (node (lf 720655664502898824) (lf 927840490224205876) (lf 1098987168514752550) (lf 720655664502898824)) (node (lf 12685107381) (lf 774711503340535848) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 127554154201130) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 8560181040999756775438) (lf 3457325) (lf 3457325))) (node (node (lf 270361) (lf 1135024766928781398) (lf 9224416983027188301898) (lf 270361)) (node (lf 127008023060679) (lf 7600977387255553949740) (lf 127008023060679) (lf 127008023060679)) (node (lf 876619) (lf 84671522488328) (lf 876619) (lf 876619)) (node (lf 3309923) (lf 1126007668915257412) (lf 3309923) (lf 3309923))) (node (node (lf 90673421238059478307651620) (lf 7896107262643771342864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713499443340) (lf 7822347328837284118582) (lf 112713499443340) (lf 112713499443340)) (node (lf 65428660084791) (lf 9933258764) (lf 65428660084791) (lf 65428660084791)) (node (lf 1080953530431176720) (lf 108864805060676) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 42334217805837) (lf 954870334661230632) (lf 1099008061786194028) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 7600842270470639566876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 14094180500) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 10335928334) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030774792) (lf 1080963977066709046) (lf 1098987168514752554) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 7527091329569755938856) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 5239505895649074839560) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 11007066148) (lf 3440961) (lf 3440961))) (node (node (lf 98967322140834) (lf 7526956208386795044880) (lf 9224480049914646020200) (lf 98967322140834)) (node (lf 99135164195684672269221896) (lf 7822230230848925761582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788193594314408012) (lf 882780298319020040) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3457393) (lf 137453047545978) (lf 3457393) (lf 3457393))) (node (node (lf 26941189349415) (lf 7895918115857467949080) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439694991) (lf 954873080621727816) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443580633) (lf 738675010679635980) (lf 16443580633) (lf 16443580633)) (node (lf 900809545872900120) (lf 134153975529546) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 918828892453732493) (lf 918841537910636588) (lf 115459727114276) (lf 918828892453732493)) (node (lf 3825639449) (lf 7896134290838605381660) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 16375881844) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 882790198889971726) (lf 3522841) (lf 3522841))) (node (node (lf 981871590655615114) (lf 963880284506996808) (lf 1126029657402867754) (lf 981871590655615114)) (node (lf 1564857) (lf 7896134297435675148328) (lf 1564857) (lf 1564857)) (node (lf 843847) (lf 7453124191697502322696) (lf 843847) (lf 843847)) (node (lf 3457353) (lf 108861987127366) (lf 3457353) (lf 3457353))) (node (node (lf 57728185999369) (lf 7822176171160722800656) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 927837189206294574) (lf 1663051) (lf 1663051)) (node (lf 8523751503) (lf 8707745983091911983112) (lf 8523751503) (lf 8523751503)) (node (lf 3391869) (lf 15838953580) (lf 3391869) (lf 3391869))) (node (node (lf 3288719401) (lf 7527046284777389129752) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 9298239993616737894484) (lf 7583965201) (lf 7583965201)) (node (lf 67627683373115) (lf 76968632827916) (lf 67627683373115) (lf 67627683373115)) (node (lf 810737553593761820) (lf 90170288586788) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1188989886728896521) (lf 837759151492251678) (lf 127553684439082) (lf 1188989886728896521)) (node (lf 3959873589) (lf 7527172385566955733016) (lf 3959873589) (lf 3959873589)) (node (lf 134704738771093) (lf 725157614727577612) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245757) (lf 9076680866765797359628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7600842271574581174406) (lf 963877534318641198) (lf 9224434976534976888868) (lf 7600842271574581174406)) (node (lf 137451705688218) (lf 918821193858514974) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820701) (lf 10804871206) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 1098956382188912654) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613844549646) (lf 1135020368882270286) (lf 1098993771087822918) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608430249) (lf 9127116808) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 134150351650854) (lf 3318163) (lf 3318163))) (node (node (lf 1342130966965370923) (lf 7379508356586416799760) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51132458688525) (lf 8043699249423435006004) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007731) (lf 9224470989938833129480) (lf 1007731) (lf 1007731)) (node (lf 810737552788455440) (lf 16375513126) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 900812294652559497) (lf 810740302842593320) (lf 1107994370320023622) (lf 900812294652559497)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 78073982959630) (lf 135804116164807) (lf 135804116164807)) (node (lf 3252619) (lf 9933275150) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 1080962877555081268) (lf 1108019656671526950) (lf 99516339658901)) (node (lf 12685058221) (lf 7600842277067709333544) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 137449758998570) (lf 14967070879) (lf 14967070879)) (node (lf 3326259) (lf 9002920913168100835342) (lf 3326259) (lf 3326259))) (node (node (lf 1319065) (lf 1135039060579942512) (lf 9076897073632771997770) (lf 1319065)) (node (lf 8486430125394151096454) (lf 8855355984270085161004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1044919785072951304) (lf 7181262891) (lf 7181262891)) (node (lf 3228009) (lf 1062958373643583558) (lf 3228009) (lf 3228009))) (node (node (lf 130304007577765) (lf 7896125277042280857616) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139655) (lf 954863185017077814) (lf 44535523139655) (lf 44535523139655)) (node (lf 13798700558169410289718) (lf 10335911948) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 734172511369134104) (lf 129755526299716) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 95117487743115) (lf 1134999476013858856) (lf 1126034057596977268) (lf 95117487743115)) (node (lf 7986405415) (lf 783712105525526556) (lf 7986405415) (lf 7986405415)) (node (lf 1777879) (lf 311329) (lf 1777879) (lf 1777879)) (node (lf 3244303) (lf 107761669537806) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007061) (lf 900822190994817082) (lf 1062960569982205994) (lf 119309428007061)) (node (lf 8523341871) (lf 837761898123837480) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 630578717172793352) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 13288767558) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 684626316653428752) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 7527091332868290822190) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 1098953083654029320) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277173) (lf 1099008061383540844) (lf 3277173) (lf 3277173))) (node (node (lf 3154468903) (lf 6420223625954293252120) (lf 3154468903) (lf 3154468903)) (node (lf 113813011087502) (lf 7896134317226884448332) (lf 113813011087502) (lf 113813011087502)) (node (lf 135256306680024) (lf 891797398010511372) (lf 135256306680024) (lf 135256306680024)) (node (lf 954852741401444376) (lf 15839412332) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 43433863553039) (lf 954870334929666092) (lf 945863684893736996) (lf 43433863553039)) (node (lf 1515703) (lf 9298113862040845713436) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 10805788710) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 1062934183985119246) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 109962102554696) (lf 9002902928456405270596) (lf 1286173)) (node (lf 1548465) (lf 8043735271623384268840) (lf 1548465) (lf 1548465)) (node (lf 6912794663) (lf 9224011622776840503304) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 134150754566260) (lf 3195211) (lf 3195211))) (node (node (lf 97318121808009) (lf 6715389541134645952528) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188972619) (lf 9298122879135705120814) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13503584177088205996078) (lf 9076689871766028861448) (lf 13503584177088205996078) (lf 13503584177088205996078)) (node (lf 3506557) (lf 11006197796) (lf 3506557) (lf 3506557))) (node (node (lf 3288702993) (lf 774702707247513624) (lf 3288702993) (lf 3288702993)) (node (lf 119861130453186) (lf 1135039055949430896) (lf 119861130453186) (lf 119861130453186)) (node (lf 139105067163867) (lf 115458116468748) (lf 139105067163867) (lf 139105067163867)) (node (lf 918823944650850332) (lf 1044925283839049764) (lf 918823944650850332) (lf 918823944650850332)))))))
set_option maxRecDepth 524288 in
private def p30136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b16242838ea58714dc1bf47698e9e1da23b9c74f0ee54b06007800aa57f45bc8e252bd86664aee37786aca57306b40ce5225829a1a4626d92250d2146ce29687348ee30ccc2c08733a5661bc22fdc5970a6a18448d985fb0ee21cca95bc5870b011bce3798166a56b4aac37852b38ece1d2a958d1650dc54abe913831ca55b14d48be414f82de053a955c7670e96160a954c53922f14a9e3578332a54b0e042b547358e6a136a951d1a702c91d263b78748a54346e40b347398e72136a398c73109b54a7e26f8322a3bb14fc8ee529d83c6066a94dc1e3033d4a661a48318a52f0a3c0ce517b89b645ec1975295952226ca06cc13504f20362949c01903fe014492252918c7208142858588a51f084c05c528d8a6e16041bd87518e061d42945c0db0199039e01480e6a513086c05d5287859218a2942c5ad0c4d046609e8118a507084c0e84619856a1862940c6850cd949fe22e927d8982135293dc5210a4600ea92dc31507da0eaa347c11b08ea496c347527988a6035293bc135056201440835275862210641fe4667899a199c06a5273808a0e22938c46101c949be0f5809a8df70ebc02280708cd719ac36f86faa4b3127c92c526d8eb619a63958668a4d7081c1fb80a6a4d314042745267861a0d7c191464b894a0ad432546818e561a028e8c35f007929562a0860692d347442c4467b8cf625a402b898a8cf7014c02a8a54820704d406c867b02051b86370831ca4cb01240055263826a040a353c7590d4d496609b9258a4c30bcc06b86d70ce31dac338525f8dae0bca922c13724891b2e338876b0cc9193632686ca8d8b1e1436246758e5619d292ec14300151c3e15a81068c8b19143878408823b133408e86850e41199e338876b0e4919263248666a4b7193438e464b8c361dfc325868102051a163c28684a45b48b4388432786160c9a323c77b0c8e1c44204525981b219ec08347658ede1d9202fc05f0015495e022800aa45f48bc18d41578286055a92ac0030496031c0148156a4a70dac1915251a45e052a927c64d0cd549368bd84da8cfb04d433e524b847a1b04337519b89b6466c1bd5249863248bc0a4467b8cf61de43374105826a129415a861b0efe192c34081048eaf19243ab46f78eb21bda012c02500151aa632686a8a48f012c005524581561994323867101ad490e032800aa48313fc91fc331247b0c6c91dd1890dd948e610383f70b111dde3bc8776a46f45bc0ce5235863a1bac919c699029948c634d8164a45f1a5c374c71f0dd1147e28f84e8a45b1dac3bd46778c9a19da915c151031948a618c922789b61b84912c76d0e5d488e02380fca443010c005464f8eda193a90fc04700150d0e1868342a43b2b74083521b808601ca8fdc4cd23f6103290cc4cd0c661e0c3905217827a0aec90ac2e30611484e1748262a4230fec246520f8606483617b81e893a701fc03e89d2a417118c2134a99861612f454c84d50702118c193520989a20c22903c31f076d480e4ea807b140d1b5636a82f2a2db136c8b6819a96cf161c27685809533480c26a4a91953201fc03e8a9095332a6403d8b66864b0c2c19252058286062a901c35b07b94806021806ea3ff19343964add899a19ec3bc872295732b7416f8ab8880f124c20351e3a3c6040235ac7790d69101e2548406a3fb04f40368116880f113c266840723f71c8c8fcc7790e1d1ca6325872909991e0e3c28782a3ef0e0424646c18ef21b028fac23d05e61b043bc86d4a3e711a42f251f18a8215c28f7c5270bcd47b62a0856e8d87084415f8151039519f6083823d0cfa1dac36151eb82a247a615f824e81c304fc07051e7863e0dd28f2c54109d1478e34082f30c961b6a64fcc9f061147861718296a3bf031c8ef80cea39f0c2c8e751df88ce47628eec37b232b46540ce51db827e11ac07351d9827e039a094c13b05ce04a234ec4db0d3a058a8ebd1650dfd4756041869f0cbf1d9c32f433b861a0cea8e9c7790cf5474617987570eb21b628e7c41707f91dc63b38770a39b133438c87850e41472e185835d06751c563c28714a3931aac3a2c76d0e8918ee31d87450aad471e12581588de746d419746af8e3e1bca31fc63f0d5d47160ee819e8d67052c34dd19f0d35190e32186b2a3871acc18c86430dd5470629f837f237f46540cf51bda3220cba8ddc1670d47190c35151b98d460ccc32186f48cbb1dbc32e51b7865e058c8dac6f30e3e1a828cbd19709b51c063b38700a36714b426d46998c861a628d8c30f075e0c9a8d7c1ad235b05348d5d19f0d5546a60ef819aa34f136c34ec69d0ede1cc28d2c16f0295468e0f28166a3430d24197519f8eda1a4232ac76d0ca94676320837ca33745ac38046bd8e9e1af28ccc0ad001a010404d51978e6e1c0c1bf51958d621c0e38f87028c831c0c26d86410e6d458e27c81df0c7a458a8c9c0410022002a8c8c6ef0dfd463e1cc918d86fa0c748c5c6fd23131db4370518782d2058a31ec6ad0c7a1a740b1518589ca138c8c1c041001a002a8c0c041001545fe1cc831ca2fb136c199917b8e621bbe3b786ee8d5f1abc0ce517989b645b40cf51778ece1aba8bac19f22e713fc8b451718e66136a8afd15f22df136c8b6c6af22d71d9c399516982ce459e35691658ede1a728b1c1df22c314e40cf515f83be067a8aec1df02cd) (ReplayFast.packedGroup 6 0x1abc0cd81df189e3e640d78e011f2906be00881ae989f313c27a91710e0206b439b917703364ca41cc81df1f25313e9af8c4f09ea45c438081ad0e6e45dc0cd872f233e136c35781ad26520e440ef90b71c030f1c1bf846f07fe10ac9954c4fa6be13d48b88701035a1cdc8bb819b26520e841c881e303be1cbc8cf8c4f09c2140c99392671c01313e3c2933f25da4d4420b840f189e1a3a9a8c3fb26a210d4606868ea67f32ac99f8f1ca6bf13d48b881ad22ee066c0ef8f98a6bb10048bf535b8c1a181415e862aa6b30b0c315535784fe178a9aac37f08de0ff23c2c35d0f0a0cfa924c34502d249229a9c3c923c518fe31f8694a6a30d7c19f83bd06f60e44190426b864a0ff41fd845d266d099e13582f704cd478e8f1832ea68f0e649a3534f87324d368b884db0e021ba49a5c37d269311bc9a3c3fd08020c729a2c41506494d0e1b0868fa66e0ffc21d84d4895b12b43475341890e0ff299fc417267b0fec1fe8435266d480e1a29202a5d31ac48bb86e90e0645c418c837b09d64ba299dc42b07fd4cb6215932ca6730a242f150b7864e105485b533788f21352700d2e11c014cd61838301027a05040e680768f0b0ef43c2533386ba0c8a998c41507f54cbe1bf932d88de0ffa962c0af00dd0a4e02181090ee203dc06480cf05260a5409d92c4a63b0d1419f52a789b60f24953516d878e466a56ec5870a210d4e1a98adc8def03dc09e84d48c630dac192460f85461b722abc31900b6196c37543578b0e136c8b8870322ee1cdc1be819f0aae11bc146835682ef1cc48b8872d0e9245dc39b81768ab3190c0cd450d86be0c921cec50306ba0cfa1cac55706af183c30441e182da05220ecd24d265506be72d84f503c645b20d3c503263905de27a858703b207840d381af073a05da0f0c4f503c218c42bf41d98b0e13d40ce819b0ab2156c16881d909420aa40bbc3950dba1c9437b850d0a1e05dc1ab4e019c024bb466f532b878e0cca196c3c706594ca61bd857b0ab54c9e0d68e9d264e161c93383910ab54c9e74e92ed19e14c960088e58a6471a341795321a2ce066a367c68d0d9d4c7e0ee8166a63b0d741a0531ba49a0cc285bd30f216d4c661cc919aa62f489c9695315864a116c26a531388be178a3c2c78506f54c468d5819aa61f08ec0a6518ba3160dea986d17103ba4c2e8bb819aa61305b434e530783ba066a982c34d06614c0e19f834525a54c060d092fd25ff05a40aa52fd8722154c19183450a214bee1aa8d3aa5f30a4c14a8308a5ef11b406652f585920462979c28d03394bc6052805aa5db06b49765203a4060cfa977cc990db94bb60ba8148a5d708d434a814c83f707ec92f52e9868a0ef419f52e783364b968d58148a58b0a0c1845293808649e6185800aa4b70c2c27445bf8e621d942df52598572074290ec1b107421572901c3bd06f5478e1bd89d3868a1e161c883228ef3050c27447718086042407d476f87920cca3b6c109019d1dae3ab87248ecf1084193468f82661a3a3afc13524391d6609a91e28e9f0fd4949474789ee1dc233ec2ad0cf91cf622b92588c9704d4325472b93a6480a38fc04b25891bce27f86f281b3115c06c40e7850e039a38dc13724f11c3e24d925a8c3318dc30c46df826a1c3a080c1350201041e09a81068c6718d431946158c6e1852055c1390155029e09c80a68b1318e42c440d5826e0352069c13701a5035e09b80d68c2f18dc30b461b8c6e186a309c6370c251a0e36f86828df31cac38d46d18e561be2346c72b0d191afe36886be8cb71b4432d46538da2194a32cc71f0cb11c2e3ac870a8e131d6438446b78eb21ada38bc76b0e2d1c463b587108d8f1dac36347078ef21c1a38cc7850e311cee3a7875e8e6f1d9c3a346578ece195a396c76f0e7919463b786508e4f1db439d44db8e6e136a266c72d09991c9639384cc8e471c9426647218e46133236dc72109990bce36d82f28db31b6417952e38c5a14d427a8582a5c30c2c8c0411b8266046a054c1390151047e099811ea2d714d48b5529187e64a4296fc4ff02cd4a3e0a0928ea4e304fc9385273861e49ca935c13924d548e631c9238a3d70a048f540bd828202f205bc141016d02d60a080b48177050405d4115827a0452191c30b064502e60a080b8822704f40894111827a044208bc13d022d0e2e187838a826304ec098412d827604b21fdc31107f50fe618883f8a51314fc1be432186160c821a0c30d06810cf6186833c867f0c3419f43fd86220ff21c3c30f070d0e3e187838e81d304fc07440e3827e038a072c13f01c90e261878388871b0c3c1c64155828605528d1c4f92345054e0a1815282b3050c0ac412b827604aa097c13b025d494e0a09288a3ff0c2c92951fd858a47f236bc2f30dae1a963b586a48dbb0bcc26691ff0db94b760d686908da71b4c17952db85e61b7c36e52d980220d0a96bc041015a01ca96ac53b0a7a14bc86f516b8a7214b487b474b8b3a167c8aa41f189b645ac3a541ed83da0be40f852d387320c62968c53706f54b3e96783fe8d731e1435c517d8dde1a4a348c69102911cbe39784da8c8319041bf846f22fa0ffe18883fea59f11bc8cb52ad89ee4ab28bec42b22f946468c8837e8dc31bb43b686e0a59b0d24965d23d065d4b2691d8318a3ab47540b352a189fe4a82963c17302c9)) (q (ReplayFast.packedGroup 6 0x465208dc11b24c550b606a942b8ce2497aa14c4b905c2047aa13c2b50c2d30060a0813f02d2005c01f8c00a84b0ef404c4c1386aa0d24609409f838e056204ec09d0002027a0e9c365001e0cfa0e7c1cf05fe074a2abc39b0aad468627683cf23414cd629b93348897035c36580a8888f112c2678446a84701ec16e811ea8430fc424d8722a53f0ebc94f541f88c6116c1a041bf838a06fc18441bd837a070c184528585864a123a0c6e90e81507602483d50715506e30e86068c9f193c00f5419897a0f8aa0bc3b1038e01caa0ac6f1065d504e193838d0646118c25e84d4a7ef12ec9fb541187360c628c5c39b23160c72a07c15905020552a06c18302ad502e1aa8318a813029400f54078a8616442b6540585b61b72087c245021d500e0aa82bf02ad50062e4845f0bcd4ffe1a58318a7fb4acc97153fb897a13041ff53f989060ffa36bc6d702f14fde22e84d4a7eb0f341bf53f3876e15ba9f8c2e702614fbe10882b906114fb614c80f4a7d70b0c31353e9a7ce16441ed83df0436131404b53e7841e16429f2c32f27c71abc3a053e1898604aa9efc45b24f94f761cc837aa7b70b9c25f80f302594f661628114a6af171c9ab53d788be17928f7c28923dd4f56299819aa6cf0eb49b353d3858e15a431440e388da038a9e8c21b01794f3e23680e4821f043c06353cd88da179a9e5c48307f94f261d98322853f01d4038821301750a7606780c90506476212ac29d05ea0a7a129c25505fa094a95dc6050c0e122414b5233a5760cba2bac391077a0e2a0ccc5510af215d40cc41f189ea07c28b7c58325664e7a31fc63f02991d8637487608ec716949198762833345bc0cc5251a4a20c6a9e2c58727894f1e1de832ea78b1444969855aa7870ebc8ff521989720b8490c53c189720b8436e53bf8c0603d28dec4ed237a1cc25e5c48701ed2f265e58bc8a77b03c414b53bb89ca18140798606a77302b401c467f8c9219fa9dbc17302c54ed60628118a7670e641354a8995122bdc03e8978a76313e40b153af89fe058a9d6c28f22f14eae2cd84daa75313cc34e53a78e5e467c0a553a58736466a0f8d2e30b3607c29d1c043021201d29d0c4f1065d45ee1a4917aa73f13e48b8539da34e468a9cdc00d216d4e66025848507194e5e02283af07152f2e2a9855117954e5600c9244a37b1cb456e43578a620d5a33cc3c92379046e33c868502354e4e147819ea37f46fc1bd539182de058a135c53f04d54e3e351874284d709ac1bd538d89de45c29c5c1ab271314e40cd53878d5e0cba9c2c1e502c54e0e0078340a70322649bfc8a90aee228a9bec1df02c54b96972819ca4db1ddc390526ba47249b4935537ba44e0c6a2dec5bd0ed21cd29bcc38109154dde29f919aa6eb48c40a451bda37a0dea9b9c54124b54dc62a08778a6df150c02283b107151a460d58690a6434c840b1536d86924b2291dd23b065d4b26964832ea2f713c48bd536b801a00ea9b4c7070cc54d9e2a1838aa6cb09fc2f241138226045c16080cca6c70b140e85361841e163a9afc46308b60cea9a8c35b06494d2e39b917086af0f340f18356a68f0d142944357a2e245dc38092b306ad4cfe0508099041a02f2744c1df1d114cd61e3837aa653077c34e42a98552185c3bb86d4a64f4acc3809177079a078c1abc35703354c960ee8e88a6070b9c14b52ff88564bf620083faa5e70c9c20085a4a5c3121c1ff52d383424bfa8f1c399269547362c982ff0c55461e1889220a16f0c4490f507f857e0824184416184be0582744d1710e6245dc8b28e01833606848c381549be30e841cc8df8992745c426d87010d5e4d4a613d1cd08e930961e4837a8f0b0d2c69f476586aa4b4a347c1a125e515fe14081928ab306141e5c24102ad0e5607f805c835f061c1b2852882ef05dc0d784f522e2136c8bb870125661abc7c38e01072a066c1ab83cd264a3e0a1cac1df03c6419c0088e8284d71564382417784d613d426d86e922e21c040bb8785035e0e541bd9289078e11bc9a3907c872b09ac27a84db0d5e45c438081770f0a06bc1cc8e0120f90d5e1bd85530b0109ae27a917125661c048bb8177035e09ac0cd819f03620a341ab837b25120f1c1e6846f1d1237b497084e50c190d5e27a85530b020f1c7c1426b89ea136c35791710e0205dc3c281af03be380483341778f0a06bc27a917109b61cc48bb87010e6e1ba43b2817704d60dec94483bd08de0f2c0cf8357051a0e542bb857f07fe10ac12f85c08aff419485b906a879713d48b88701251211bc26d86e903be4d1c832426b82ee06bc1cc8f8082ef13d4398916522e21c040d7826b02ee0dec1ab83bd073a41ac12f816682ef13d48b8917704d6066c0d892b30aa616042bf83bd079618d41ce83910f0a06bc2a38c931be206bc2a387850722324c6128c27062613d41948177089a1a3a649cc93266a0d6c3474c93a53e0cfa135c785035e077c649826b081e1a3a3c2c1af0f0a41fc84347538c861d4a83fc4f5078e4c6483f917109b61c0435791e28f0b06bc83481df035e13d426d86e90f0a41fc1cc931906ae0ef484890b78a064c0a3c2c1af03be13d48b7819b036237bc3989165189e3a2c97081df22de066c398872d22e21c04270878521220d5c97e839102e6499c6a74c4f84be468a0d7c4f5035a45c426d91770e02) (ReplayFast.packedGroup 6 0x50c41ea94b2a643092c8e38157034205a49904e0183be3802ab1c59f21d942e627a90b8aac30a149eb433d868a0cf2aafc54509d13d962ce859f1ec955762ce8f2ca31f14c48c7555b856e0942aacc06f077547268e4855aaaaf14b45b35555835a066aa9cc52d09f254e2a85c4ed2a155156a2a8adc8e27314417946838d061c4aaa9c3d909a9554622083d90685480e34b86e90e06480c18c554f89125202aa6c2f90399552e29b83cd09da465aaa4c53709da136aaa3c489071907c629a81f0aa8b0f349465503aa060e3a1b1c43906c60d02aa1c4390681550610d8219007554fe13f85e6aa7b0b9c096553b879246443b755398b0e544aa9bc7090e4954ae2678130a78f13c4a955199a78e4662a9ac1b12a5d54ce0b7946c8d3705bc34d9390aa5754ac3975531842e02e23aec0b9006d1be637c877e8d5319dc3c0417b82f61aa43ae50a9874a4a626fbd0a9036a37daa97c533033954b60c98152aa57462494c55298b32167c8a9552789120e3a91dc34b24755496813852f2041548e2cf91488e8f078c1e787468cbf197c041552189fe13c4858551f815a01baa8ec2a70e79546e0b7946eaa3305bc56e523ba4764ffa6a8c3491aa142862ce859f2141545e1a5832ea49300e49248036a9e353c42ad530589e24c12a8ac46b006d544e2c0949b27215446296853921a911ae07080e508d600eaa87c11500dd543625e8490aa1714dc39c550982de05b467d550782120322a82c215043601caa81c3d309a9540615f81cca9ff13e474d54fd849e0b0406441d98a6e0762928c28308c24762760c35524a13ab67568ec10a7a3a92928c17524a153ee09e814100dd53661a494d8a9f30bfc16082bf29ef02ec03754f5856e093a966c4f125994f0609993c0a9e705342ae94f18e6e1a52a77c5390e7153b607894e8a9d70ed403a54e98576045298bc53106964c5aa73c52d073245b293ed27d071d539625f812aa9c71a1408f54e185da04c2a6fc52d09b5537609f813d018d536e21483fa839307240e08308a9b30d2c67d54d79cc614fc72e54d5a3125282a69c1df27214b3e21592cea9a311942ef54cf8a7e0dfaa66c3492945532e1fd94c707f9532623080cca4830d2c92054c789761122a62c48329874f7c1c754c188ca0feaa5fc4f3297b05bca5dc7390d3252e6351814b044205928f1c00f06ca0d023b1c43f07f516960b7854d8476052a2a5c53123c5152611d85a50a920c7437586e70d321cec2a5814c8a9315342a487628b4b1cd439c92af0e761a642d28555029952de298934e9d5b14ec29f8eaca96b13c41a4937aa5730e6473451ad851e06b48d692b8a9674fdc1c74ecda96614f42998ecca9673ab42978ea8a96347648ed8461067552be10781e8a95b14fc99253c18c6a4f02991c13726454ade29692b6833314cc0cc51f988ae47e23b5c6390ed50fde09c83f6a8e704e4a394ca989e232a290cc133243146f629691bca63314c498c46f780861bdaa48c2712921508609c9420a827504c1c554ab8b2a168a993c531264d2b762768adc82ef14c40bb521d8a6248723a7c4590e9d510e1d69442a89f050ca2754a984ee1c6a9eec53127b94e46279939082c313f40b0432d89ee0cb2995c4f72655192e31b864aa94f16a49f55427894a509aa2ec54328b906462108324831f0644181818ea88f0d9ca235449808a5122a0bc045282d4f560d893d4a70b13e49c254a58a7e0deaa51c4ff066106be28181ae8e3f0c4438f40e7827e039a8e8c00f23a1186625286188dbf129436f5465858a5192a18c0492861074e28181d2a3df11a48f753cd85164f329abc45f26ad4f3e14593cea38f050c8e354a186aa0c6aa4fc3cf03ca4a82a4ec2f90606098a2e0c59b0b81526e959869ea93308240f45497826e09dc36a5495838e0552a49c30305fe0932a48c2df08a616eca47c15b01ae0984362866ca91b14141b751f981ae10348fc866e92d3129430d43f7840e0fdc4b4548b892e184a3b5c3f70ed648e2a44c045071951361c8831d0dd25132985c53903be4c2c9cf5487887e0ffaa42c7530b05520e18382fb03dd170627a862d0b8152062a1804507620e32a3fc41507f951f6187830b076903e609d813d01f2316a9c6c59d271919fe33f80aaa8f7061c0aa547384f251caa17c52f285d51e60ea8096a8ef0f340f1826aa8eb004404b5473802e080c93044318e461c5c21854718d464b7a991c2732646047aa37c4ff02c951b60d58148a637138426f800d243d111625d844499530d2498d4c178506030c23380e8981732a460b816f181532a60b68175195151ae0f185390b0151a60768116a8cf00f405d546580da0462a31c213017951862338422a8bf106c26a545d875a0e3295cc533257118fe26c863e8a97152c2d2545b857e0932a2cc2c70412072aa2bc5410c3a182aa2ac72d0d25514e1888778a7070d7c9c154518802033aa27c1cf10e9513629c84daa89712141ff5449875e0e229adc54526b54f7e1ff93df07f9511e2078324a88b13b4296872ea8874d9ca20c4bd07194ade276917125664ada367c2d305221b3c08f543f8a060d74294543d876a50ee0a0813d00e150e629a869ca86f050409d830705f650d60f5809ca8670d141975431828204ec00883d501311a6e34d8148a85f18442cb934ba69615728cad2890a7e))) (q (q (ReplayFast.packedGroup 6 0xbec95286072a4e0a5a55fc001060e0c040e5831309a604ec09e82fb157e055c1258c97084a32e42418bcb2c3132e6000813b027a0c0417d8c8e992f0c1464b8c8928a60fec2e1960a992f0c0417d92ba9913000426984d1027604f418082fb053255d407a848e957f0c141838192866f0c4c03283b706020c1c0e881cb157e0c3c0a1856109a6050409f8c97007200dc0058c89030e0e14212836f28a60cdc1ff4c97828630642b084d1001e315c1f1871f1899323e14c80f518993226187814300160e141fe8c5698330c3c9324abf860e0c040e58abf0496537255fc1a118ce318463b83178b324c2a032c31303420e440a0813d027e019455f81c7287a51f464b8143191e306466684850906312c00594dd019249548f58401007e13a41a284eb062e1b948bb8c89197232fca178cba98330c4c14d8cbd18320a6c62b8cbd81f204ec09e830105f64a52647cabf00ca04ec09e830105f6333465e8c8f01f20a6c94acbcb052d0a6e07c84d309a204ec18082fb0535323e0e38313287a12146264c899912323c2999296997b0e440328abf038e51f4189943d192e050c09e813f0016032437b8401070213a4a1b84eb0342004c2828503252a32f465b8cb9181e1674a6a529598ea14cc18e86e50dd245dc26d8231033933361898c571833134c09e813f29ba032412584229827304c60c834b1999325e26984d102760c0417d83830a8a325a548c3cf06964a524b6ca91252a2644040896ca52b050409d9294957f2afc1808307039a0ec4638524998ce51dc61846f789a6134409d830105f603e437b8296992f03e414dc6f705352afe1898377076e01941da81c707220ddc268814102760c1c17d81eb157e025c04e801107b52afe0d08305060e325c924818b157d325e64b947718692afe268837707c20c1c17d81eb060a0c04b0e8c0f193e30f41e681e502da2afab0ec53f28ee4c466018c3903be4c440f0524983424924007800d19635874621947719615876633961ba8ee30e4135c1df078e09aa924c141027e4922b0cc29701f14d46a55935109a952ae20e84d48ec352843b094aaac2f0a241088192a4cb00349325271850e49c2b0ac46525ed584e1a4923eac230e6c8c6560f89760ff2b06c0490141582e2f293d729811d36233874cac130c9c1b756079d320f1c74b542b82a216ba069c13304e650ac069560585ee0bd41265603850602fc07256018a6a18caaffc323084957f60609270a48f0c3c923435986560d624a9c94d1296065c4a955fb89ba15aa271c30f09c60c2c1db8570abf30bac13147d38fa61f5400555f7814202e2afac2e304c557ce10981ca8df31be430b40ef81de002aaf8c2e304d1208617a8262903f207c410800aabdf0aec14b55ed80ce4a3aaf5c069022d27462be89d0abd3051c7fe54b984224d8a90ac2c102311ade0b784f306920cbc37686f5233e52e20dcc2010d6e077c0dc427b84f648529d8c1df2761579e30e8a548bfb4b8c31685fca39347240cd55e58a0613a23a6c0c301c917f62fe87730e99578e15195e08c9b19343c655e184ea1b4aaefc0bf022904ae262808d0255577610d80b8ab8357041fd55db88d2177aaecc5af08d20a142f255d780e2022414f55d58ade15ac1638626a9871374a6155d388b649f2ae8c45b09761352ae0d5c106491546487944f0aa22432ae7c39b06f957361738298ab970bac13255c984aa571e14c82e701ed5716003810901ed570e2788330ab834fdc1fe55bf915e22dc19588bcab7b03d425f80faab770ebc19155b9914621942a888a4a377077c8dd94eeab6f092c0ab537589e64dd2adac10929ed56ce282909aab63140c28290f0a5034a0408f532385b24c8aa81c0452a054db6278936cab5f127c8fc476b82721daa1fbc63907ed486631a921896cf13f45b3557d8a6e55f2821c3772085557e187955ea98b1514a6241058c6e0412963c4f3258d55de2999576aaa30044aa843638a0a0d8aa21c54328854ee600693b8aa8f012caa355278096549a8f1c50323c54dae056936aab5b476406655ab861e004493255a9821203d2ad3c283049d569623f838ea3270c348c955a3899e1232ad0c2b9052d53be27694eea6eb05bc9ba559f846a034406652c1861a4b02acec18702ad561e26085c8a78b01241ea801127894b661ea92d8a68f561c9a351f18c3a47c25b3c25f263d1cce5b38733065d566e30e856ca68f13fc3779165065e4d1c9d755478a8a551aa93c5452a4d492e92580d68bf318d431b85f8ab33150c2c75597ab2e446429f90d8ab2f14f429d90d0ab2b3e9c29e8fceab2713e485952a5ab0618749525591a34639d2ac7c2170175563629f853b1f6955ae30e956aa68f05a49a3558b89ea53baab5d56b0b5d562601e8039042e06322e0c4f50a6a1702ac3c5850b0156160d0856eab07187430255818c3a16baabfcc4f1ce955f629c90deaaf7123407c55798a6a438a89ec5370a6a44f2abbc53d0a7e44f2abac0f909a9410e29b8535208555ce1cd81ab232955c61cd8dceaadf14d429b8fdaaadb16747d0556b88ca1092a78d4f1029142e627c90b8a15713e427a90aaaad313e427a9014a86310fc7f253c5867e50c41a151ad847646b233bc6770f191da629693c48b831cd43b485c0aacf0a3c6aa54d5a9aa5112ab2c52723e552ce276906aa863) (ReplayFast.packedGroup 6 0x1bec634430580220c1a09fc51f1862316c269846f008e30042d08305027604f4180813f04a231cc0648c0312da2f2c2008c7118d228f463e451f9522147c6008235027a04fc064859918e6316c20b8b6118d231c41cd831d0dce1cec2d14a918802305428fcc4d18ae147c5b08a908a3f30042d083050602094428f8c5a947b0e6c29d918c8a3f304c6028401147a01e40a88c0d0dfa462428f831d181e31a228fc4d10a3d3036638815109a2303428fc3e10a3d301609e813f1809305609e813f019130160648c4a947b04f409f8c050192316c51e8c1396c231ca51ecc05147a303e20b8c72947b31c4200804f18d20edc1cd831d0dca45dc380813b027a303403e807f147a014414d8c66981b52946334c0598021684182830104a12d8609d813d16c1300e24284d2980353746254b61890a012c07b46fb8df60542399c52d0e65059627e816495c70aac9e04ac58c6a1b72269c13b027a134a4cac0a513292afe0d5937493bf2aec4b7801913bd2a6e5628af901022a2a19ac3352389295e0d5863e930b01ec03f8a9a80cb050409e94fb00ca01c24b6c13d027e105c0644963875a0c8a3b0c17323791bde1ae83248c07180c27445bf89de16fa28fc141027a261402b896289a7011c07b433983c607c214dc53f0335054663081510536068426882fb18e2319c636853f09fe134ca4c83dd186207741e4833889a70a6c2688307828204ec18382fb07b650d219cc001028204fc0cd8a07132a1ab4377832f068a006401c8c04866f4c1c19ad167263d054614d8151034213441828141027a0c0418382fb07b607aca1b84d3038e0cdc65a8c9f187a30ac60d81e514ae26540298334866f054426981c709a20a6c1ed9437034231c419c853f060e0bec0f58141027a306c19b8c39183e077c52b805313290cde18382fb03d6050409e813f066e066c52b8a07132a1ab402986ef22ca30a461793af09f250cc60044d389a20a6c1ed9437060e06840a0813d060207440388391066a31c419cd61b28ee310a19accb119690a6e269829b066a1bdc18382fb03d6050409d947518610cd6268830105f6329a14dc4d3060e0bec0f5814102760a6c4b6947518650a6e17d84d10536141428184dd09a60c1c0f5815103420c140a0813b060204fc0008c310082011c04e81d1052e0ef419a833901f200e41fd846f0922064c200860702ae18742b482350646319c602851f195e32b465187611955147e29c81df03361ab435891650e064ec41bf8173199d0a6e269851f053625b437bc04718610a6e14d8301060e074428f84d3061a1bdc0238c468def0544268813b027a03dc9b8848a8537147c18681510286010c4b6829b0dee002a14dc4d109160a6a4b6c13b027a0c0417d8bcb27d9147e269830705f607ac186815109a2050409d8301052e03e4248937103a230cc020947489a713442698505060a0c0417d82630a3e0a642e480f9087e122a28fc4d3060a0bec1318505061a054418083070a3e10fc4b68abf26e2074255fc4d1008630524b6c4d30a0a0c3418282fb04c6147c21f86f724ba054237bc151028613a400084d1027604f418083070a82074437b93bf0919147e28285c889a70bec268833700f20f8418381eb060a09a45488b6118f6097c6304337860a0c0418382fb12d905460d08141027a0c0418381cd039605440ca830b279201c4003804318a6150427483370a3e0d7428284d3060a1792548c3cd18e1147e2a0830b09d2134c1b992690a2e57ec30e851e92db078c0f28c9e8a3f32046468c8b197a31fa19bc141027a01c400093c9060a0c1c09f836b066d07be29c929c832b320c0a883070602072c0e681a1060a050409e813f00e20004003800900860104629854109d207bc0ca8337831a00da0cad48309a613441828307032a0dd428f8c1307ba0cdc61a8c03188a31246218175078e2b8a28fd48309a20c1c282859107c257ec30e851f066e32dc4b68355181e30324b6ccab19aa32f4669451f987a30d4a6b931083df0c1c18081cb02a2050409e8071008200240e6804318a6150400384e9290613ac64181a10a3e32e42378abf0c0e15ac14685850a06134c26883dd06e207bc29b8a9118360dfc37f87050e92190c2c081e512d9306e1e383cd1885303e6078c1d183632f62ca930a957f187455f4c15891a1bda28fc141027a01c40218c530a8200240038001027e00e428f803683df332c62284d107ba134c18382fb06e230541a581ef066d32ee0c5852899730c1c18081cd03960a6c2a091e52b062afa65bccb706aa303a34dc1dd0d35320e0a883070602072ca1d80431905314e2688491053505460a883070602072c0e683b3060a04f4180813f198a314ca6e80c90832093a653c2972af5325e1e78332870b0d2c27f92c882a30544180830700ca0c4c1db81cb061e050c18082fb0016491c1c29618957f134c1828abe991300744ad496d991e30f22b0c0f7052d0cde0a0813b12d90546180830700ca07441828c89066e0c4c1db85610ad2159c0a884d30bcd32260328313076e0c0418381d10ac215a42b3833702a20c3c64481ca991f14e40ce4a91994e30345488c389913134c1828779157f14042f14151860e0c040e581d106262afc647815129ba325cab58c88992f1474a294c8f85f6000409d813d0602055c1258c8f0602)) (q (ReplayFast.packedGroup 6 0x19c7c88869032e22b414c91f10b26230c2bc88be820f000c01b8015020e210c3e1883b0fda04dc22b82d700ce035c41b8675055607d41798c5104be3162083c143020e1f3c3df87c902b6019c3e381471e09041e0a1813708ae035c33786750d82041c15585570dae056c11c8f04820f08f40a3855703ee041c36bc86b00ce1fe22abc86500ce1fca083c15b05ae1c4a081c04f019a000c01b80150286234445c88550fbe241444d813703ee056c16b8103100e019c43e81470556325436b4103855a128c0838c5123a6525a051c5d90516000c144803d006e176c13f82850ff60c9c1b780cd09aa43242d785a109ca050c270826d05fa0c0c17b80b903960464a0e83d90686366425d82970c1a239c2ab80a3117221f408188548aaf1fc43fb87ed0207051c66940a3802a127c58c80a302061f2a051cb19000600f41a28037014600548de91bf183a155c77051bd893e1f0c081c457020530760a191ca91cf0c9c81547fb819a000c01e803709aa432400a85a1028609b417e83030ff602e40e5811911ce0c4c8de8c1d1172472c43e4c1d82863074ad787f10fee472e0a38ed6983b050c3e587c7028e3c32473c4e509c20dbc9e283b68ff716bc001803d006e00542d0826d05fa0bdc027806b00d202b490791cb183a187414c87fb10aa1f0c41f88370fda0aac39e47fb91ce46fc3fc87f7043e1fea8dfc49f16321cf48df4b19854e0ac41568b1891cf234445c821f11cd472e0668015062646f48e5889b23d623428e5d1cb0fe61fe48f5c15b1db1472e24f95af237f1f2c3e3867d828e19f28dec8550f8656bc3f651b985fa11a426a828904fe0a2c18182f72bb618ac2e484410982130c1b7837303d60eccafb80368da718e410286d2a31712cc25c8938a27b050c05f824c86030c0486fc4bd09820ffc7f14301a1be3de41808fe2a1ef0b940f550df8006001c75c84c3014212ec27290df0c1a0a347d985370006001c05081d5033e1ab48b2917709c232ac19f8fcd09fe4b7c1179170a1bf130c25d90df21c7001c12a82e518a5437e26184bb000e03f47bc4eb983da437c00184e121c63ae4655833ea1c73ecc0ee83cd1131437e0f68fb303be0f1c44c508f829608a4398507f98e2050cb0281ea9eb3234c19588c6998f082c0f44cab9fc63d6426a90c9211e3ecc29f8f5920fe135486484011f423f3427f81431f1a099c1a2831306e20c6c9658cc70dd20f240d081ab09b639b46e9822f19563bac062822911554326b0783fa998f0c6c66386e522ee08940ce508f9f82105c775507f9eb23f8c83dc4d520af000c270843b068612f41ff4f5988c611741fd8fe29e13050c00a8019002e22bc41f8e3d8a4e063a663d22f0299101e6638406983b0dbc60e83b49c23050c7828f091a0a3c3c1aa8173109537be1089204983b135400184e509c20f4c60e8c13068536660018007024603dc05080f509020b9415e829899ab23c42be888e99a7001c0a18ffd196e03ea667c547036a0e84a274ccb828608446654ccd8286332e15c81ca998b08ec7ac4cbf84ee035a65ec2c70286159410a81cc997308ec7af4cb7800e572265ac20903d532c60d58e02995f0674656c6ab233e4c3a655c0072a3d328e00382b72b91327e10d858e98e7050c47189130bda31cc65181b5036241ea639c143193e31cc84f46478c8e185a653c77f0d02498a651c1431bea06b470a4c9f9c7a0a3c7084c8da0ae06b48114c8b80a2014c43a4c83914a24f42bd891c990313940a181cf0ad608540e54c7f9bde31f60d68e0e98f7050c63b81ab21be0e6c8644c77a1060e6c8474c759c62424c0d590e698e706ac87b4c718286524a636cd5d18d3097c6cc4c6785fe0c0c12840e185060382630c4171855317625e84d498b706ac9874c5783560532629c0f705760a62626c4f12c25312e682823b1a292d862608b60989354341ff4c478622479202fc00f061a050ca3d818700be31161b2800f0075310eabb92d5227a14c48714c3d851e41325e4cbc9165130e627f91b9275d30d627b94de80cb0194a554c3380ca4d42618c0652ba530be032927c98570194ae04c2980ca530a611c0652ba109ee032827a983f0194aa94c1d80ca540a60dc0652989072603281c8982b0194a2f41bd80ca06f20dfc065037d304e03293f6981f01949ef4c0d80ca4fba602c0652825300e032907e980301949a14b6180ca4c5254cc06526792a460329336947b019497c496d80ca49fa37dc0651531135603284d48613019418446e780ca0e7417d80012ba20e3a2d1c63505b6497a28fc06b28c513be9599177079e078c29c946b03361614ac244d38092510a268c04702464cfa183c4ef255d0c1626c918a860311ec1ff42fb8a06472a0cac43f25c10546296957c82831e840ad879c827f1c0c99a413d8a7e46fa09dc39b251103e6200918c80cb03e40328c77180a105409f40f9827631c407c8391028204f4634839b0732308c63a8077038e065207cc0f918e204ee6098c5a81f303e41bb8151028204f49008c5a81f303e4183924881f30c1c1bb84d1060a319c0a0813b05f603e423792890e0a190c62d829b008e51e217dc14102760c0417d828d052e47740239424860f308c633837702a2019463b81ab18ba471c625413f8842315a032c13f184601940218c5a80cb050409e806529f6) (ReplayFast.packedGroup 6 0x23e442583ef11cd23e6473801d00321e5a473cd070286341448c884302de344a37cc4e100060cfc08d80a30b9e1764144827f11ce1be447c88430f2e00644fecd071233097c68b491582de355c1a48d5891f3050c1f787fb1a2621c60b78d068ff735346a88d4a8df30a1413f88c7115e1fec14288af0512212c05185d90bb6050c17e830305ee0a5c14c86f90c3a073443846f98bd222bc2d085af11f61094157848711f2125c37c847491cf046c0518289050a09fc145826d05fa0bdc06680c70832169c47383ef1a51239e09b8843107e214c425885f0f2e11641f386370032035c3388723043e125c42393bd10b5182e429884b065621621f7c017003a1e9208dc0a30b9e17642ed8289050a09fc14582fd06060bdc08d80cd018e10842d3860b06ea139405e810900ce0a5c30383ee8c17031c3e787cb0006001c10f80bd0fa6042414b411b8bb6000c00384e5050a09fc14582fd05ee046c30587cf0f96239c2d384d5043e1f4c14b829908f61812473d0c909a9182e27080030bb61764051811b122a0cfc2e7814305fa0c0c30581cd039601ac47385a7299504061568100847b20fc45787f71172007411e48e789ca16442b5460b8236176c2ec80a3122a173c2728289050a09fc17e82f707de182c14b84872682169c302460b85ee0bf413f8285051217642e780a30bb6046c48a83ef09ca239c24393410b4e182a1f7c29907de22ac41f88ad115e007448c89fd02de31a24fecf91051e358a1f7c3ef028627f443788c511be051c00e8b199aa6097c6a349fd93fa087c3df49fd9232051c10f886a9233050cab38d4891cf176c2ec80a302362454144828504fe239a48ad07b06e5239e9a28e1111ce20fc457801d1a05239e1f7814710fb21ac10f886e87df239c42142a79076051c432411b8146173c2ec85db00061384144828504fe0a2c17e830305ee046c28f84d5017a02ec03482a705ba0d0c1b983ef024621f2482c32b206d21f68078d030f7e21e612f8eea8f7f210c00e88c687df028c00182f7060602ec00380d285bb13540018007020d0a9e26a800709ca1f2c3e187c7028e0a9c26184bb01ee0a5c3068cd2854f1f74001814309c20d0c3f183730fae0cac7c1411b8146173c2ec85db0b42000c2708289050a09fc145826d05fa0bdc16e8323067e57fc2d7811b0f7e0fbc15347bf8986110a1f7c4e100060cfc19183ef121220c21f7c3232b7e20c43df83ef0232019c43c411b89c2000c19f8323088e046c08c80670fbe2414adf8879109621c643881471c2121e60a189150656214c43e8878922b050c42c888110fb00740a38d1c8fbf000c270833f06460a9e3eb87db0fbe1f8c3ee831506563eda08dc4e100060cfc22382a710fa046c300829890fb1384001833f064621f4482c90512133edc7e383551a4924160a1884b1f323e0c0b68d2490fb1384001833f088e0c8c1f787bf106338444258f990ffb05b468042a7800e03dc14b811b054e56fc1f787bf118e1fee10f88de8f7f1fec195885312061efc48a47fb90b2248c48487bf803a0c54ad743ef8ffa202c1958802854f1384001833f1e75046e00180070f9e1f6c3ef87c10fa61efc24d82d9054e046a16ec0a30bb2176c001800709c20c0c17b84d501760dcc1a181078986034e0f580a08147173c2ec85db0b42000c144828504fe0a2c13682fd0606005401b803d09aa129c05185a70ff6034c1b78313063e10542108447020e0b741f789350fce217c2298f9901ae056c33688a50d0a483c045807910620b6408f43ef800600dc17e8303055e21f41f787db0fba12841f288a1120a186c1d587090ef924160a185470a9e15542c981cd13f922860a1804f039604643e380570f7d21f60a182fd0606246448484a107ca21f430d877d0e120eac02781cb0232220402b880a90fb050c17e83030a8e153c2aa8593039a2d321f7c137002a09b417e830308a63e6406b866f0ce21ddc1f784a1094a213c3ff815b02322254056920e87df18dc391861b0a8e164c1f7890307d224321f7c3e507de246a16ec1430f9e232c46c88d3119e04dc25083e50c6e0abc22987210eee186c2a3854f0aaa164c0e68b24820f129c00384e505fa0bdc25e84c50c0a0a6407e81150aae041c44688cb0ff2236440e84a1056a0b7408d4107800e03f443e81068aaf023c90741078fe6229440c82b5094a0b6408d40d3800600dc26a801509c20bf418182f720ae47440838425018e03fc482883b111a1f244528637055e22841a184c507b202e440c855705b207f406948a1914a000c00384e5098212ec26186051142028445485910bd602e4af695b900d215c47f6490581fe415c001800709ca2c6426084bb098618140508299017203f443e814312092c6607f9057000613940a184e1068612f41ec80b90c0a57b403493a3053221f4482c8432bd21b5a43ec87d11cf087c423487d82b6403a3fdc4d5002a22ac3e5883f020e222c39e88bd2922230a39ec88b09821b0645b857d1185041e181810385ee07aa051c5db0516000c1448037002a173c2ec828504fe09b417e830305ee16bc06687fb014602b490781030d82041a389c7c302b61f22360c04f0006001c0a180ff00ea073430e8299047a0ab439e87cf0ceb087c3e9423d8f9654744564107800600dc2d081071156222c41f87f702b6)))) (q (q (q (ReplayFast.packedGroup 6 0x15e44904c51843e335248cc1eb09aa30847c88003000e139405089190e262a4423b94db08f6189c06395eb0ad655b47d08e5b1f2e3e7427a83569843130c25f891987fe1c4e21180cd1e350506069800305120a2c01b8d1f18a20b3c13f920f028209fc167920f183a0a2c1448201000600dc28480d30146050c142826d05fa0c0c1f587130a422464455888d00fe33f411d8cee9233080c0a1891902b6224422c80d7248a19cc02786a703960a9c0be4713983a1c4c451815b11ad3076467815b11311c4e389885b8af62232389c15b0aee22a2100c7130f9d034e16780a3000613841458015040213540698c210fba1e3c00d87d7183a14843f2885b18a3000c003830305ee49ba42dd20f0af6216a610c20109aa034c00a82cf0146000c270801707de1eb460e85210f6e15dc3de4c1d8bbe0dcc418c4410685080600a82cf05120a1413f828b0baa117c23484650bba585419283fb04020074418420182861f3c1008f1a81a70c0c00a80bb020e0b3c0a180d3024612fc1ff900f02da3ff2069c003000e0c0c17b80d2969b0a8c15788ee963315ec44541078006001c18182f7020d24663cf88b70006001c445809b02b601fc678485b8f92005c3ce45db9abe08ec6a342cf8512176c42d80a31632177c167828b050a20fc48c85210fcd246600189188bb72c641428289107e028c13f85da96330b3c1428289107e028c001828b08d2246601e891890b70a14144883f014609fc2ea85db0baa0a2c0018289163200f426a88530ba60a1441f827f0146001c272814309c2218c2e4844109760dbc1c7885b164a0de442791b9063e217c30280cd0bd63bb2592cfd704763e1258cc2cf050a0a2441f80a3123127f63cb8003006e214c0038813013201f467549198286239e68e823b1a5d1f9e42e88530aee218a167c285051220fc13f88430146050c47387e7059d242612f8f988fcf1f9c05188e70bbe0a24145827f050a20fc2ed885309aa1f0c18182f70986218c484884b0a4215dc42e4909802a000c00384e1068a0064294879701a6494a473c28b04fe0a240518285107e1f9c2ed84d5002a1f0c001800706060bdc2e988a10882130c1b9884b00321e5c06980ba914313842e445db89aa1384ac385da8fcf0054144800309c2117c23484650bba212c1a0832512120d2c1a68fbc8bb7210c0a184d509820b3e4318859023716ec7c6823b1fdd028e144827f0bb6173c08d82cf0146210c26a84bd09820ffc42c87db8b763f8a2ecc79707b3006442540a38236028c2e785d90bb60a2413f828b06060f623d7c8d70f0315e444643d987b219d43e743d989aa19d437c80170f7e1e841b983d901751be60a186f91a5519d60a1867518da1be668e816f1a3d19d60a182011efa186e0ba8f9a840305b410042cf8236028c2e785d90bb60a2413f828b10c6135425e84c10fd623741ff82cf06e63e6447f801d0757097c69842cf898a20d418182f707b207ac05d88a90f7a056c03d801719e1046e08d85db094e1352100c17304be426a08dc0a30b9e17642ed814305120a1413f828b05fa0c0c08d82010f9e1f0c3c787dd07d60b3c3ed83ab0f8e07340e5806d0766031c1ba89fd0c1f006c3eb43ab8516080408d87dd0f1e0fac16787db05121f0c14287cb04fe1f3c05185cf0bb2176c0a18147075616bc8f387d700362c621d5c289051608043e182850f96051c05185d90b4e03340a18d0505bb3c140b98f0e859f0a2c14487c3050a1f2c13f87cf0b42001c0a182fd06060bdc1c882cf0b4e033445082dd0f8e01cc0a38db885bb000c0038143039a187414c8674859f1e3c1018139028609b417e83030fce18dc15784a1059e1f1c0e681cb0a8e013c30d877d0f02192496d80a705ae01e490787c8859f0e4400384e5028606840a380550aaa01cc2b88df28403046c05185cf0bb2176c2d0814305120a1413f828b04da0bf418186f90c1e210c41f88530f2e0fac10081cb106e0aac0ff82cf109e015416e85a710be0eac2aa8e0304be38ea16ec0cd10aa046422b849b0fda30843af42cf8006138426a837506e60c7c1a188551826130c22b885b1026218c24993c084030a24307885302361e5c1f58285107e09fc42186f9014617642ed80030286138417e830305ee0b3c42784d506ea0dcc1d983430b26073416e84c310ba20dc90788130c7208041558b2510750b3e02782890f2e0a1441f827f108604dc05185d90bb61684003814304da0bf418182f7072201cc0e683ab0b4e187465e88550532217422b849b108e18e410382ce8757151c1d5885e8c1f239c37c811b014617642ed85a1000e050c142827f04da0bf418182f7002e1e843cf87ad1232013c5a687a900e60f940e685470c1e169c3dc83ab855e128430d83750efa0c4c38483aa8c1f1e7c09b85af0f5e187465e845709360a643db87a30c720814167c2cf0c1d2d363d687a10006050c27082fd06060bdc26a837506e60ecc1a18593039a0b7426187b70f36483c3ca8639040a0aac3ce8b2581024c8a48cc79f0286072c3cd8147043e1e8c14b82992a4e24643d492072b020ee248cc79b02860e448f885930f6e154c84c817320d9239e37c80a30bb2176c142828b11ce0334210837491f321d4639890e91cf028c2e785d9051209fc47346f98236028c2e785d9051209fc37c83250842) (ReplayFast.packedGroup 6 0x106403180ce892312ec248533f85c60bac07a533d86921cca33cc5310cf11cce27883cf0e654b1602092c4a66f06040aa515384be527a8a8d1530b36454298ac53727e94c46282843f07fe0fec97ec343097a507c26a52fb887e536a97ccf1b02da3c32976c1fd05560bca96ac325076d035613980d4981b0b94606427b856e09ea964d1e30c62074c22d92bb89821352952c30d2bc94a760228c1a871b151460a831f08fa0e3294ac3b323fd49fe2ca817683d30bd417f81e8873b0f2419741a7834e0e741ae84c123dd49f621b84d4a46713dc0f783cf246549de1d293fea41b082c906818aa4df06ac14d4b7183be4e221bdc3cd0a6e0e6c1bd416396e2058a936c25f258d49962ce859922a149861438192a4ab0d347115251838e4e8a924c39b24630f1c9b6522f875a3eea907cfab1f3214e40ef8ee309da483c7c393211fc216648bc822b2375483e0b786b3a97a4e4411486b2a40f08bc11491b8a3df0194192508f8d421abc8d046938d26423a8f3c59f275941762ce859920b91e168f383490f09479e97d9038a3a30dbc01e51cb8906473a8dfd4fd019946f60b7825f237348c40a5515b874a06d4a794fef8b3a16647f75141878e0c12888c3992ae1435607b93f101f5426602181090ee2464c9f880f6a1173b7c21f8eeaa10f10049a043318662136a83dc1ab252d41e62cf8599228141ce1e48640a0af167c2cc915a86631abc37483311fdb10ac97e831a9e1f14cc0d8923681f30fec23780f89e0b0bfc181824e8cf30e6433c4e3b878e0e649b64e23878e5524708c6af274115d635786e9065e15d418c4e03a10e08ec88f4df383c645e26f6c59f0b324442618c6ef26551d8e20b876297cf105c9a04be59fb210fc7e14bdf9dd62f1e20c93408227044c0644b7180fe007a58cc1092bad2a761ff8c3107f929ce0cb907894e312c458c49bf8c4e4fac16480ce8cff49dc028867e8d9b0864291859085a307449b881ca855318dc16982a88523083c5b8821b137e085459d82ff03e60be433286cd015602a4539804f00a201e403f8a9d14e22f7c262812f28d203ac5f28bc705a20a940cb82910bea2f9a634c027017504a60758128967f09c40ad826096530fd45394667826e127c33343f387ea0fcc4c1821b167d294e52984b101da03ac59e8c691651294e249849f167a03b4529417ba522006c285817a9b730b6425b811e9ac70064139845901ad0f8625e83e09abf21e476c4d598ad651642b74d5388ba135242dc3f508b2216a029c05319b1354614483089a9b10641fd4969856a25a2697c135094a49b430c45258432149268bc455062a47ea67ec52123e533561b3832499a7169c2f34c738ba21352636c5d709a90c1e29f830698d317d423a45258a4a16425f0c2d3023d29f62b1858e94e701ec0fc80a88933126453e8a6f092629ca53ec495093629f224cc49f094612645f04431895210c208ec4b702393146145846d23b130ae01591da984311b414585e2963316ec31941fb8c7207ea48ccb19123243540da8e0a9633422c6f681b120e524660d681ab1c45239e1fa885b84ee4e523dec5af23dd1ebe0a3878f8daa1e0635a81ba8eab178c39ec43d07fd1c4e74d81e3214d1b5e15b82e506111a9e29b81b50742183e2c394f08ab7161c2968add0ab61cdc39f45efa4a203222efd36728ba1bec4b145db8bde06722abc17528aa4bb2167c3c703be470208dc16722ce0a6a083c4151855034e31a8453026e0b8493040a385120a1413f828b09c2028c16780d3020e133c25e84c107fe17242ef85db02361f3c3df85210c1d046e27085c90286155c35380170f961fac08d87e28d4f050c3de87b302361e7a2abc1430aae3e640b6815b1f1a22a42dd889c8c1f1f3c46e88d7002e1e842ab87808bb7041c26780a304fe034c27084c10b92177c25e83ff05160b3c0018289050a176c01b803d06d6155c290860f0ceb1ebc46e460f89c217240a1871302b6222c454811b1139176e2ed83ab8756347a2edc14311ce22aa083c28904fe0a2c08387cf0bba1efc2ed45dd88d213522edc28504fe041c455828b0146000c0a18289007a312cb0a84d4820f041c26a426d8df205061f7860f0f1d041e167800305120a2c2ea84690bba00f433a40d381a6050416786f904da050416780a300060a24142827f05160c0c01e84692bb613542c8830305ee041c0f585db116e2c6445f45db83d6176c9c0815b1f22078c11d8e9e8bb7050c2ed8f9120d63a0c29c8223043e078c0cf864329dd176e0ad937f183909b613f88cf02820c0c17b817d1231041e27081070b9105f618185908283034c16780a30006050c144828504fe0a2c13683030a12174c0a085db0e7a148401e80bd07561f3c45588c71896116406380d701fe19cc36b86a7028e07f40be473d82820a2c13f82850512028c16780d30ba6176c284826d05fa0c0c17b814303d6307439e815b114608141f4885b02fa1a943aa85890a8e18ac0e695b890b7056c4458143054e072c03380c710f11cf642d88d68bb7034c051800302860a24142827f05160c0c17b873d1156233c2ed803d0a42246646b857b03d6223239ec1410bba13542e980d30146000c144828505160bf418182f71a3e00f41b583650a42308448c84bb020e111c90780b9219210a4ae282970e7a314462cc8991236)) (q (ReplayFast.packedGroup 6 0x2c3c09c83f1089e1ca43648b3e836f126c1f683151a2e04e4650815b12f906ce1f6849b1a2d06a65a88b15166a2d044c5844f02b60fb418a849b027232948fd4129894e04a40d98bd116e606a45d041b384e206cc18a81b7028e2d6c4d382d702b632941d441b7862a0fb42d18c9b1932056c3178055133506ce24d8271137a2e6c5ed8b6d02720fc41558147089e0b5c0ad8c950db904a613884a70c6a0b6c09481b7093606cc4c8899f136e056c1558147089e419464886dd0daa0e8c3c041b3893609c422a83ed062a079c4c6815b0b46328431781b30db9079e155814725dd06de4d889a1132606a60a3815b0b4504a616d863504e2129c1d4867707ea006c0db8b5502b6168c17982b103660a940d48a6101562e4433086b903ce01e403d812915290bce1fa84550272129c17986dd0cd2124c5948b9f097e2a520dbc13905b618d413882ab028e4b6c36a85a30f1a1ad40ad96010c66479c0db467784422e4a1d4c13909360fc402a862f0752113c5cc82ab0f5d0ea602a83f102721c9439486490e124bb405383a916a601e403f837707be2e52317c49b08aa18ba130c261133a2e3c58b8b89171a2e1c09c863509360fb402a844f0c5f1c94384870e84c309845908b1f164e25fc24d83ed0c6a04e468b426184ea0aac0a386770c6a09845af8b5d131e126c1f6831508aa04e436e862f210919de4d78bb1176a0fd400d80550e1e4da405542618c6a0b7c13089a91356115424d83ed062a4bba130c2df0c6a04e436a86b5036e06ec0ef80550b462eb20bcc179177e2c8c5d98b63135a2e2c31a82ab028e015416f813904ea1e3a0bcc15304e219dc0bc8b1d173a2e9c5ab89a307da015416d815b003602ac33086c504c105e633b827102f22d1c5a58b391626261c22883ed02b604e42d1823905b618d425386dd092a15f45a484bd168505e615581470b46056c5be8179132d168e832906b0692419a0bcc2db0c6a09c409c801b0b461b5435286b502f206ec0ad805516dd19de1388b3117ae2f3c4da8b97055618d416d805502721eba139c03f04e619dc4ef89e312a2278451049e396462ebc5c581470ff527864a88bd717aa52445b449518ff624546ae815b1626051c5ab46778cee25444f0801713c61fec48a8d5d1aea056c18a8b11028e2d524f1c01708ae278c5a98b0f16da0aac31a82db28e5278e13c82d7291d278613c813713c226044c8899f137a0aac16b85a30d8e2cfa4f0c01d0ff624546ae8d7502b60c544c9495192a225fc4ce89a9028e00743fd495188ae005c4a88b87163e2d745d882ab05be18d4a3949518ff624546ba83151712051c59046778cee28045078a1912a227cc50d8a17143a0b7c13a849b07da04e4155844f158919de33b894b129e25344aa8957028e056c18a90648cef09c409c86771422280c5118a2513ea287c16b844f0c6a0aac24d89dd87e21b7233bc01b0ff624546ae8d7502b60c545024273807e19dc13989dd13e2278c4f089ed13ce27944a482ab0c6a0b6c137844f09360fb409c86dc84e7115c5868273155a2b5c5648ad516b301544734b0d88ae04dc4b9897b12e2126c1f683150c6a47ea139cb0d04e6115c09b8aaf15962b8457482ab09360fc431a9404961b0fd400c8d630ff619cc338864901562c3455b805515e52c361398457026e18d42d1942104722b3233bcab315b22c044f58ae512ee2b3c09b82731ac60aac33885a284af16342c882190436083c10a83030b8a170c2d885e90c3a4f342f3846508d2095c5868afd15b22c044f58ae5158225dc25882d71ac619dc3194b0d88ca11a44ef803f05fe0554702961518962e9450a8b8b174e52445ab49df93be32244da49df8036005c51049c58afa27123a1c16d02de35aa389c7130a1f077c0f28e5c84af16342b18591060618742f3846508d211349e682190436083c10a85c30b0a095c0aa858d0c3a4f342c883030bce119417f8e050199095e30e854706060bfc3a1825707f6143a4a9c9df003a006c4a9450f807e3c6c793850f03be3c345aa8b5916b62c345a981ab0c6a12c462a474398ce054a287c4eb046a054c7868c4b198a05cc28787430d464df25a2c9ed15ce25e43a78a4c965b18742c64aff862a3cca56fcf0d198a05bc78d467d9e1a08ec7a9467b85fe189a24cc29915fe01dc24c8bab176a2f0c5938bbb16ca065c33d83791c19126624c821f15bd126603b84990cfa087c5e6467d84de19ec33e815b1bd62d1410f8147165919f658a867d14bd2d166fe8deb06f2051c5a24aff80ee2b4c5d08ba9171e2d6c5d1867b02b60de46fe455f89d2157c2c6440787da0c542034af195e2125424d8afe95e32bc42498aec98ab0fb462a870f093654da702c2850b52093a6ddc2e10c6508b67028dff1b7638245e38dd88447088c116863e986330c437f438dab760e348d853e38692212a9efc4f302de46e29ecc5412b054eae02584770e3e0e242a183ba982b13ec9d544d389a630529e2d1c72c2e56da9e0c109018d4efe1819312a77b012460d53ad87fe10ee21d84d4a72b10ac995467f83fe19fa9c8c07127b201ca91fc4d7247d48f61a4923d299920c62828830a7130bdc17e8298a70349a4274850506e546461e3919126554db61a08b6196c20cfa9b3c4c327e14d8e23d873ca6a34d8c8ef5345a7c64e829a1d1c70496) (ReplayFast.packedGroup 6 0x179c66984d50b42129c2608441098612ec864858d185e4f642b18623064e58248e882df0b210bce06885d913f90b7e2b18137197a000c003814305f2083c10d95050532028497a80fd093240dc807863505be215442781b310950b7e1f78c1d079e33e2148d3cf015607d40a180a3054632f43e587c70f86051c2c8820f04360b7c2e3829085bf000c01b87c30146050c27094010b9208042e68d4709aa05042208372854708640c6429189c207d413ac2690b9109ce2c98623061109a6a4e859083eb32f4051825705e64f5c2f285e119fa582c22685a104ce4f9c13487e30f9e1fac3e387c9096216ec0fa800309c20d041928cbd028616442c6821b0432158c1394269997a04dc1338f9910f221ac44688ab11ba0aac0fa82df04ee18d4a16426184ce23fc46388f50b763baa055c55f015616420d4c4492c1e111a0a9c3e70c6a12d431740d381a61fec1aa834b211104a622b8cbe81a7352c840817320c902ae06983f3075204a4179826104ae0be40f98303042a083c10d93d70bca17840a9803f089a16840d480ab054609d41348a0313ea28845118955144a0b7c15584b10c6a4b6c1d18a1f07e2126c2664269852209a433d8321130109a65eb8b6917aa52441348bae864332fc338867b16662cd4258863528420e8c59742a3972e28445cc899f173612c431a801704f2035c338942107462e4a148c275002e26f44c889810c6a0b7c155814723e9032e0a38d04815704a418185e50bc2168422683f30752095c10d803f04c208540a993d701a60bcc2d1801b0156032c0ddcd1310e23412055c3a30642034c094825704c20bcc1f9830327ae0ea410a8153043600fc2f2844d0bc216842d1801b07ea06a410782ff03e60a4415184a90156198c92786b50b8a0aac0a381bb0a8e16322e2c9fb13f227fc24d863509621332254c3f500aa27ec4fc89ff062a126c31a84b123f50a8e13a801b11ce013c02a811701ae19cc338864905460c5424d91f885472d2c58986a516520a8c54780eb16550a4600d83f506061794226820f042a07cc12b86b90522013c055866911ce09d451489f7140a0b7c976429184ea006c18185e10b42179422693d7042a0bfc12b811707f60a4459c8661144d0a4610a801b052227dc0a38d4e8523085400d86b904ea0fd410780d70ce20a4425485c48d7318d46048147168112a625884a909661ae45f445c5803609d406b86730c9219c41fa8723092617145b98be916521ae60768a9e8b8b006c13a80d70ce6192433687191a9e051c5888a5316522a32190c0d30252095c13082f307e60c0c9eb83a9042a054c10d803f0bca11342f085a10b46006c1fa82ff03e6171419086b90746284c13c9245009e585408c432187460c8235cc01b0436085436486b9074601da364c04f0d92158c1dd46c99636014453045c5843600fc1c883210b891ae666e8ce502de337a2e2c01b07ea08540f983fb0d72285458e82790b891ae618a8d728b47085410d81a90b46007435c867b134e268c4d284b10c6a06cc1d189a08d73261c4c4898b0c6a12c40d983a313051a9631a82df24bd19ee13c86618556051c92545a38436083c10a81f312ba253c4ad894b129a09d4155858d0ac6257c4ab863509620b7c1f6849b0db906a609c8137129e252c0a38c9d180e05cc64840d387e60ea409482f304c2095c0d485910606086c9eb85e101a604e409b894881a7168410d821503e6168c33080d307220fb40bc858d0a8e1a9433d8ad3155618d425880550c5d19ee33b867a8d4b252458684b112f519de02a86768cf7126c1f68ab70c6a12c468b467789360fb4473870f13e21c1c31a84b10e4105e655a89ed15a22d644bc40d383e60bfc10a821b0b46034c55a89ed15de2b444bc82770ac6239c5a2804f023206441dd40d38436083c10a82ff03e6168c2c68563159a2af44f38ab112e609dc15583f50032239c579874f02f2034c0278a4715e251a454346618b4627ac33083a315d919864bb801907ea2b3c13b8ab30b8b015492245c3826e27a44f589e713da0c541958cc08b47115422c89ea87e704a40be8cfc875308642c841a983522b841d1c5630b1906a609482f315ca098424d81a90b210bce2d394d084c30a142d485e084af11b414585e4836f0a240ac818c835307cc1818215041e086c10c93d70bca33f455d8aaf15ce11342368acb12e2279413b82ab02720fc457481798c6a0b7c25886dc825316c42e185050b8a16442c681f3042a083c10d82190a8e158c12b94a70cf616842e685a72c120c9c26a84a7025205e40f381a9155e2b2c5728ae915aa2b9c4b8826f0556126c31a844f027227720d4c1e702f2129c1f681a915662bf456c8b01158225dc56784510c6a04e413782ab0dba2bc42be84bd15e906a618a81b704c206a20f3c1e71571098631a8ca51986332455b8ac712f607941a680551882304496b8c2c83cf0b6c16b8ac6836f04cc09c896b12de25ec2be84c512e906a624d83ed094e345a0bcc4a715c22bb44b98acd157a2bcc56b8ab108aa04e41fa826f05560b5c31a86dd15e215f425e8aea8253129c2d0815303e613ac0bc826104e204a40d4863505b606dc5978b1b13062cec1f98b1108aa04e40ad85a303ce124c59e84bf097a02744c28b3706563a5a0f3c2390db906de16d8635094e126c0db89811666))) (q (q (ReplayFast.packedGroup 6 0x17bc47b8883126e2494159849d08aa191a2f7c5ef08a2241448f89170bb221ea2f7c8f311fa21cc22785d98566127432345cf879e0ce22e2c3cf2559170e282843f067516a69d6847b09a9030e1b586312b3a061c061803e8b470d2ca5145938bde0fea218c54509060e1a1c9cda703623a3a1b4c3ad12c6118c19342738b3614d42fe41ef875a510c01940618a5a51142c3863a80670194193402d828616048c18e5b03de3e4c0308f9507263e5c2c98f9b005a010c7c88033079213c41398f9c80674f241d9809f038e52541b49609006601dc16080c5022900b60f78f930286160400584311f3a4f240169494886307bc7c9859308623e422c9d1ff0c620daca3d959d030e01ac01f850d85061d32218c3931f2e16040a181ef1f2601847ca91831cb60f247cd84f104e7078c993858704e61cfc980928c8727050c2c091831cb607bc7c980611f2a01142ef83af2b763e748ff83451f363e440f1873283df050c2c091831cb6164c7c883931f2e0114012800b1f3a003c2998f950b460f3c0f18739256e190c7cd81ef034251ea030c5810a1a499c1af800f0286002c921806102b2503c3a6803887270e4c2e18f948727050c2c091831cb6164c62f8c63079217141c985a91f350e4e29f93c7069213c4654839707264b2c8cb844f086117160a185812306396c2c9853f079213ec98c84db1f3a1abc0e3832f28f60d247cd45c38286160400792211ed100960228143292a0094a0b45a98b46164ca3d805f038e3e54a738f9c8b4713b427b8f9b00be3e522c9ced90b2616042cc8f991f3e10649a1815725ee0334073925c8b27092c2cc8f9e8b030c447cc45658496033a2afc1dd0c7a4c1a277c47f289113360849200896b4ec48b38b7082cb097c0b244a988ca1bda251c61d0771126e1e7938503ca1a7c959858089330f4c619440786ba4db21f9c3cf09ee150c4b183ad068a13bca0a42758bea160a139c1e303de1d4caab42698caa462402e831d01fe5142107c1ad053506de0b681751e3905f6267937882f30fd439040cb94ca29ec2dd8a80815702ac065849d093e29d2065c0ab14de12945f140ab893612842518a7e80a70fcc2b28053043206da029c40702f211b423480ab07e65854232830f06160fbc2b2800900e609a497a80530196001401e815906220c2c24c8aff10a105e610782bd01560c3c18583ef07e615940ac8311000a0c34004836f0752168c0be86270b42101c01d807304ea314406692f500a6032c139817926c909ce24c88410f3221143e287ef04de0064ad74179841e0af40be86270b9e02ac1f9830b0622168c203830d06de002400285650c520ea401d8c51019a0c3c1f7807325ea014c065845504ea151c0ac85c705c609cc0f993e90932210442888390b861e6433b817889330c2c18680d304fe24546ba427f803600743c84275800a00ec18583110b463144134c00900e6001401d815906160c3406692f500a6032c266855f062a1fec00d87aa81970334002803b02b222c4439884d0f4e032c00b87d882fb2cb40be85e6841f09a426a8269075202ac002830d06160dbc13a826904fe1684055830f06160fbc18885a30b260ea42b2820f07e605641869109093212a43fd4499894e0c441858d7306160c340ba834d10ae21446608cc3036509fe055830f06160fbc18882690b46164c1d4830d06de0fcc2b28159000a4f342f391d1019a09fc25a849910824be46ba45a38b4e108a2c9c2690752083c055830d06160dbc1f9856502b20014266855f0b22086c01d80d28acb08542b285928abf13342af814711760c5445a455f90fe0c5443b44cd90ae0c5442844a986160c341a6835520f9126613484d5041e02ac00484df0932133407e84c309511336055826909aa137c25d84a98b9205f42f2449986220c2c186902b069240da13ac4070075083e055830d061609a41b783f311622384002827502ae21342c88215041e086c43988930076051c0cb8a7320c605cc6a444078436164213ac3f30432164c2b281b684d302ac23482690abe09d44708267043e232213ac55f099a09a41f980ab2c2a11a4236846508be133c188800506160c3c1d48157007a099c25485a30b26158c2b2861d04ea122c24c8c0b028e220c43b84071109168e2548215041e12640a3886d23d6219a254c30b061a034c3fd84a90f8909d6185830d10fe09d442b455f875202ac23683f30f9a11a4458800506160c340ab803d108200743fd87cd10820074185830d122a34aa266c26907e602acb0a846908da11941888005061617848e6828904fe158c2b28155007a12d445888bb116a210418a92f91a4512d6002803d189612d425487d1043e1f5225ac31115be2132254c01d0933212410f884484d302ac2e685d504d1014e002803d101223cc3f0890710ae1ec400e805284d3137c134940087e70b0c14285a926b215941d48155049d0b7e40a879900f620f2055c0ab02860b7c1f8c2c31c090b7e05580a309c20344b0a85e509aa0b7c26195f90b910b7e05196150bca334c16f85e687df158c1da43a38c6a06ca190c635026606ca16fc4d5019e0b2400384e10b22163417c85630c3a541414c811701fa12ec148c2630b9109d60a380d281a302ac068829083eb050c97c40d189c207d413a80d103ea050c05182a30006001c272845f0b8e) (ReplayFast.packedGroup 6 0x9c60d981050efa29dc52d8965147e29ac324808103ee0fd405341fb857e0a1418482cd081a09c4221863315022df45fd8bf9056a2cfc363813503f5110e3c387890eee1b1c59f8a590c322dea206cbbf16c615f45db43ed881a0fb431987870f161ddc34681b315b62a2c54d8db915f10fb65838b0b15f62c24528844f0c6e04de1f48d2e802f560430e8249057e0a142a0856b0b9a0b740dd830927b211e43038295097609fc27084a7015648ac8fe8c5d05ce1b5c13d82cd0b62151c2d085e9002e10342218633160e27c45858afb1612114c09b83ec88871e1c3c487770ce206cc58289ef0d722b6a206cb01158215f457a40178b6217a4221813708ae005400e80172702147c4db89b3137626e420685fc88af09e425c845701ae19b43c18633152e523c549445788a6115c55144b984f212e42718dbb0f1219c406b845308ae2faa271c27917da2ddc5dd8453291d12e613c84b909c6020408f86890ce21b1c06b8b3f08a6115c5de44e394be2e145be8b830c6e115c1f48666897336ec2be87890ce2035c229845716f1110e22189cb13a2273a221c613088628242be8a30888704d424f844309c612e42278a350afa282a309ca2f140e15e451644e387d228dc2be8a0c897305e490c8a388887275c4ed89d913aa10361f483a887db0fa40bc42dd89aa11f49ec41bb84920be430e85cd0a82135430393d9090256820dbc1bb036e0b721d4c44f02f10e8e40887f30afa200a0d9c49d0c2505e631b849d036502aeac082490c3a137c187830d06160c4435280ab06de29540bc842b04fe0be4ad0427f850a09ec9ec85c92b4617920bcc311061e1984ac0824904fe0e8c30e85a1075205e21d1c28505be0c2c18783b685bf0afc0e3824c84ff02ac30e958104921a9426f82bf0b4247849ec827f23fa032431e85c904ad09fe188830d02f2117c22240ab8c3a5604142824906220c3415f85470b4217a42e585d70d02159c10a85230a420c2405581cb2bce0b9c13d82e527b2516c13f81790976110a13fc27f105620cc412882308aa0c54206427f84fe224c4268901119216ec0ad8fa084ff12cc099827f125a25141d1891084ff11442598133009e041416f88971002214446680bf00ce09fc0ad803f1a3d0b7e31b83ed094206ce39087770c2505e6417890b126e249447b893b026612e431b81b2815718742a080ab0c0d044609c845102f102ae12486810ace18743529581057e092c2919495022202ac1428215061214841888005061e151c2d085e9051a0b9c13d82e527b211bc24684a7097612f49e784e328ce1ad430987750ef61a1433882df105e227ca1187b485bf0b7c47988c90fb21ae622780d485bf0c3418784510996176416f801d04f2035a35ac8fd128a229c43088db126e1fa413f94908d031874124830b061e15042b58681285652541db46818c3a15042b5830b061e0924ac082850d0218742a0856b2b0209242eb863d0d4a47f428482bf0a8e168417c81cb009e01ac26a84a727b212f430382e50d6a0414496893f126e1eec227849f0ed51ad640787f50af62012352d5810492187414285410cee15ac185830f0a82187430382950d0307241db467b807631420bdc27102b605ea33bc5410c3a19ce10a8a3d0c0d19a663685908cc3150430e860727b212fc079848c849309242a0861d0c0e4f6c9ec42498c3a1504ac082850492191eafa86068c7b117c9ec82b389761352124d581050a092431e83a9056518f6186830f0a8218749ec860709c612f41ed44e3800a00240508099041a1b5a1d4c311061a117c22293d885670acc63683a904920c34185836f000a055431e84e28753150430e83a90ad90dbe234836e8c7b00f431dc46d09a9138e12483110616002418791f10a8218742b69581050a314492984e3076e1234a7c84cd0499138e12485410c3a15b4ac0828528ae0adc12680c909c604242f742b38492137cac082850c764f6424082b28c77133c2e485e485670924188830d061e150430e856d0b4217a429083df0565188e17981411a3517f64e089c5132d17663958959128e02044a644cb9cc6396c73082cf1cb9131e76d8ed91dbe0b3c770440d893a10349168612881729e4542857d14b909269ec8541098e092421583fb0c3a56041428607056e102c7b9848101e2135423680c8898f150430e86070c3a15042b685152b020adc263846d0b224f6417c84d509020a5a263c4c70c3a15042b6851509960be42c844cbab020adc9ec85fd052d132625e91f6898f560415b8285049a18742a0856d0d9a0552124c5410c3a15b4ac082850492181c15b86cd02aa0932205d371049909269ec85d90992131c2269581049247c42a0861d0ada0a142a385a10bd2135425f84bb08162fcc5518bf51246184c27487750a2a1e0c2f285b11b75102e22684d508fa12ec25f848118ba132c26482850b4217a422a84570c46184c3bd877d0efe1c44324868108160c4c1db804f0dbe18ecaef95eb13f6275c515895d00fa07fc053463b901629ac2748cfd0a425232311c28517b22d3c49a8a3319fa4e04aef8031002a2a0c33f89c68bb3560412485d92b0209242a0861d0ada4f6426a85d708da181c2f785fd81e203222ecd3d90a8218742b685a10bd2120425d86070bb213a428a85ef8b220be414b45d9924624d42ec88808567)) (q (ReplayFast.packedGroup 6 0x14a055c4e1036613942e480a304c60b8c30684bd0bba0b340b481790a52000c27084e50c1a12f42ee834102d2462c099814307e216c42f483db09aa4fe41c0846d08ca585401e80ab0c6a36ec3c181a91e4e077c78d40ab8646244c47f892f062a02aa0d9c4e10146172427281b3037757d430641b389c2000c0bc85c90b62001c2f4860103660b3417c82e9014206ec41a88270afa20620ddc0a3028606ec0c68523024d06ee8c5813302860fc40dd88f11242230c43188a903ee02040f395e30d0a2f820f3c143186e30fc61d8147044e4c2a0ddc1330c6a36ec3c181bb0afa06a6445883b035208140fe88a3197a21920ddc8e5116e214c44c81f72bc506ce27080a3052106a644795e3107505ee0a18e3c82f3138405185c909ca191a09cc0f12bdd04de2a98555127904be0a18cb91e21049e62c937f0afa15ec4a04105922622542be890281a7050ca7a40cb88aa114449140ab8286034c055817502da42c2055c143022235d2036c00709ca0f8ca2083de802f092400b821527b201b425e866880db092400b821500da005cac08249042a187414280ab057e0c24af382e7024e032c2a080e30ace151c2d084e905a2013c03383a3026a041449588fb123a243c0a98942824f092400b82150a421642065c249002e085406585912b02092415f8017042a02acaf393d90ace151c28a85230c060b4409c884f10a621544258863009e054a071c2e50c0d032e0b4861d2b020a1412482bf002e19dc2b380cb09c2001c0018c81067e00ec038913d0282038c22f81a90b961be2088c9150ff5038e00181690076188c3ef40cb8492005c10a80ab0a8213a4036c5150b21005e30e8541002e181a015c4bf05ce03cc0974017a7b200ac2a080170bae172c0bc92a5298d00ae30e9581050a092415f85410ad6005c2eb80ab0b96079c13d812702f605e4274827f0a3601b407185470b4217a426a84a704064f6423e81bb019618c41db804f03920704166802b03f604dc138402b820a18dc01540cb849218742a0856b27b206ec05580170b96175c26a847d090205e410184a72b020a1415f81e704f6049c0bd863709d209fc28d92a500da038c1c881a10a8e16842f482dd03220edc02781c9020a0b3416f82f10057032c0d9849d04e21df43bb802b0eae4a44088896685e335fc6b78d6104d6362a16fc5a1020a027462889df1cae09c409b85d9003a00aa16ec2490c3a15042b593d90156005c2eb84d508fa5604142817909d2146c16f92d4840f3b643fe8ed6840712fc9ec41278426147c03580b909aa0c2431883b7024e0034b06417bab021874142824904f6150400b85cb015605e4274827f0a36175c0f3806d01c6151c1018bd317722dd44e1817b17dd080e00b861d015615040bc84e90a36175c0f39581049201b40718509040e2f744e48bfd17ee2e0422a83e70036080c03f83590cd602a2103c61d2b02150400b80ab02f213a428d85d703ce092403680e30a12151c103857b1331081e10282dd0eb61b441f4857b16f62dfc5b5844f00360d620bcc61d0a8215ac00b85d70156079cac0824900da038c28482bf050a151c2d0817909aa129c303827b05e2081c64142f1828601acaf942078bd2081c3be875705e21eb491c891a85e317a4103877d0eae1dec33882f10752081416e43a9901a24cc3db8929026a0fac1d442f1857e47f489e8a3d03e60b743f2893304f21c6a16ec3e90b11081ea4581b312d2249c0dd880680db142430e85410ad60a142a385a10a3a13a4361804f00d601b4303827b05ba04143f987931006081c40642dd923a24f43dc88a5040f01fc93541e798ba4f62071c0170bae172c2a080e302f24a94a6393d882f313842948c1327b1038e00b8509015618742a085470b4217a4071851b09d2214c42c885f10aa21741f484af075206cc178877d0eae1622071c20701c504e6099813912d5038e00b82dd01c64f6430e85410ad6172cac0828504fe175c12485470b4217a426a84a70902181c8fe827b03ce0fb41db804f02f22bdc561857b160505e60bc810514a216ec5214179961616ec56d40e38c3a150400b856b049218c40c8851f01c605e216ec3fb0cc109feaf8860682f3081c00b85290a0618742a0856b0492560414285470bd2181c9ec828d08de06ec1fd827b02f20274265427b85ca300a0bcca890b42176454d8ee308a606440bc8105009e0eda103c0170bae0b720bcca49148a25845258a4d149e12bc1f3813902f100ae53185bb14d9005eac0861d050a15042b580172ac2179426793d92bb2081c0158325076e4fe47b94207a7b218742a086072b0209241428489147a0c940e083b6837703c48fe402b87620fec24640178b9a1354ac0861d050a092405585410ad6173416e81bb24560afc1848607052a47f49ec8c5d05ce1b5c13d82cd0b62151c2d085e9094e11e425d827f09c2005c1f681fb005604dc227840b026a127c10383c315522e145ff80810c720fa408e43c38c6a18cc3c4878b0e2e1a34394843307860fa408f8aa4840f2ee45f88b750c66193459f4137889e06cc3ba87830d0a1b1438a8633040e04dc099811f02f210cc59f83c316ed04de31b8a41154e04dc55042078c6e2eec5338137178900ae15f85a1279e314412581cb2486013c035802b04e2271c5bf8bd917fa2f040bdc20702f5) (q (ReplayFast.packedGroup 6 0xabc26a800309c207d4234834083eb0abc26a8469014602ac0fa82dd0242098c27085c9047a0a8c00381f5005602ac16e808d00de4b8415784d50146572c2328325013601441dd801703fa178204dc00700de026c6af87f910d6231c46887a107ea127c00c867e85bb00ac157800707ba122486a42a383ea0abc26a80a309ca050c06380c9083e093c06982c30c0d08f6157863a83eb0bc4055409b8f9e0b9c7cc402b855e13542348465064a11b4055802b0242028c131952709c24b840a182f10b924eec1f8809b05fe0b1c30f82bd0c4217841da81f50a4608260f5812683eb13840018343000e01d415180c9028600f416e80bd04f207d40288c4b0479026e15784d508d2119419280a309ca0c2404d92c5076e082430e856f0b161782104c09b08ca11a4236862b0bae079c1ec409b8006001c109820901350f660a1818f019213840018343258a06dc16e43c389ca32f433942e784be374a068c1e503c63e42015c2af09aa028c05584e702860bc417385cd08da1744234846503ce0324129840b01a2494c01542e785ce02ac178952725c20abc26a84e502624fc417c82ed0c0e11b41e182af08ca13521e1c4d508d203240018007064a09840938cbd04920fbca33803d1e3601d40288f2d19d2077c4a942e781560bc497082af014613942d882e701e6181cae5814302620fc417c82ed0702049c26a814307e25854334867c85cf001c86a42af814602ac001800709ca050c27084cf098a12fc1e18343071e0ffc30282e7057a0a5c0759209024607cc13185c907b2178c1f885a70c3a0e0406793cf081633f410d8cbd064a098403783b5055e0a8c028885a87b30f64205c1ed024d0f66003821b197a01bc1ec80510ac60ee21ecce071d7238b20a0c1410f2e0f643e143ed83ba20ea1f4c591024d0f1643c8f988787139425f860c8753163c0934381921222aa1acc4f909350cae0a195a68057139430382e700550a8e15187dc8057000c00384e50c0e1814079802b2606026c17f81ea85e7050c17a954c80af09fc093405180a2015c43a42f189ca03b4075860c85a305bc15ac1ab096909fe176827e8547050c3f187d705461f1a02bc05100ae1fc202acebd1d620e6c6d9405180aa014415a40558f2601543ff42b580ae1ea209bc13705a1015e64580570f350a4615a829085bf050c10b802f03150b760a18859106e214c151884a85a3221c2a78888855f050c3d9879b0f5a1e94151c32b123106a60d487968523509c2528ca684ff082c0f5427b9cba077c72d407d80fa206403f879480fb020403e879c84e30bcc3e142498146050c29182a2844f3ecc7d081dd1cd908861028f98841b32ac7ec420584be3f8a101c003000e07ac0f6820d013107f6051814308ca175c1fd81fba37e3b8a0f3c003028656220d4c1a90df205b430d41a982861be47be81731f1106660a1819902e605d4741419982863a340b68e9c82d73da409cc25f1ef104a6b0180c10b5d02ae2728143015605ac094826711a6097c0518139117a0fc410186068273099c11088d2825304a405580a3027211942f18fab1a9a3b6a09cc3fb1f5504a60b58129231602ac13381fb03fa16ec102823503ce168409c86010b4e2354468844f092606643868408833317a438c84748273099c0fe85bb040a08d40f385a1051a028c2ce918b09ca17a430285af11b206a423282af0272066407294ed0f9e1fe4a1386a9295106662d08d4d044d04e614686870eee509c30a87f90a8e066409c88d705f2163a113c2af0b7616e417082670bd209243bb8227085a3f12124c6150a663e6419a811e844f16ec1708635026619bc1138721094a1fe406094a90f9d089e26a84bd119e0f1408f42058b760b8414680a30b3a462c0a188ab0466034c1f885ab0d76168446c88d122ee081434385392536047a102c44f093a19120fec2670146237412f81fd1186080e06985ab07f63e620fec1431efa08ec6af8f9f1a9a3e620fdc0ab04ce13940a1860707e207ec46e88f1043e230a0fdc16b0156099c27281430c0e0fc42dd88c5044a22aa0f3c0a30bc6585423283fb1dc506ee785823b1e8106ce2bc889c8353000c270834108d206a20d1c3011fb105e654883fe82d702ac7bc92e11fc504a605585e9105a20d4133881d05b629c43c4867102521f0406ac45301a904a60558835025220a40bc882d0bd2099c40e82db14e21e342dd86350a1a206c133881d04de050c63c8fa11f1a08e496d8fb303ae068c0b58819102e204c1438c0c82f320b441a80ab04ce20742dd8129105213940bc86068353000c2708c5d068505e60038003103e099c40e8143043e206c7bc85ad04a6031407a4129906a02ac20083fb04ce20b43ed881c8157000c003814309c217a42d885c9014605e41f881b3015620b441a881b096206a41fd88290376180440f82d50c661e243388c5d08da1744b0a87c11e1a3c6ca4e812902da063440941bb89ca06ea0d4c1b309c2028c2e484e50376119462e40ab89c2028c2e4921309c2028c2e4882109c2028c2e495f5015605e40d9918b09ca183425e84d50006138425e85dd0682050c1f880a30b92139422685d108ca1734b0a83db00a60fec3158381293a151c2b7818d0396218c4258855109e013c31a8c54815706cc0bc84e101461724272826305c6183425e80ab18e6) (ReplayFast.packedGroup 6 0x1b6a246c52100a511e620b832488bb05d40a542a982660aa222bc4fd2379114e29991c888a3107c97b444f8b2a16fa1c6c0450719113629b91908887010c58c44398a7a479a219c5990a910bb61768158885b14ccaaa40d788a6035a206c4f929650096187802482fb05f462e44078a724a6a1f7c59d20ad0b6e16d8a7087d71414aa84363801e0d8a1ecc5391c010e862768768872713cca8943378b36170218bd3c90766071ca4a809f0a4a47b4176c155064e0c8c94285250ae50abe18481bd266d07ae0d68697261d04b62818406820b13dc64b4103825a172203bc4f3276d00ae015845f00ed038e03483ba80ef01dc07182af23e20c5c176810300f207ac26a810505e2327c03e42af862e0bb4081807900ee07ac015800709ca0acc26a8c2f055e04149ec83ef0b1a0cac92982f100f90cae2d38630862f0bb408180790815040e01592bb03d6000c003810309aa041420580a102bf0b94101410389aa057c03b80e303d600ac001800709ca050c25384bb055e30bc9ec93610b1e219440c80a1113222a40f9821b05c21e741f5811f0d161924053804f094608f408142f185ca52ba11ec393035606b46d9415f800e07ac0ea800305da0284068802b09ca135425d82af185e0bc4093802b00ee12ec9ec823d01c6001c2c782f92a0a057c02a876702310bc603b93d903aa0ed417881270a421632178c5a70649040e0a18e851d4a3aa46678daa80ab054c08182d910ea01541d083a51d5d0b660d581b51d510b1e23e84d4854b16740bb42a385ca331a14bc86b028e22aa0afc1eb0056001c25d815e847b0abc15e810480ef00ac9ab807682bf1584082411583560c5a081c0d11b52077c6d540b5835a4c2a040c1430416040c0c5407780560f740f5802b00ee080c172811480ef038c0f58003000e02840408077016a219440c8899111a1e7416c84b707d607fc08f868b0c92029c14b81ab1cb902d604081eb054501de04080772a4e001c0f580030142038c01585e9016a03f407a810508de08f40af8152847b050c446888f043e222c16080a3049d057e27080031aa60cfca6b82f1047a1664152815f2c0e3a6474b84f7232d057ea6b815f02b64e9a152c81d10d6233c46284b7054a065c36740b5814602d2151c0070006028413d42978286396211ec23b05e107d6360888a816b020403b800703d6000c05080e301a628f410b821b016a0bc40a9823b117e15ec45b415382860cda05ac86510322264446888b1076228c09982d9096e09bc15594e30da502060f581f500fa01dc00380030142050c0a9828d043e03d404082531e0a0b04195824f02120a043ae80b482a701dc0688899111e549c015800309c20f3c1e68153055e354c19f911721a2564c2cc92a882a707ac03e8007000602840a18601024e494c10d95dd0b2257140e982530376020203bc02b00ee045609581058056139425d860c80ef07ac071802b047a01dc09380070006028408280752bba01f40288da4820b0aeca74829705ee034c26a845b299101de11e800703d6000c05080e3005610ac0a184e1099e0abc09382bd0c56161414b85ef0a8e0bdc17c80d30a42178c124833f064610f42118077279e033c08b804f020a3e4474d8539010203443a382a720cd041600380030142143c08288191132226c45488910266054a03bc00700060284066803d28ce045403b80510282336a11ec23d055e049c15e85630c55098622f82b28103222c45b80811035038e0f5802b000e139413082a300ce038c4b6845d09aa12ec157860d01ee32f4163829705e70b9409341f5903a233c040888c81c7098415180e3015a00ac0fa845f09aa130420541f583ea00aa0fec46f098d038e1ec802b09c2038c29481f5997a117c0fe40e385461034109802b09ca164465a82f301c618740fa440d8546084c05d81eb0056000c00380a107bb130409543d9814637ba151c02b08be0a8a1e1ccf303be33c219bce8503be3a0a151c02b25760a8a178ceab03be3a7a151c1fd197a07ac001800705450bb695d802a85cf0cdc117930a83fb0abc26a4199800e000c04c81ed028601f40cc81fd19de05bc67842dd88721352130c143039e09842b4823d055f00ac27284bb0c090a8e04c840a84c313941308cbd042a333430342618286073c01584e51ab208f42608126847b04ac015407d80fa034444c41fd833233ea039c007197a158c03941f582861384051845f1976179a0f5c02b025b130c095c45f09a90406111930a81570bb40f5401d802a007400c883f0f3e085c902409b8286063c62581bb02863c3497c8cc5069a212a015c0ab055e1354015953d09ca181c09682f505f20bac306810127f207d409584c909c21724003814308da11a423283f1019a04549c881cb00a2026a0fac12d05da0be400384e5071629f40934101815600ac15784e52a7a183426a84e708ca484206cc8cf111a15f446e402b81560bc415784d508d20abc26a84650146000c270834101560b7409082630b9207d40518003047a00ac05584e106820b7404680391bde03642f083c30a5103660fa80a3000608f401580ab09c20d0416e808d007237bc090807902860324a2d82af09aa175c00b85af0352073c163804f04c20c241fa81f3014e198c33291d30ce203640db81010fd903663e588b90fee20fc78480d883eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac26a401d813609ec0a1801d0146020410b818b011a13841ee811d0056001c27285c901ae133c25e84c501ee0aec03693b90996332c08c82490bc606441db856f250e12cc7ef406d87ba035c26284bd000e047407b84e10102007400183412a6201a4036411183463e8206bc4d5014600740a18081042e063404680948137028c00e81430102085c0c6808d0556135404ac14308ca175c0fd408181460074270800307ba00e4902949d0b92028c00e80030072481417c802b05fe0a64155949d0432191c0408143011e00646368f04811f000c01c80070cea0eac10f86c48033000c01c88ab115e1f2c3cf8019075502361ee83ff023a12149fd84e100060d041ed401d803a0f740d4401d811e09ec166811d003a488c0908346803b0f74166808f04ce527413d801d0556000c01e84e1068200ac0a1848b02fa132c19180a30ba211942e68d2b237e094c625883f022222ba00ec2ab000600f42708341023a001c0a18141011a02f426a80f50a36043405185d10b9a093404d88af003a1f2a047c3dd059a0254046808f00f2000c01e84e10682228406b83d1044206a69fd868881af349468f82011a3e34841d58d3110862234469881d085e09e40ed928101ad02561668003007a0f741de802b000e13840a081a903ee025c0ea80951a4234cc2e4846f051e09cc69841f7814604740a184e102460fb20d4c141059a01e4001803d07ba13840d484950b920504001803d0756210c44688c70f9e07dc13c845907ea112a24ac003007a0f7427093e70b920eac24a8d2a859b000c01e82cd028213841ee8341005634946908d331a3e33ac27f83f7851e15821f6c4d50b92175c23283ab237e094c62588aa84db0504001803d04da348468f83ed19d50b36270800307ba0d0401580bb05f20bfc14c83e30557047400384bd098a03f211bc28705be00ac27281430ade4a1c2d793cd0a12062418482cd0966373c1558c7b18ee221c434879b047208dc1fb42ab919622cca27890d0f5209bc15583f6896713942b781370aa1125646388430a16235a1e8c7bf0f9d0e9e0a181b7108e210c43c83799f2200ac1478fa284f705acafa4133886a307a04ac095023a04cc911416b80564e22099c02b012a438a08fc1ab09a5047635d811d09c2047c2e4811f005609540b588c4823f0de41a3802b04aa047447480070006207c259827b00f20b3417a82f705f20ba408f888f0d0a099c4788635026600ac0a1857911da164412485cb108e093c31381f7115a2d34af0437985d60d1e051826285c3000c00380a105d2080a08ecf690056095409588f104f601e400380030986207ca14868d0f161a2c38586870e0e1304364888f04060be4472857711da163c2a3859105d2231431a82e1026612ec47584a704be18cc2f588ef14fa238c1f28379092a0f441d3811d0a420d1c46f46c99ed2077c7b5427b8d7607b40158255111e034413d45618b3e1582363c5cd03f51b163e988df00321e8a360ce5d1f4e0f247d446bb80563dac35cc28f1ef51ad6a7293e107fd1aa60a181b71a2634349f18d0a8d4b3d644674689a982135218ac89511360c54448468191ca24842f6891c86033e64133830104be235233fc34d00ee46d49d0467daa7e172220dc41b236119de6ad8d8f02de353a2d4c5432ba90cee21d81790b52312419d4673897e1cf223bc40f08ed19c62c381df08a519be76586111d8d19b6765862d1d9119ae80d828f208119a66338667857e0742332c159281e556a331c435087519863308e310356424a330c1b118fd193610892588c9325b4add46478286063a322c1ad0abd0b7622082dc8c7b00acaf246378056140c6234387897613041c34623882a005a30fcc3126691526382854881f310fc07c94868c3713dc61a83cf270d0b4e29f81dd263e0cd48ea86a105a61c0ca6794a5092a12b21b0c50306c20d0230cc04b090a30a230ac35f0321184e0b993a88bfb0e942fe41b5836a31f2303c52f229e14f4873452f8a5e14cc8764605a562502a23bc47709a9180e9178fde8bfb470c9ea451182e613cc28845ef850652c216cd337061108f611e8dab05b23a121b0c36109a917860ee807689a7077c8b98b708293091c184405b875a0da419384d3084d006e0d5839b24de1ac435586590dd2467c02d8319003605222ecc2111aa1170627c853722dd16fe2ca91508b7b13e427a8e068b7305bc95145ada34e4b7a2c9c533035a4b922c5cdc5222237222c4c59b0a761ce22bec16f09e6077434e457b8a721a7222ec45d22fa4c12273c62d09cd0b5e2cb853d0e5d06e6279835502ea1a7439c87310ca61a64351872d003e00840f092c70a2207fc13b82ab03720b5c36c45738a7a14ec706456988560cda2b3c3cf257a101a2b0c53d257d15560258c1a8aa70e6c901946c8a9f13fca8b45498dd6152a159c461056501ae035928e8a4b011c05045238b36562a28fc4fd234e4c7a28dc0432b51145618792568a1b0d54a0444ed879a078c8e044538362114a273c5950b79138e21080cc88c7118c265c3d709a910de208843707f113260b993b086b70d6caa144c78b323d4a25cc3af2a8d12de2cc859d224d12c621f9382895f14f429f91068937097c27e849a894b0a3430640e1982e038411f91db0649128e2c980ce893b0794aa2449b82da46e209ac135093e) (ReplayFast.packedGroup 6 0x34c01840d1a6c60472067c0cb0b4202cc06380cf01a1035e0928263020503464568019118200ac46185ed1fc9033e00e811d005603ac07890e303e9032e2d080a3028646fc77180bd823a0ff423d812b07f502ce0518465016613543aa84268167047423284d508f6109a033c143058a019caf9408f8286094c00e800309c20d0c41f860b037501ee14792e480a700ac0a18ff31f663e346e9828f035621ba018c11d000e56f2017cd5f003a036200cc14307e2035c2d380310032314406640198062006423484d50056033c31480d70b4e007408e8003000e138401784bf098604941a1829906e203ec19383b3023100be0a183f101ae169c067802b0c520064017848d0146007408e800700a60a6418480f50232080c0e481b30439014e00c846909aa123400e82f9039600c400c846909aa123401580cf0c52007408e80bb017a06cc6cc40318032028c01891f302860fc406b85a7019e00ac314802f08d213540d4848d023a000c00383650656014c0668037011e01ec17c81b70366032a03dc11d0056001c14c830900f603d2047c11d0056001c25f812505320c2407d807b81660462029c46909aa06a400e84e5028603441db8d59024d00c60a183f101ae169c067802b0c520064017846909aa123400e80031062172c1b9960906de0ecc02980310395014e00e811d0056000c00380cd006e04646cc80b905f20a64ade402f88d21354051801d023a00ac0018007028601ec0bd8527031a20c401a836f05f2582406683b305320464ade40198056033c31480d70b4e050c1f880a3023a1394192801908da13540d4802f0b96014c0a9818d042215bc04783b682a711b426a81a9064a000c272814301a20edc2b795f30cf5034608e808f8eda4f3a017c01908da135406b85a721921384001801d067e00ac06786290a8e050c1f880a3023a095c047802f007614a410d8cbd0ac60c2409280d12bba0b842238f9903ee097c35288dd02a618b484641f7835204420a9c29710850346253811d009e1db49b581ed064a00740a181f502a603444548891062a225444d82a7113218d464c83e50c5d054e192814303ee054c18a8e8683ef0a9c72281df1c8500be23684d5003a00bc12481cb83f6102a0dbc4e50286072c9f941a9803a047400384e52b49023e628801880a30f1c9d2401989c2000c00e833f0056033c31480d70b4e050c1f880a3023a03340288119036e06a42eb84d5219200640d98249043600f418480bb024a0b842238073078a0f42039c4e10006007419f83ab0d4a349200cc4e1000600ac3148143007201cc0fd8529241a481417c829904ca023c00c41a9836e050c1f880d70b4e028c0d485e4836f050c1f880d70b4e03340678051023200740158629014604742e685cb09aa079c3238053036607ec0fb81b7039107ee00e811d0006001c091809883ef0074323811d03da087418481b7824a06643f341b389ca01a4033856e80a3050c1f880d70b4e033419284e10006007419f80a3023a01442e685cb09aa079c3238053036e129c6cc86a910a61f0c3f68855107e212c42e814107ce116424f82ad0c7202dc027875e80a3050c1f880d70b4e03342708003003a0cfc01580cf0c52028c08e8007035213542f28d9900a200f401c818901720c249b78125019703d407b828d03f9014608e801d02860fc406b85a7035213546cc80a30bca0334192802b019e18a400384e500a2481410b82491bde0be4900856f05320edc23f80fa80a3001c270852924a632f42b1807100a2032a0d4c0cd0146050c22f85d707f6079c32381b704ce0f1442140cf81ae169c0a183f10146047400382c9057a033c07a80fb097e1354234846d0b9a175cae581e70c8e0e9a06bc01d023a00ac00384e50c4e189417a82ff05920af407a80fb097e135422f846507f6122c1c585630411032e0a08cd88137339c6bb839b1b0d025e62980fc811b0be417f8298810300ac036c2b70531007600e806d04f60aac2ee406d803a25b427085c9003a11a400e808d014633f426a82ab098a00ac25e90e3010201b433a82ab098a00ac25e90e327f616ec454815b1f310236040801d012e050c7d08f8d011a05bc1b68fe8812f437c26a408d82863e847c6816d1a61020600e808100f6210a040c06d003a0204046801d12da0d141de802b1f663e847f9820d0a7a167c14780971fd2026c7e684ff236d026e00183d306c1025e2799178810301b400e8081011b16ec03d886281033ecc0ef8fa080db00744b68939003a25b401584e10b9201b405185dd19fa1314155893321c606ca03dc0a32ac901b600e84bd0bb90076036808d01ae332c1ee84e10102172400e828705be05a4001811d0056001c04d80e509aa317426293fb01ee438cb0180c1012e032c0d481f70f422074446807b0cd907de7cc85bb1ba6050c7d982b51f1906a67cc81a391ba22a40bec25f044d032e47a87b311a624e449188bd1262220441683f5019609bc24981ff15c5035e00e806d050e047404d80e509aa317426295c4813711b400e408d855618ec00e4081803a09ec155863a80db0074236808104f601b2040c3dd09c2172400e846d000604740038c51279e095c610803b0a5216846a681912a82135425384bd098a571407b80b90182132c1db81111f32097c46388dd11a2232c190881c80db)) (q (ReplayFast.packedGroup 6 0x98ca4e82f505d611b49e780f509aa146c05f80c1035202e42d7807d0cfa18c401c801909ca050c1db8c810ae208f402a8864807731440174003805e0474003846109aa130c25d80fd02d647640298069064a019c08e802f08c213542618007097603f40b580f7057644f402b92170352000c0a1803b031a49c493d95c5199a0edc11b4069805e118426a84bb0986047400380fd01ee05acafe4067805e118426a80390976130c08e800701fa05ac02b80b92b8a0392029c11d005e118426a84c3000e12ec07e816b01ee0aec89e801d0056438c00c95fd0b5e03149e64039805e007408e802b0006001c01c846109aa130c25d852521c603f201cc02f0032047401c80a308da1354018812300a6308409493ce80a7000c00e811d0a4a138490985c8807300e4017801d023a000c00380a1024618ea01cc057003a0b940558202805f00642728143014602cc01780390492015c0c5818d0a4e019c9dc8053199a13542b684650bae33542e880bd01a646fc1dd95f1096604bc1c0915880cf00bc01c82490546022a02bc02b011900e601780b30146006400e8003000e050c01c805709aa117c23280bd00de01a405086c700cd01a60378003007a047401582e521c60204078806880df000c01e811d005603ac0798ca300d1019e001805709aa117c01780a32be2119405e8039007a0474039814107a202dca8383c480af000c01c803d09c2007401780a3099e015caf885e50a52019c178925302820eac46787a1111a01fc1e14067805e028c02b95f10352000c01c803d003a047401581230a4a438c130847b00e6044448483d080af00bc02980a301ae03440018039007a00bc00e805705e2494c0a0807d19f1015e05180d701a206a42678003007200f401780190056001c27284e10a52179c02b829901020bfc15d82b90b5e02ec063806f0ada0ee4aff4057800600e401e801d05f202ec0cc8270807300bc23484d50072014e00e811d0006048c0af8524807300bc01c80530a4200740158057053207a40934057805e0074179405388d21354051801d000617944188372807311a426a802f0146006400e8003006e00e42f285e710620dbc029805705f20b941f440578056001c14c808105fe0aec15c85af01720c7c03a4053814611a426a80390bca035c017801d023a000c029403988d21354017801d023a000c1b580390246014e29280b121ed00e6290846909aa06a4017801d005600e417982988073006400384e505fe0aec15c80b90ada53aa017c0a3023a000c003802f01fa014c02b84d50246035c2f28039007a14840334039805e014c02b80a3023a001c07e84d501ae1794091812501f6000c293818900720c2408680b880af047400380fd003a000c234803d0492015a029c0a300a60924902820b011700740934053823a001c01780fd003a028c015800309c2014c26a81250246130c06b82630686019c67e925302820eac46e88d5118a1a942fa8d8080cf00742054053823a001c01780fb09ca00741c780a3003200ac0a1846908be11941ff83251dc646fca83810b0b9a175c1db8267190215c42c688f90966026c1e88f9904be014a017c11d005e03b425f84d508ca032423480b30032000c04794e1011641fc13f80390282019a047c02f097e1354234801d0006023c01e8249024d023e00c80b304c200bc08e80ed097e1354003801d09ca00ac23280bd09160e2c23483250146023c12492051bde085c2b69558811f11940648469003a050c034825318e2175c1f440698192050c2d78067011e3c7c0b68f1280cf03242d78d14805f047400180a300ce001c07a801d0056139410180a1005e13542348465017a122c04a838b03ce191c1368069016d00be001801d000e019c10180a104c20474051826301ea13841a180190286133c0d4847b0b92178c2f28111005e16bc160824d2a0e026419280c58a42049a04cc019005613941db8c810ae223e404c825f1f2e37c47ce4099803a233c44688c510d6065c360402f823a028c13184e10b920074101800701ea02cc00c802b09ca16ac1c0802f0a36042c21083b7061232040f9857111f23e6412f87cf11b2237440e88c504ee12842f682a880cf04740018261000e03d400e84e10146006427282f505f2031404c852500ce0ba42e480cb099e06a423d85e30bca044406785ab07020364210811900d215c42c78fdf026e2f24465825f06f1036600c811d005613940a184250a360edc2b888f90b1e04dc2c58f8b10fa06ac7d740cf8352028c00c801d023a00ac00184e5028616bc126950709a218c41db857111f2163c09b858b1faa0e6c7df40cb803a000c003809900ce028c00c802b09ca13542348465017a0c9424580950716501c07140c58006098400e84e1068607b417c8007023a03d400c801d09ca031403e95ed017201a42b883a8818b007417c80a3023a0314242847f09aa02541f440c585f2007400c802b0006049c12485910a4200f4a33814119fe33d467b83c70d0102ce05180cb08ca13542d085e301ae02cc08e80c5018e042c9e080d1003a000c01580070286033c09580fd21c60a6405082f901b104ae065846509aa168405185e301a202cc06280cf01ae04749e0801d0006001c0a184e118461724a4e826305d2028406cc0b9047601f474540d7823a138406b40c5818a) (ReplayFast.packedGroup 6 0x5ee1e386b680573dc401e80b5005e000c18884e90a561504015902f203240b4075c1ad01af534c8b391a8805710fc015818906c605e2017cff91ffe033c8008399005e48c47fd40b5816a3dca05cc39903d61ba4381917f06324f749448403080a0f9c2558c26816b03ac01e8f7102f602d405c40d3878e48ea05cc003188e034c06b80b901a60e640c581ad04d64c2c0cbc5992079062e1cc901b204613fc2cc916c81af000c62380d6816b3dc401e80eb016904460d681dd022210b205ac003087e478c623817b01a6062401580b50b3240c20c4c003205e350481081df02da006c9d88de50d420ffc381919308de4c5473f417b9ff2000c6239001073214c47fb81df005e3fec1e3933501661bfa088d1ab03c103ae2e5803c81af034c81d902109fe0f1c0ef80b30d5a1cc4064c231033d02e680c902903be0f1c10780b30d5902d605a9018816713fc3a49346807b00f4807803d01663dc406480b91de1032680a8137019100fe6308ef0807b3de40c480d7016600f401f80ea81fb14eca5f40eb9ee2044482180fd09fa1cc48b2825f01d616e439c86bf20a208ec119828f203d04467b8825f022205ec68d411181fa13f40d4853b014502e620b8111239d00fe05980d7031200f427e8f710b3a00fc82690450a7602aa01fc0d7031602ca01ecf710346065c7b98f71035e00f41b58d1a807b06bc0d984fd0b3a162432186a308f206648ff94470722097c0db81691842178c01e803f0606003405c92951eee04cc7b541b7a8de3bda0d9cd4506d611e478141af89fa00540b6819908f2105c1a281a90b12194c34c80212b3e052a0d4c16d09fa417c12f823b2371065e2ce8f710352413429d81431a7a0dac0cb41a980061054630925b0c6214ac681859d0285068e964835d033211e47b941998b3a3c0c681853b0285065e0c88ef8826714ec26d870302664a220c6d43f09524ce20c5d331092251fa0c4cffd016605f66308eee82f7003c9c1835f16c105de2c383c703be0e4a0a1c4fd0161035e05980d72096318478040d781663dcc7b881430b3a035a0b5d1ab2351057e20a901b02a70ff40a3c3fb028311bc215844c81af000c623814109fa14dc39886ef2076408499583c703be035c2dd85c08287000c6308c470286165454c84151dfd050e7bb814182ee3daa09bc00326e502ce0598f6c826706b42ed934a825f077c9c940b381663de2095c0030622038c8c18de882530a3c91b412789fe14ec0ef83c7024e04a42f985f70b061d44a674129878e077c27f853b059e067c2f89484824f077c29d9179232e17d42e0411d80060c448c180e31bb104661cd8c24822312441fd40ab82de02aa086c54b200103ae820951b20a902ce05980ea81b7000c06d40eb81d63da2080c003182a1abc27d83110b36173c1e38e73274a545c6ec91831a6903f62ca859b20bd03ae7b880eb1ece13f4821825f0b3a1cc439c91650c861afc07e901d206e30f4119946f028e067207ec003208613f42ce873122ca1bbc18884e901c603cc8af807d0cd503ce80d95911bb60f1c8c295171a6d03c60ef83c703e103ae12f80ea81db08cc0a392a281d7000c2ce830d09d214ac27e873122ca45747b540e5a7fa1a7a071c39b2699036e73c8d3b2306377a06cd16522b9035e27e903b078e01f40ef80bda5be4a8434f85b3255501ce0088073068102ce7bc80b3017a3da2069c5310a7e4082067c003188d031e2ce92a2817f000c274407780ee408a05ec0031ee202fc8158c470b3a02f205fcf71017e167406780c681a306b413540cf82ee40ec065c25f00f9031e27e901b20421674a7340bf8006311c7b940b39ef202cc7b880bf1ece031c064d0130b3a05dc80440c79ee203142ce853f02ee52fc82740c589fa408480f825f0b3a14c42dc407780ee407a060c003061a13a205fc003061a4792059c30d00323dc40598f6d03a60ef47b88f6b017e401480a9059035a077c9d940bf854a3dda059c003061a55a4274852b003202cc8029025202a41640d681df0202046a05ed02f02ee4062059c59d1ed605dc6a09013200202c60b680ab84be4a8a051c16d2545028639787270a2500d61258191006a138a04dd42f0c220e4497940998b964f12042c3cf03ca30e202fc18703a6017c0d78c45010a577204ac2fd23bd023e00192a48117000c934408184763b0203fc4f70acd01f6ac581df28e101de11d845680eb5284958807680e704cc19f4069847e5032033c0032581015e99583c7256901560f2873280a713c41a4867880770f3498c403980061452018c1e5287100be298802b873203e200ec5332619006600191e48017000c005400787924702001c02f279e00e40f6803b005e037426a811d000e015401580f708f63e64029800309c200ec01780dd09aa01542e4801d1842168401880570032019c32585470751019e00e83a2805700ec01780dd09aa015401880db00a6000c08e802b01e6035c1ff8cb7054230842d080671f3201a400c80730bd6125c14886170ff21dd43c182da80e7000c1ff8f990352014c46a830100df097c7ec401980a600e400c88d902fa2292034c0530072068a033c003003224d44058939126217ac1484055805e02fc06080190b5e000c029802f09c2172461040538076000c01c802f0032007408e800709c209f40f6826704f6))) (q (q (ReplayFast.packedGroup 6 0xac03b80c901ae02ac06c9043202e00fc0508d3509d60474739820b201103662ce859f20c102ae7bc859d1ef2035c06480771ee200ac82184eb0155035e0648077017a00ac7b89007200a14ec2cd80d71ff605041e3917a819302f47ba40a39ee200ac05e80eb0146036c28280c9019613642cc814301b23bd408381e681b3137c63080d902010326065817b032e3bdc07980c92075036e0518f71005602f406d80ea82033184817903101e7106400b40db819604e411493de819714dca5f40a3817a3dc401580a3019640e42cc905101e23bea065c0a3019640e2051c0eb09d6137c282901101b6414c2ce85370e62459412f8c4f014639f469f818b01c6378a075c1411ffe035c7fd83491c463fec1a483c727421bc438086ed23121664801812b0219035e2758505200a3fd40a0853704be16747ff938d0e5e1cc4380918922ca468c73881a31bae0e6c9a495ce80ef02f40158f711ece01dc06d80f3007e04040ad84dd0b32035c6308eff0c4607f206bc53f20620f1c0ef80d701d60e4c0d0902f0b0a566a0adc53f02de13ac99440f39ee200ac7b380bd00ee036c08080f3007f00fc80540f381e614140a140f381e641742ce90330c4603ac82c40f381e6050e8148c611ded036e0af902c80ef3dd403b80db0a7e0d24275823c81b74024194815b1ee901de03b85051edd01de7ba807701b609bc29f84eb22e245dc26e80a11a6a047473981432a950286275835502ea028206dc0db02de05f6118916281b705bc29f84eb09be15f439784db0d22467c8c48703234a152c0798c87190a06e406d40f38a7e13ac0b786910afa03ca062c3bd067a4dea03bd025201201dc062801708323bca080c1012031057e6308efa82a70d2427584db296a1abc20083fb08560cb20a1c40708de12920a0c17d1ff104ae00b84012599046e0f292e281e349d40a08d4c819713ac29b8200817b032c807802b0a02032c8258f710056032c29b80f1203a13ac7b883c703be02f403e40f18056140c81b80cb9ee200ac07880ca8203318477940f198c214047808c6101e23bc203ec1df078e01f426d85c10d5e16ec99540f189d614042818c6101e23bdc0808537078e077c0a9841504021654135811f0de6046c12b834527923232080c5370a061404275815f04a60802078c5371fea3fdc7fd83c703be401412f92df25421a842158703265d032e7b8802b0a06032c07881f1201d03c62818501028604048059033205240640789034820314dc281850102564054080900c8257140c280820904ca140428182090b3a14dc275873122ca097c095807d2afd082629b903f203641040ef820884cb4094093906082034024080901682873fd47fb9007200a03c47fd40cb805614040a1904b04ca403c2ce80cb203909960158503206d02f613580bc82873dc401585030a0213ac0a1853704ca14dc100826f078e17a42ce90251d0208bc169426b8b6e16d402b4265a01a40fc80d8e79049b167412f851e8287140c2808143201640cc81482652031050e281850104d6137c03c8143049a062c280826d025509be2ce901484db16741188229204a295c6f4412b89be01e40a1824d031614dc28084eb023a04ac07180cb1bb5093629b8501078e093469a8d3704ca350a0a1c5370a06140427584df201a40fc2ce814301c6036a135cff51fee40147fd82658b3a032a130c1ab2615095e6f385951bd1094e8128595204509362758249869607fa01dc4f5007508f61e381ffa59607fc197423789ee539a113c59f200d08861e484f7259e171210dc3c726564cb4a67420d8c861522105c53b0e72190c398874903c6101caa583cd04e9082629186432725080e27b8201878e1902015c02b1ed1051e20b8147239d07fe37884010e024d520fecef31dfa03ae29b80ea83f70f1c9a28adc83e7190ca97412d802204b2015c02b1ee6318476a41e78b323bfa097c599204503ce6df81a31cad00ae0158f6c81b305bc2798587078e1a9c1ac8ddd1cee062c69c834d27ca5462064c1e7062240e40b783990b0e1a9c24e80db06aa1d943a08510807b167c2cc905e805700ac01e8f67019203647b881e7208603cc0ad812f02f607da097d17122ee05ec097415b82f6406a079d055203e049c81c40d983d63dca064c03d00563d9c06c8f7103e213e47b89043019245c48bb872f233e1cc418880e30b9602fc0ad902301e61532064d04303e607dc0ef802f0d5a03220fbc59f208107ce2cf902682b700bc097c12f208103ce8b286ef09f2406c07983c702b602ca0f8d04d203a049c81b40d983e2135c0fa843f0b9631241fd81f30b8610041a2831b0b921b8c12c80d883eb167c82641f19ee2410c7b581f1187a13e48af41f3a04e165c81141f1887e0fec62484010b860d1427c937a83d710fc1ff83fb18924bf42e1935f001e0dd20f4c3491c45079e27f84f32071000e00192788397000c9cd41bb800642620dbc003243d06ce0018c1881df000c07741af8006491a0d4c0032301068e0019192833f000cad541998006557a0c5c00323050626001918682ef000c85b40d180064a4a05ac003244100be0ef83c7016500ae7b98f71007a02d4017802b00060c44274852b0a8203448179029205a05dc80c40d183120e64068816f031606b4307418ba462406a068d01f01a240e20c4d04f2076) (ReplayFast.packedGroup 6 0x24c07181430196135c903816f0e86439487895b10961050e2ce80cb9db6318406590e481c7434c24391cf1e45024e03b8003012607f47d54093a1a63184791407d80ee000c7928c611fa101de03b8e5f01c6024c001803f00ee398c134807d028609bc9709341010610ac200923d1c9d09be0bd8ec2828716642ce8143010638fa0a1cec90b963b1a03ec003007e09a429f94bf00fa3b0c0418e4e80fb13fc29f84db0d5e000c01f814309fe14fc398807d1d921404017407d89fe14fc03e426984d216641148daf1b6a2f1c6d04229835608c4114863e84d314fc27f84db00ba1abc6d78143a72a4b82071c0771cbe000c01f807701c638fc0418e6481c7024c001803f00ee398c0718da30a7e06ac1cd8143046a08940ce82690d55050e91a84012682399202ec53f0e72136c32d86990dd21c0c02e40e38126000c01f80771cc63924071859d1c9a065472940e38a7e39346d0819501c613f472940939cba01de03b8093000600fc13e81431dba020c7dd41438a7e0774001803f0bd209bc126825d02863f7497080831e7a10fc7ad41438a7e0934001803f02864b84041908a8287077477182870286083c35882350dd24d743b642878a7e09347e2830d1fc63f7c13fc541011509f67708fd101070424021808284f709ec8968195227509ee18685410c6e022c89842399e923d1c31b8f38812701dc001803f00863b6c0848fab090e4b845e584c321a9020e24392e117964d9c3b840778006024c041823900ee14fc0ee8dcd04df05bc27986b280ef077403b926f0d621aac32c86e90e06467c02e8fbc8473372403b8fd28107024c00185e90106372411c825d89fe0f24169853f03ba08bc11591788473000c01f82390126020c6e4825d1c32385c9708bc7087e18dc70e8e1f24fe386a12ec003007e371c6e592e126822f1c21f8637080237446e785bd0865020e04981dd000600fc2f481ab04de14fc14d86ad0d621aac32e91650cb21ba4381919f16ce017413d83c9184a4b7ca678083073e0974256427b9f764b847db843f1f8109be0d5827b09fe09ba13dc1ab000600fc13c92e117ca1674985427980063f42049cdc30472000c7d48003007e024c7d2839b1f564d045e38401063a1bac34c8fad0b4a3ec2049cfa5000600fc1cd809309fe3eac970934108561004370876e84ef16748754093800600fc0498fab25c24d045e3843f0c6e10047d890ab08663eba049d0d3178e435c2cc8092847336dc0018edb03ba3b8493786b10d5619643748703233e3b7402ec1ab073604ec0a6805d063a0c64249823b0472498c22a8683081109d62ce8f54804f4f241d9802700e1083e8d7820e84e70f3496841ff86960f1c29b81fe84e308ec735426d9cce39b42278e6a84b346d42a7421da70a0214350842b0e060ffc237931483fb140c1ae8a99081e0cea0e7c43f290e4bec1fd83e126bd06ee23794868373313c7d9418f82de079429b869c82d74b241b58191223d02ce1e781e50165047e12c91a2822b05b433b40ff8a0a04da06fd1d72709024e1bd85370e024e7a001c0030126306c0258f6681b70d9cadd40a186aa1d82049cf87000706ec13680030912551c1d79527181e0e441ea83bd032e3eec7e283851a51000e138826d0912549c60781bb077a012405080db022a51740018e2f03fa38c2001c26d0912549c60780db0376012413880a1022a51742c681cf0cc206cc0c7952707ae551c26a8489181e0e44024816b00ca000c04980910112087491180f7147a03fc06f805d019a195c97541159c320b4488440db814209c413684892a4e303c0dd83d507ae151406d811509aa0d9c8f7816b1b95045627f8e19035614e408f822b045e48da06dc30f1c4206ac985859d03710286189827104da1224a939547181e0e440dd83d5077a012418780db01420e140868ce3022a364a050ce211c060282138c26d2a4e1224138426d83764ef47b941bb84da4a74732826d1ee6553c2a2830f1f5606ec13984ff1fbe06b413541bbaa4e0f4c24481bb1dc509ce88e81ad0d36446c135808b09fa4482138cc0f1f5509b613695270912303c7d582731cca13fca938489181e09c46e5427384da1224a938c0f1f563994a938489181e372c2a2830f00ee3f1431e8fdc84db3dac13684ff1cae36fc138c1ab04df14e4173426d9cae36fc03b81991ede140c7ba426b8a660b9a132c5330e71095e32786ec84a705b409cc4f9027108f60ef853909f245e2113c5050331082e0b9850c841356cc8444201869615d20a9c1530ded07f60ef953883ef0db406e93b883e301142a284cb058e0e3a0f3c5991d8d06e60458fe2832f0c3c0c541758a663d420b5c2b502da06cc688415f885613fc1e792bd16e100760d6801c82b73b0ca998dae82a71264373414383ba10b20a0c5330c8904e60ef857a80b701240f7805a825714cc96e411d823a4a7c1d793970df6522208ed29f2362118c9cb410d801a002a080c53903be4c22075c66327f1036e9ec83ba81b3120c1ff83fd08b615141d6838709a9035e00780388157120c9ad40a18a7206ac0b5814c80ef06ac34d403f9ee600ae03b803f0056167c80b402b80ee00fc01e802b014214140fb8f71044e03240bd81070b3e40d201fc0771ee200ac05090430a0a0324055900d02a600fa055cf710192032c7b340a19ee2)) (q (ReplayFast.packedGroup 6 0x52e01d808f003e3e3400f8537029503e695c80f881fb14fc29d90ce81cb14ec879408f81ca03f4047843f1a9a38fa07ec0e50a0a023c01d830d017e14ac2e5843f1a9a03f420681bb0b3e3e3a07ec0fd1dc90396072808f031f00ec71f8e6f1cda353412f856882cb16742cf8ed281cb00ec07284f301fa14dc850822a81fb13cc0b7920706ee55bca5f40e580760ca407e850302ca039410441658a6e0a8c15a40fd81920c3407e82c6829709347bf40fd8a5602fa047c08f0a0a0fbc28184eb007603f4733950b02963a4c7488e950a6e097c273414b8d461a6401d816f029608ec0b28ece81fb141427580fd031e14dc115d39d04be3e3207ec5030a0a14dc15a909b01cb42741e681e501ca313a060c1c118d1023e07e808f00760304156803b1cce542c72c816f0d3209c40a540c18576030429582bc81fb023c01d83ef01fa0fbc1bb956f045503f672c8e6f01fa399a15ad4bf1fd2097c28f8fac811f0ad4047852b007610fc8f182c9055a396467582531cb90b2615d82bc856b0ddcab783ef00760b1c7368e6b1cb239bc12f823b066e126c21582b4858f00ec115c4f90e72190c9ce825f045647147d942bd89f206ee1e681ba8577167c2cc8ff0837706ec8cb42b5a3c633aa156c59f0b323b42155c4cf086a0d82143c3371f690316062919683d73b6c7758e3f1dce16741ab40c98b3a167c7f94081851e06ac91b403b810200ec0ca8f688077020401d8ed91f423e6c7b4956d18c2020c9a08f931b8210047c8839b060d020601d837701020a1c282843f290e0fec2378ed908021d8c0f58ed91f463e4c29d9611231a463c6e0839124a23e72040c0c9050e10fc98883fb001e3b6420084171a9a3e4c7be8d1f01023e7a154cc611db10a9e2ce85991d9d0a9629f8d70854716742cf9156852316742cc90be80770c34148803b087e022ca4383fb08de10047c8918f1f3a15047d18e5b051e13b201dc29106260a1c31b956d00750a5e125855908321144ad642919db23e4c1ae8478850f3e8c72d8fa1079a0ce47c8405f861a003c02f800a80af13dc02b4115828a045213ec0432b69026601a809884f713e424e426b8a7a4e4a01ac0352b6d09a62d885be845314141ad420f8a82566a103c2c12769007e0a2801e839f13e41ec40d589e646ea064cf9106ee0354064417b851e06ac65740d59f36198c06a835d064a105c76c40d58a060ddc06a94870b96073c1fd847b0203104c26a40d59f46396c06a8fa08077396c7c98fa100763e7206ac3cd0671031e00f8f8680ef4ec49c78adc80df090c615401f80ee01bc00f8fac80ef0354134807700de007c7ee8bc7039613e47f380c71a550356037801f1dc901be037920f01aa01dc0018ee1007e4b845e381cb08562c9422e8d2680df01bc06a80031f5101be03b800301aa483c7e1801103464c446e4806f157d035606a81011db6483c630817b1f49040606a920f09e605bc03b8fa700224c447d9825f0b3a14dc95140d589e605bc29f81f8819f072c01f40b9808e083a053c59d2241007e13480770006007c97093410856100422d80a703962f9c5e380d50172033c13e8be70396348c114934103964b8422d8cdb021209ea067cd2124823e9205cd34125c2116c21d8bc717ce072c7d38d251f6e05b429f85e91f9631bc63580b91f9207e427580ce81ab10ec215820701aa13fc693924104d6040206ad11704760352103c42b1ad24384861823b24820352053c269003e4b84215848700ee011c0018edb014e07f4107947f040e3b7c680827d82da09e60ef83c71871081e0108d0f1e96031e2cc8100814f3b6c134801f00ee000c77080a7018e3b74970842b268210049208d00818f0c440c58edd045236da053cedb000601dc00f8ee1014e14fc1348edf040e0654775887909fa031a053c0a71dbd09760d5839b24690356693849b17c9029e1b2825c803f01dc1348003003e3b8c7d580a709fe3f4429f80d502da07e690394ba81ab011c1078d28814f069c7e240678a36021c266402189fe564a00fc0671a523eec0b6807700f2000c7e88fab0a7e09e47e284ff069608a434986ef0ca245942a785a30042007ca3793af077e03540fc86cb014d09e60b680770022140c0d18dcb03ef14fc2a940679f7609e403b82691dc63eac033822903ee372a114c4ff04520172033c07704d2011c0338fc483ef04240fb827b89aa09be0238481024603da0b3c4ff0e6245e48b2822b02cd09ae2ce8599220a172c8814259878e09649d840738a0630040394269800600fa12ec50300e508e62cc913e841f0c2c08641a78022069a0a1c16f09e64a8a03ecd0d18c235ea03bc07d00ee3994088cc611c7d032ea84869119ad01f603b80030bd201f4065825d0221032e03b8fab18c23b6a049c59921d101f603b8003007e01f404980cb028605f40ca8c611dd505f69078fdc82871674088853f0afa3f746308ee482233f44071cc611dc1032e065853f01c6318476f40e3a23605bc0be857c8197444c6308f3881270774001803f012607f406580e31fc603fc2e58fdf1fc208ec10740e3a59207f413d81111b05032e0658fd081270c2c04980e30a0200640a181ad09f209aa0a1d11d18c23cfa071d12118c23d0a049c4fd0b3a2d9c35182650126032e29f824c8127444c630823880fb01dc001803f00fa) (ReplayFast.packedGroup 6 0x13049d541f59f0e4ef416681f51f0e121402482cd09ee167c1ff83fd08b61004265944d071107d62428d55069614e427b83ff07fa10ac20081f4859b00cc7c042c7885601fa15ed3a30d1e1dc215ad24d2a2d09ee6118449098603da064c43d09a900ce0198f87028e3b5a019cf85006631847c340339dde00cc1558f0c80673df415a80c9006607bc025804907e639c2019c0c9056a077c00184f70a7200cc13d8599057a427c39c864327aa401c06d8df4857b0ad40ef84f7087109ee630909481930ad400184f71e2a01860ef843880673b5c27b82b5019241bc019906d03de01241f98e82806714e42cc9171256641ac2c3827b1d0600cc83891cb20d100ce0248599051e17ec308846f00c20e441c483d7006503260018f8f1dae13dc15a8c611ffa3e24025859f061604e406481731a3a043472c42b59e0e318483b42ab890a51fa06dd3c301b60aac26a83d709dd046e1e7811a8557012c1d78109053d09ee1e7946a84db0ef4a244163869a05cc0b193a083ef15d426d41e5879e079433f41f5a47e4dea0e9c59f1b2d069602e82bc82bb0e5407a405d8556017429f827302da13e40fc405d86ee017401d8d28826b017401d8fd080bb017496480a9807605f202fc30d0a0a4dc202ec2ab007609b4139800f061a017402f800b027a04d40ae8fdd061a00ec007800b0a7e13cc054859f03ea05840238eca8153063c054415d9bc238bc71b804709e60fdc6d74135861a00ec007800b00be14fc0ae8135208a011c76181a509ae05820d2c1dd073614fc01d830d049a4ba48a393d50a0a4dc48a14135873617a4186803b001e002c29f84f30152167409a804702c23b2428293710ce23b120b0c231045e0cd209ac03b061a412c28293710ce2411a054c4f3073614fc007801500764ba439c872f233a09ec9bb865b0d464624255850506320c74a56834f06a2124c23a871d0e32493c0ef8b71034206940aa80a902d201640b08cd102690576186803b001e002c02f853f1bc238bc0238daf049a38d42829371040e38c209ec03b001e0c3405a8f7280bb0aac01d826d04e60ad416382cd07360b3c02e909721220a3c0e983bd03be04f202ec00f007601743a595230b9654a202ec39b0a7e4ba402e926f09d605740fb42cf80760b4484b859f031d0b3601d8dca8593167ca5f42c7803e0af601d8f86856b003c18680b5007d0aae01d8faa854700ec7b942878a82420a13dc39b0a7e136c9bb86e9077a4c74a08427380763e62138c1ab033909b601d8fba84ab0e9412a426b84e61c0c08f42558b0e114a11fc53f0a62439a115c5992a5242f400f9094840f0e642c3827a83fb16748864073873209ca01dc03b00224c4403941eb8b2e04e20ddd58d1f5106a62b98e1482ef1814963407586aa0e6c914407383d6081c03a84f91f66077c03984391fe501ce039803a82a306c49854075840e07ac115803b0022167412f84fd00ea05dc0d480470a720c340ef81bb016a49748b8917702a106a60f5820700ea05dc133825504be3dec147862d175505de01d801102ee08ac7b8822b03fa3db431b853900761674008830d03be3ddc1cc81a925d24f546df4075840e13f412f859d03d608ac01d80110556140c7d48537047e01d4143423f84563ea431b81fd1f5e4d3c7d2422b80760044155850308764b62072c0e521b9081e01d801102ee3da20f5c03b002205dc7bc8f6904be16747b580d51ee905467ed8f8f24de375203ac42b183e0d0a01dc0750076395a03ac07500763dec7b581511ed100ee01d8663289503e6103814a81d715bc2b581c50c4d01d6075803b80ea00ec73140e3890e4f6203ac0750076038a03ac03b03d601d47d480f902a3167c27c80c880eb01d401d83290c6e05440f58fa9049a08fa03ac22b065200ec5f281eb04d63ee47e98fa903ba4c441fd800f080201d4693426b845600ec7ec423f97ca4b847b8422b83d600ec115825f0b3a13f498f86a329de3f4a115c03b1f51082629c957883d700ec7cb4195890a012c54e4111847618448ad40f980763f6a064c535051e37ca040c53d010103167c2801f1f2d023e31586088077032406285050a6e023c18681111cbe00ec9b880f880770324737859f007639740c7c28f047903160c7803b019213e4736859d032a39a406280f31c7d0316064803b09f239b412f859d032a39a431b8e670a6e09b421587390d4638fc93683ff07f63184675846f0802397c00780c4832b032429b84db0dd21c0c71f854b18c2397a0c7c1950192063a0ddd16904d50656064803b09f2023c1f7819482230324088419586ee3ab47368e6f1cba097c2c4828f0d7e08cc91b82350342056208fc6a10d62073a064c5370192141421f803b079a521c237811f06fd032629b81eb007603240dd808f032a03cc77541959fde06520f5c03b011e16740ca41bb8a6e03240dd81eb17be3de20f5c03b0412318427c81ea841300ec0dd82091f8106ee064803b0456041c2ce81bb1dba2f1c7b6422b807613f412f8fef273908267f781ba81930324282843f0076521c2379315023f1bfc8b2811f0b910326047803b01920ddcab7819589f21cc48b28c4f032906ee27c872f22e21cc48c4870122ca152c6278fea832b52b47d9414b82ae52e40ac40a3847e055a047c03b011e007c72c803b011e0ddc0a581950145)))) (q (q (q (ReplayFast.packedGroup 6 0x3eac27c837100ba01bc02e803f06e206b4058801d2a52548c0c880cb0ecd007600e80bd03663b0a05ec2650d3214cc0d680bc81970d141c8816f0ab502c60d68115025654a4a9181910ece0d141c8855a80bb02c41b58191007e4f0c02e8371229e452c0bd8e308163017403d837104a6364202ec07b007e0dc4299872f0e8a02c41b591ff03220e440d9805c816306b403d82650d32078429981291b2d01eea9485cb0e9500fe7d584f906e2310c01f806f016206443b38345072207dc39787390e4e190c03d9149026644aa058c1ad2a521cbc8cf80b1017b050c0a7821f03e502c68a491ad228901ee0b7851280df450c11c914e807f3eac01f837100de01ec27f911d224646b40b5407b9fbe01bc1b581912a5247fc1c88c4306e20c2c397874500ba00340db80bc80df00fc1b8806f09fa13fc88e807b0b96448203dc07b02da164c147912280f735f48d68d8080df0dc4621806f0b961d9c1c8874b00f645340588d9080f71d2c39c86430e5e467c0d681e11b2e04cc6c1406f98860dc47ef95290e5e467c0d681e11b2646b46cb405d803a19bc173403f9f5600fc8b5819f02a60dc402e84f900de064430a8345059e167c065406f86e2054c01f916b00ba067c0da815a80bb0ebc3b3819f01ae13e408a8141229e07ac8a5403f834a04d4621815306e200fc16481b5022a01ea01fc15306e2063401f84f300ba44aa01fc0db00de00fa06dc13501b5063602e912c81b70c2c06d814082b7056c16d816f0abe063216dd1450b2e45220adc72f261a467c0ad40cb81960b6ca8486911b650b6e986857d05c1032e397919f035a00740f080ca828304540a0812b031b3b1c2cb8eca82a70d740c882db0932054c1bb82fb031a4efcacc42db86ba064496481a707160b6c05e438b87724cca172c17d05ca0c2c1c58543075a258c2d485170ef10e2e7d58fc507133f441c0c4ff023e0f1c3578703294a274c197426ba23609ac75a42e58842471c0c895b70ece092c9e987bc833b181c992409b833a026c0be419d833a05f2135c4f3264906767d593330722069c732826b1fa1036e00882e4818700440db403180623e1c0be803501860e040d395290a5e3f940ce8fab0e723dcc32180db04d2372a1c0c547006a030c7668ecb1d8e53fc2cb8ea722e245dc1348daf01b639ea16bc15902ae052c32680fa84d30a3ca9a409b86ee0e0201ac0350712026a0c2d2551a41030e0618185033b13fc7e241859f563dcc7f295290a8e310c7328fd11fc20a3c023861105ae17ec8b8874508de45dc90e819d1b960684084877102b203dc15b95cc825b0a3c78740c382fa04b4732409ba38e56dc0c2821124c1026627f8c92806305f41b88099071254a47f290e909f246cc018873b02d2055c0aa82350342026a035d1ff28f601ac06140998a66077404c84f9264209a499243898322149cadb4099813254a429984f926490dde24c8376870f06840b4855e8703028c1ae86f703220b5620e85e281830c2c06040ad801a02b2028c53700a10b2601d82d4834b00ec0d242398a7a0b22018c4f90061009e2ce823880030004013437f80563c2a1bcc31124b9061612584e2814706140514335891e06bc245409b8b2e026a017c537005d01be186806f0169030605a93c907660424021807101824e8a16dc109065a0b6c19a437785ba0bea1bac06519aa13521b8c02b06df3e1c01d8f82811f04dc047436d80763e9a1b3c5390a6a433a068c06f01a10a961b3853b05490d9e6c6853d1ad10d9625f813083eb1bac37a81f486c7167c71b43618b3238ca1afc59922150d6e27d873886b316747f1423f847e436c299912c82eb05d47934351aa4a14cc29e905a869f167c89941b5836a31d216dc3b32792010c18582db021202d41968c6900e10d3602585de868f167c77642e78a660b9a0ecc4f703b10d0e2958056868314f483d411d89ba047219fc5991b250cf62ce8ec88677366c1a5910e80df10840c8876d00de541a19cc41523610cde242944b0c92512219ac27d012b0734a808094865b0c0c78291de86573f2c0bdc53d02f50c863b6846727810c7e244952701ee131486a40d389ee034a18dc537078e0c140284315890a10dc183c73d09a90c0621c8eec840714dc10142f386964b849a0842b080248fa178d44709a90bae2cf859d21f90ba6913940a815f02bca8742e7835a1572172c1b7007d0b860d58e3885bf14b429c8f2a85b70ecc3b341f3835a07cc13241a5834a436a16ac1a522650b4e29c9236859f0b3c8a4405189ee0142168c299056e0252056c0ad2a2909a613491510b2e4552167cd970aae453a163c5350a723ed2143c34906963612110c5350a72409a0fbc59f1fc907d61a48fed2b8502ce05986fe83c70d2c0fb411b8a0202ca067c5010a5101fe267848a805700ac7bf405786960cc2019cc4f2936046a015c1e3019e07d47c380331cb200ac02b8f66805713dc01583ff085601fc3b7828d0de21834993828683c7033c0fa8f871cb214e47c7859f0441015e0f185e9078e14e4970842b00fe113430f932b00ae0b541cb86f1095a197a015c377090e00aa067c1f51f0e00cc1638377019d0b1e7c08d1d03ff13dc0ff41f59f0a3e1c0fa8f670096306c2428f8f1cb20a3c16383fe83eb3d9c0248f87062204340fa42cd890a0ff41ff845b0892) (ReplayFast.packedGroup 6 0x1340ab81550cce0854042816f00fa0d141a480cf226902162cc8089210e04ba03ec16f03be44e42fe8e2a809b004401780830b32016c0b4807d009a02140e58072810b1664049812e809b020c017801100b605a4026934125c210042158089010a05bc75f404d807601341bc80130052044c20980c902f1024e0b781df227238ac12a913480fb05a4008802f0106166402d80a3030e0604039807d02b2091408b84a3080202240b78fd6811343848a08e1280fb1b0c9a84073a5c20bcc2158d6d04f2362202dc03b21fe432c0b79102805f00bc04184d709b201cc02d824b0112029c13b8143033e0cf202dd265044e016a039c02f0a8a0c3c05f832900e656dc044807d0a0d0226017830f016d01ce041802f0a8a0c3c04c926480bf032c01c936f0112505a017c0830256030c04995b7238e00bc26b84d9036e05a48698277026a017c0a881a31d4e037c03941518422074417e85cb032504ae0c680928187024c04184d709b206dc86d4093805e020c02d809309ae13642cc816103ce030c824402f82a200bcadb81690256471c0e38083031a054c0da4177845e05da0a9d5b702d2135c26c81b721ce054c87241b5a1b644b4895834900ed063604184d709b200440db90c482a30544017c02f0022020c1af80930b3244bc8a28349023e0f1c708402f81064994095809309b21664897802f027e0f1c35686ff0722533c824846f0579054e1a481fa8257054c0958083031a06d426b84d9036f077c99041b5a1ca436c9248e0e831b054cadb8169238e068400884b52189054e09580830b32483c8a2412b825605462e58359010504ae041809301060044095859906c244bc1cd813f827e047a095c1fd0b960d7a041c12b02a213e4041855502a614e401d901a82a713e40418539031a06d4095815127f24f2c200842b02a50636095815109f2020c2aa8539031906d6095815109f2020c2aa803b036a14e480d41b589f2020c29c812b02a24ef49fc842b0a8a0c4404585551cea454c8124083825605442aa93bd007606d4041812b02a24fe42158555277a06dc654901f264a39f20dcc483060d06de09581510aaa4ef4008818d264a39da041c12b02a215549de803b010606d605e901a810704ac0a893cb0622151404593f9085610049de80110e62136c37786e906660ef42188391063a1ce4321873122ca073c7509153219901e603c80831ee1054627c8150834f08349ea405d82e601720d2c4190ac904ee1cd93490275066e84785e0832310646a6824b278a4a2c9eb418d802240620bdc03b1edd05ae01d8fc282a3054429c816a82df047c3578703043505ae7448151825600ec0a88fa682a731347d641518256080c7d4406b8622106493a91c72b6e50ac2ff806a81870c34061414382ae0e1c0ac4137802600e2039d0e700e63a9a095c4f9025614e47d5412b8e72190c35181cf1f5502867f48d3101423faa08ac1b91cb9043e0de815481ff43746b4820b1d49032e9b79419290101be03791a0811f370c7d690a91f5d01f6187854500d7147405f406589f200d629c8e88806314e400ec1df02cd0046630801d018e007401a801124ca01ac02d809301fe089c09a806509ae166419f912f228a452c264869f264e00c40f3406580d6004401a805b09ae024c0d3811480b7166488f40118022031c00e401182fa01f4051803500220b5437b40118022019402d834d1ee50196035801d006a0044113830b0a8a022c095808f009230141c88065064a0d14a8884f90e6245c439687371f8e0e847e4408f8022007401a822702863dca008c035002201f42828c33099e110433e407d80d63f12008c01d002200d4035807d1f86023c0659036811f0c5c03590d3223a3ad427c835680fb14042e880a3026a30cc8ec810f05ba0abc17d85c9097a0b8c04740118616007403581530a6e00442a0805f026e022c869826b2236077c309807d263640da008c153061614dc0358151026a05ac27c8fab0e6252b48b28e65002206dc69e84c9208905ae035838b02a3434c71081512239056e27c8e8882a700740358e2921b6444c07f81512259053e14a8a3d037e4cda0a2c6430d46073a065c10904de02e403280ca80d7007400f8f87003a01ac7b9814507123eaa0a2d52707ae0dd40be40b78a8a0266045817c80d7007400f8371006a01ac0f3801d1ee6007c1b8803500d6007c1b884d909fe166404c811f012502661e783290d5e1c0c1979353068a44bc4b1809880d700747b9806b0972007c1b880c11cca05140a080b6828b13fc86d823f2649050e02581ef0131050627f94ac80d701ac0be409982560f8ca93406b803a007c1b88f73065201ac04c8ea707023aea035c06b0253004c0d740b7847e04a204cc01d003e0dc403581ed013202dc0ee832907be0e047148d83079e265204cd0db0a6e0262099c2190325047608e8198822b136408a412b88fa4d6a094c09921b504560b081e681c30cbc357811e81b706fc16c40cbaa0e03843b640bda64a39e2058d17122ee066c7d4401d98c2007204dc59f0b3243ea03dc4f309fe3f1a037d1b52709017605282570739007600e805d01360b9202ecfab02fa0dc400e807b00de0172017c501005d01be03d929504a634a202ec18f04c238da01fc4f309fe4452018c3eb002208a426a401d803a05140188fde803b)) (q (ReplayFast.packedGroup 6 0x370a014c063004e01e4014802f00f60212014c0790026018c0d9803b004e022c014807d2b2a018c01d93251cc101f6031803b1f4e01e6031803b004e01e4017805f00f618a4049808906a201f2049c419049616ba044c02700c600bc03d8f6a80f3004c03181b3004e022c0448079011f136404740798112024c03c405380a63a22049c0630a86065401386b90479022e93a848500dd022603c854300c606547b54079802606cc044802700c601e48b5808b011f0584156408ba64a4c2c73481b11b4502260318079002606cc013809b004e45ac39c873109b61a8c3748e5d022a046c047401389f2004a041c39927fe1b8c37286ef0e02168c996837c80f7121402d407381fa12bc861406ba2d6563402f82088027004c029c027058d00f6295871f27320ef41c883848027004402993c5004e004c6f687390d463ef47d284c91a45004e02993c5004e0aec39c806b0d46004c7ba84c91a35004e02993c5004e0aec035808509b6004c01e804100f63484039820080d7018c0138053007a01ac02d848500ca01ee0318053278a00ec013809b1f523eb40c28fa6807b014c9e2802700f6021401e806300761e14198407b80a6004c023807b278a009c03ec2bb1d1101ee0318053278a00ec013809b1b86136c3748fad1f4e34841aa807303c650447d440538022014c0138063052e37b439c81451f49014e0318311052e009c029808500f60164041805700f901ee0428027007a01ea042c17b00c501ee03183431a3501ce031802701360d0c690406fa38e069403c81c5022d014e013806300a600bc02d847b02120404251405380c60c440098297014600ec013805300b2020c037807d00e63e9c7e7807b1f9901f60138d331a4234c403dc28f00f501ce00880270e72190c26d86e900e60d2c15a937b06320ef4200839101d626fc9e88571034206fc090809d03aa059c058839b1b8501ce03983190696336c6968d3304d23482039d1110b163ea47ed82691fa901be242871f0996104c98983f880a7018c14b80270022014c15d80630076136c374870300de0d0c0b58fa70276371a037cd2719b604ec690405380761214166873d24fa0ffa009c06300760044009805309fe3eda029c013004e00441b3801300ea004401380630026014c9e2807d00763a8486390c103ca3592029c01300c6009c008805300de12bc29e8073206901f66f6932480f7097c95192d3246d01be009806f00eb004472f406f8022004c0138063052e37b49928053802600d60088fa4802713e400980630076009c01a93c500a600f403a806f017901d60298035002614e40138063278a00f4992805719d9014e03180130076406c0138013044200d49e280270136004c39c87310ca61a8c377901f1cea058c69b403580c60a5c009802700a600f401a406f8a7a410202ec3430401014e013809b0026018c01d901b00c6014c013822080b30c44045405380ae34da014c5990b3e44a2009c02900c60c4405a80630076004a014c06300a64f14014803b00f500a6013806300e6014c01d8011011200a429f8059010a0ab475b8cf500ea36b202cc53f004e0214156873909b61a8c37494d9282236c42648cd6805300ec01495971d5a0a9403781a900ba0392014c09b0076016403e80288113018c01d802720f2022404980991d5a0a9429e819b226d0266143833100c5024e70680ff21ba194c0fa405380c600ec1888053002602d202ccc6501363a8c7058cb321b2359c1cd80a5233a466c39c84db08e211cc1e0865b0dd24bc402c941105620d4c9314089a1a244641fb8eb2810b05849924029813633cc0148ce080fb0d2c12484db07921ba4a088daa80a7018c0398063052e13e4013956f00c601f4042805300c600ec26d815b0e063a8c1bd8e0a810b0f1c0318027049202142cc859f1b3d021610180628107022c1f7407d80c600ec013956f20f2020c03e8e8921a1020e7448d6880fb3a2415a83cf1d4901e6125814b034901ce01d812880df0a1c1a4853b0675018e01380632a52135c26c81b72ac501ae17f82fd048a070ca9640639f56063c0138fe480b7042402195c70ee100be12281c302b100a61e493a4804f020c0178029004e4f2c20993bd037216642ce84d709b243e40b082a6809b1ba4381813a805310645e391c72b6e092c03581a5278a0334162811700c600a41bc4027805e0c44013841924ea35345e391c72b6e01ac0c881a5278a50ac30085c7058a045c0c586b50bb207b41774027810616642ce802f0076013401384b702de43e2026c02f01060134029c59900763f2a026c02f062201342a0808b0022020c2cc805b00a652540b4807302de44d4049806f00fa3622039c5991f61014e2cc808502de44d40a281f4809b00bc041859900763f2c0268011005e020c2cc805b062201cc0aa81a100f2014c0b7913501260d246c4923300fb062c75f4053a1c243d4877807d00a6062c7554079809a004401780830b32016c1888501011205bc0498d89031601e475f409385e63dc2044c4d921c243d403e839903163aac0598c2480e71664188816900e6061c0c5808902de44d40378ebe8113438410e8eaa80e71664039807d02de3dc203ed0e121ea35b41e3839907090136008802f0106166402d803b009a3894892911721ae077c0d3404d802200bc041859900b6) (ReplayFast.packedGroup 6 0x4c5ca568d11001a3932047c04909fe52dc03c408b80263b7c009808f011609d2047c16f0026022caae404f8152004c7738013009201740478f331e763d3c0278f26811f012403a8013011e3c847918e3b1e51023e009808f010605bc7988f3d040e3922047c531002601740b78d0d1e623cf41cc808e814f004c02e8f371e8a013c7ae407580de00d4024801300ea3cec0be800f002602742e58275046d02760098f3280eb012403a802e811f05dc1744075811e004c03a8edc811f004c6db40498092009a03ac399078e187c03a82368117172c00740898ab206f4087815903020522042c5410c3a027ca4a81c7010a15b41208132810b150430e9495038e15b40bf8590801b51ec0e3800c80eb4bfc182406383060f2a024c107001d00d60098ee6801f00f427c8049006a0094007403589f2004c007803505be004c03184c7264a38fc0d18ede80c7004c01d8ede806b0124007801300c60b7c0138045002601d499280351a0206cc71f4075a53a01d2031c00f0092004c16f80850026022439886ef00c63b72042c013010a02262cc8075023a3cd2042c013264a021472383371c8102160428edc80c701141d795bb180a0d14031826d065d02168d8840f099611dca244049807a13e40528027010a012400994ad1c7d021601d859902de3f2a024c05f0092020e188818a809f0d241e380e08093017c009804f0092027ca4a81c70a8200dc63382810afe094428c82c30ad9012601d8013010a3b7c009853f0092340402b8edc8093004c29f859900923d7c0418f34809316646ce80491af1021601d808e809f017c0278013292a05a403a8138809f00ec02f801300ea0214680804f1ec23d1498b8f36809f14fc00980750e721a8c01d87350ee63404027828f087248dc2fc81d703b6068476f8159281e022412882a105820adc161875914d23b9c98b86111e69021600980750a7e013ca5687350d7a1dcc776828f087248dc2fc81d703b60684332815902aa503c11a8c6704a208cc0c982a10582511c07482f1010a096c3ac4085894e27349918a3b0ce6178a03ac5990b3e3d8a02fc4f9001d00de2a09452804b009402f400d830e02b4006803680bf017ca0b94950346563a031c3830646482c193405d89e613fc79e40538a72014a024c399027d01060c58e64805301040de80af0611003e014800f009200ec09a805d04ee089cab1405d826a00ec2ce801300ea00ec2cf859d09b24554282816128624b647654049807a003c02480270026017403140498052009c00784d90026058476f816f1ee2072c7254037830e51ecace9403006e4a0c141846a801f00f4014800f010a022c009809d0a66029c0248ef90626180caa340a7813a14fc052c0131dc102760398029011602e49928093802638fa042c029002602147818ef70a7a024c0d993251c81024e04583811ee102160458029002602e404980b9069a021477140938116004c0498edf002605047704093802639241c08e4a811700a4045800f826a003c0d782a28117004c76e8093002600bc0458ee30a72004c0b78ee127f215542158ca91df5022e0148093005e51ec0d0808b002605bc77081b327f215540af8e408127004c0c78eec8117004c0188f3a810b0aac03e4029810a00a42cc80131dc6041c7744049820e029a014c06f0092022c014801300f2024c04e80a7014a3c9c0ba93251c99029e06c80aa814b0eb41b48427064d0276049804900264ef47714099a95a3922024c08b0092024a03ec04b013901260098edb002600a476e804900fa026405283512649029600980291dba012403e80990096067404ec48505ae19a490a866501f502666d08e55025a394203ec3ad12c60d3417683451c823bdc0d092328093012403e8eed1b6e04b47734093807a00a40098edd011f004c76f83811dc1022e0428013020e3b8a044c25b02e251ba042c02900f101f62a183ad180901ee79381071e4101e60098edc80eb089c7aa406f8076009a014c029002600bc01d8ee2805f004c76f4029805e00a4013806f05e601ce0098ed480df00a4031c013068d00a60178029004e018c01e406b80260172031c01300ae14fc770805d8aaa3b52014c013005201746848d19024e343a02ec029002600f402e853d0a7e3d3202ec057004d00f60098eda805300a4017c0131a0100a60148027005e14f401e80131e0500be0148027002600ba029c1df22e900be15a8167077a00d41a181dd0e3e01247204029802636f40098d09004e004c014803d1de500a60178f2b00523bca01ac05d09b500be91392768053012c2a181e2804f3b8c009c4f9004e018c0178011005237b4009402f805e01ba009c011005200d4009806300a601d40e58f6c80a700440138073264a3e9201ac029006a00440138366806b004c0d98029002200d49928e5e806b00d4014c05300c600ec013806b004e018c029802f00260c440c58029011e3a24014405380c6009c03782bb00a600a201bc15528064a0c01b402980f601e40148063004e00bcab7807c805f00bc1258093013e18a203ec0270136004c031831100f2062c0148fa920e6397203cc07900f70db403140798026018c03c81cb1ed501e6013806300de00a40dd807880df0c4420c824b2b6e49d40d2845100de033407380ee80f300a4013809b09b63ea43818e5d0232))) (q (q (ReplayFast.packedGroup 6 0xe42e590b905a500e616984eb007e04f42f7402d8026026400082f505f2073404782950a82146c09080c12836009617b82f50132022c12780888027026400082f505f2073417b8109008600e4a4083b126de11fc038844300461354a8393c1083e47a2000c1090086020c01682b905320c7c00083910106022c04c8109008600b415c8299008a396c14681a11f2e009406080d1012604f400991dd214d009608480430106022c0d0802d051a0ae414c804500020e447cb809d08de435426783b503824f6421182928003020c04580990212010c01682b90532011472d8371034201c4012829f2a8e0734184813d001202d40118f970002541c9e082350486108c26790d508de053434b870325860f2485a409da32a429a047c08b0916016a041c109010600cc28d82d1051a027c11a81a10142007c0a6808f0d29024600f80a08107024404e8033013e020c14281c88143022c04c8f868107026408480932a020344041409d813a00e2048c1230116026404f82bf0066042402d848b007202449b784d50126107c2369506813f00cc62893c0813b0244a934099801a025e0458f98812b16640304093865a0252045c0430116104c01d810909aa11ec39e827b07fd022e3b695070506062408480430116021c07b82b307f5023e8bb8c8f1f21022e04581090945022e9a0876d057e016c23d950701ba1352044c76d28c24f02043c10900861334005808729ee476417c952a80bb05348cf84f900b90216084829c81070ed4012c109008601c410993a28017010c26680230015000e0018024803b000c00e407d8006044203dc00306b501e600192a680ef000c8394075800609c2039c00302cd01be001824c80d7000c0fc4065800652fa031c0032a75018600192ae80bf000c39c405d80061cba02bc003244901566fb81ad1961013e0018056806700240c5400b8012002a016c0fb06ca03d2004c009001a00b2009c3cf079a42ca004c581000b0024009800506160c34144828b0baa174c8e8401380aa13f41888f87003e16747f280291f550026001803306220024027874b061a3f14102801280670024027805506220c347e28e6500663f9202ac3111fc5013e18880c680130dc4027800900ba098c99f810900a9017600f804f0012137c081805d012e0c4418784df091612ec2e4405d86220c3426f801f009e0bd42e4845f088a016c771405586223b8a027c3111ee5013600184ff0b590126242804b020e3184a2e833700f90116006801f06e100d631081c5048a042c16540038a6e00d400682c70006007c29c9074807b06fca3d40358a723e42017c26705dd00a629e873904be0a3c32186bf01da4a5a013c2731f2900960d592e6803b013426d4019808e0432009c4ff0e624a8c377916502d24b7c9b581d5068a4662007c01f001a00441bf400d80de00f40098ee3001e004c76f800d0126047c03986af090a4cec082400f804e003c02f8019001a004c76a8089090a00741fe85ab02b100760228485024203dc1fe94650822013a00cc013004a3ca400980251e4e009400e852b001a004c00c8ef2803b009400e84f900be00a401d81a304ee1cc48b28114805300940098f270052009400e801305d63c9c01780251f4e00340098ca90856512c779402f8026009403d800e804b01bc00e800d061e00942a285070ef100a6035800c804b009c014800d003a13e40098025003214ac01793251c7d0096014800d003a13e402f802506a23a24017c16102c900a601480131dc900a602f81a300263b8c006801d00be0c3c00783390a0e0664014818b001a007402f8025005e028412f80d4805f04e40b98d228053004c7b2401d801a017c01480d70052004c00e8f291e4e004c006805f004a003c7958f2306724a740178f211e5e39141a4859f0c35007600980491e9e0124009800d00be0094014801d032e3d4479d8f330e264cf4726401d8026003402f8025001e0b7c1c68035003a3cea024c013001a017c27c929d009201847ae4049801a017c94e84f900520184006805f001e0ce4031802500263d847a28f370692015403b8e5502d202b2017c00d032e017a014c0a900be003409b8013001a017c0078029009207c40178f4e8093003402f801300523ca40ef8f3d004a0b7c7ae859f02cd00a60098edb00263b8c009800f001a017c0148d0102e60c54024404f899649ca024c013001a017c0128ef51dfa1e1403b402f890610da014d5bb08360dca00cc61928a50036052800d00be00a4024830d0a060064a4a8169005e004c01d80651ead01260548029801e004c01480490b9609d40278ede809300a4006805f038e52540078049006e1464107404980260034014805f038e51eca4a8169062e012402e8f2300cb0a3c8b1405d8b3e013e00980311db501267a28f371e5e096468c40298026003c02f800d010a00a401a83172ade027479d801300ca0f1c8bd8f288053004c014805d001e017c0068085062e01242cf804f01323c8a027c01300f207a40188f288053003c009805f001a525404f8241048e071c041857f05f2085c014921b0722004c007805f001a021418b956f0092167c7728edd278e3b7a024c013014e3cba01ac59f1ead0036052803500de0032017c03b00263c9a006c04f011600bc03a804f0092004c0478f2709fe003c2ac8013013a) (ReplayFast.packedGroup 5 0x40098dc8805305b403540238046337a012ced900023702011c0011a0d00862cd8028803b005c0624005801a001200bc00d1f2d004e2cf8080801f316c7cf4009808a00242aa8f9880133e5c004801327b2003c7cf85990406000478d40138002121c78d40099db2004c7cb80091cb63e6400792e1006e2f1c21584eb1f3e166403c4009802e004c7cb80091f26003c1cd801d266a1bf432a9189253242ec01080d31ab50086023806928f600f40a781a10242057200ed341006e2f1c20084eb012a3e7a00bc0131f2e003c00485e91bf237fc9708037085613ac116859900f2013c72d81cb19bd004e6e08f97001e3df40098009003a42bc00b822b00a10076007854125c20164071842b05220762009c00900263e7c00b8f17178e42ba009c00f0012166411d80510025005e00b84010636003a009d52100ae06ac851400f84e642d40079067001242b42aa8487006e3e5c85284eb002637ec00e93d91f3d00762cc801c80274d04970845b090e002404c93d90851003e00490ad216a15549a08f9708024294007825d1bf6000478c400f84763c640798f9e8013003c0048011003e3b5a007cf99007631840078ed880130024630800b801a3b62004c17d061609fc00480a3029e00d406d8375024a120491181ed005d00260068f1a8003000426680090042008c9e080130016146c04680bb004a0bdc0424025804600049e0800b0212004c00482d10a35008e01080090002133401684d5097e146c9c4806d05f2008c00580850175008e004802d0042135425f851b01324e2415b824f0b56541a010c00900024e8c04584cf064200b403f83af0072008c28d80212a0e107c01281308043008c28d808b001200042678321005a008419a40238072022c0048001099e0c840168335099a02649c482b700da093c17c841f04fa008ca8340398116002400084cf064200b419a809908da019ca839389056e107c127402d80121dc415b805a80430a0c0434013800213349e083210016135409180bb06064762004c091012d000600082f500121dc414a805a8013004c04c800105ea0be40e682f70342022c237802d097e12f4240851b051a00241c883b3004a0dc401f8021046a020ca838039232a558c02e4039869e00e2010c08b01320684009846f005a12fc28d828d00120e44000803f05ea0be40e683b30902133c17b876d27821004010813d23b10086021834f004201848804043a32a558c27c8061218900fe04e8f968013000401684cf0132010c08482f700e200fc04193c1010a002414f408580664762041c5ab23d100fe02181092a0e01c404280098012008c05a4039a1b6)) (q (ReplayFast.packedGroup 4 0xc000803b1b8e3edc00487050dd604ec7e18619090a066493a832b1f9d001e1b68003800e3dfc00784ff00d605b400380030622348400c850e801f3e44003c0071efa3b6401280090e0a1bac0078c611f2607d409d8f9b1f2e14040cc8fa309ee004a007d56d00f63e82004c6990c86315c1128074800f077c001c003001e001c00a8d20800f000c27f80070011003e0398231045e45cc8b040099dae3b6c00f8300800f000c022800700120aec0394009807649d424280f10039001e1888019000613fc00392751a9a11bc242842b1cba018c7d4400780060c4400c804506e2004400084ff01360194026825f1f6a39747d28dc31f623eb47d9807d00b23ebc03b85431f51000e00a83711f22001c0118d0727161aac8cf8c5b1f3e041c93a8bc71aae11bc24280032ae63e5a003ced90002001c2aa8009178e3e5c02a8f9f195a0a6a003c0011f460a3c8b086ab233e001c7cb84851b8249d400740079f460a3c8b086ab233e0c4400c8e5b000e11bc93a8f9f18b6009200ac02b1f2200ac00a801b0aaa3e5c15481ff1f2500ae27f80290055006e7be800322c21aac8cf8ed9004a316c7cf810724ea3e4c242801b1f2d000e1478fa304620a3c006803b00e636043358f45211a00040b680031c4d00767cb8f85003a3f0c7708fdb09fe) (q (ReplayFast.packedGroup 3 0x5c1fb8040802f00540018fe4801b0034003800f0022002c0018015002e017c11583630356088c9ba85cb2a45005e008800f000600246e54015808a002a009c0031cc900461b8800d800600347cc400f80063eaa003c4f904e6001a005c0031f31001e27b8fc50007000c00680270006003476c8007004a002c00b80f1028e3e7c7c9859900a1002e007800b0005003e003855500060124242804b00760c44000800f0a860b341fe936301f203ec86a80f700320484168400f832a001e001800d1ed1000e01d80031ede000c7b480031ed6001c118822f00a5001e00180311ed5000e01d80031dbe000c1b78c61000e) (ReplayFast.packedGroup 2 0x28011000e002c00780030002003402f806b001205b400b80211b2a00cc71a400d8002000c00a800f0016001c00983f700de4552002c00100060d62000c0110016001c0148015000e003c0088003000a074c6cb8d3d00be344432180010682338a002c00b0006001c007800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30136 : (runProg 6 (evenMask 217) (s30136,get4 s30136 0) p30136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h83 h85 h89 h104 h110 h114 h119 h121 h124 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s30136 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R Z7406 u13 13),(R u65 Z24 65)⟩,⟨(R u32 Z1216 32),Z4967,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨Z3141,(R Z6965 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z320,Z4346,Z7525,Z320⟩,⟨(R u96 Z1450 96),(R Z5177 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2337,(R (R Z6302 u13 13) u85 85),Z2337,Z2337⟩,⟨Z3456,(R Z7080 u13 13),Z3456,Z3456⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R Z4588 u127 127),(R Z7741 u41 41),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1650 96),(R Z5402 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3665,(R (R Z7200 u10 10) u13 13),Z3665,Z3665⟩⟩,⟨⟨Z1028,Z4803,Z1028,Z1028⟩,⟨Z1899,Z5582,Z1899,Z1899⟩,⟨(R u55 Z2810 55),Z6855,(R u55 Z2810 55),(R u55 Z2810 55)⟩,⟨Z3879,(R (R Z7310 u11 11) u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4212,(R (R Z7429 u13 13) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5014,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨Z2182,(R Z6035 u10 10),Z2182,Z2182⟩,⟨Z3193,(R Z7002 u41 41),Z3193,Z3193⟩⟩,⟨⟨Z352,Z4402,Z7566,Z352⟩,⟨Z1519,(R Z5291 u127 127),Z1519,Z1519⟩,⟨(R u48 Z2362 48),(R Z6409 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,(R Z7108 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z764,(R Z4646 u127 127),(R Z7780 u41 41),Z764⟩,⟨(R Z1759 u114 114),Z5445,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u124 Z2671 124),(R (R (R Z6767 u11 11) u75 75) u85 85),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3758,(R (R Z7228 u10 10) u85 85),Z3758,Z3758⟩⟩,⟨⟨Z1095,Z4829,Z1095,Z1095⟩,⟨Z1934,(R Z5624 u127 127),Z1934,Z1934⟩,⟨Z2946,(R Z6884 u10 10),Z2946,Z2946⟩,⟨Z4002,(R (R (R Z7330 u11 11) u75 75) u83 83),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4264,(R Z7460 u13 13),(R u65 Z221 65)⟩,⟨Z1348,(R Z5072 u127 127),Z1348,Z1348⟩,⟨Z2232,Z6131,Z2232,Z2232⟩,⟨Z3326,(R (R Z7038 u10 10) u13 13),Z3326,Z3326⟩⟩,⟨⟨Z498,Z4462,(R Z7643 u85 85),Z498⟩,⟨(R u96 Z1557 96),Z5333,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),Z6533,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4718 u127 127),Z7816,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1815,(R Z5480 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2712 113),(R Z6788 u13 13),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3799,(R Z7262 u10 10),Z3799,Z3799⟩⟩,⟨⟨Z1137,Z4876,Z1137,Z1137⟩,⟨Z1981,Z5696,Z1981,Z1981⟩,⟨Z3025,(R (R (R Z6919 u11 11) u75 75) u83 83),Z3025,Z3025⟩,⟨Z4054,(R (R Z7360 u11 11) u75 75),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z277,Z4308,(R Z7488 u13 13),Z277⟩,⟨(R Z1385 u11 11),Z5118,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2275 112),(R (R (R Z6242 u11 11) u75 75) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3392,(R (R Z7059 u11 11) u75 75),Z3392,Z3392⟩⟩,⟨⟨(R Z612 u75 75),Z4516,(R Z7664 u85 85),(R Z612 u75 75)⟩,⟨(R u32 Z1582 32),Z5373,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2514 113),(R Z6719 u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R (R (R Z7180 u10 10) u11 11) u75 75),Z3632,Z3632⟩⟩,⟨⟨(R Z958 u17 17),Z4752,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1852,Z5524,Z1852,Z1852⟩,⟨Z2770,(R Z6816 u83 83),Z2770,Z2770⟩,⟨Z3848,(R Z7286 u10 10),Z3848,Z3848⟩⟩,⟨⟨(R u55 Z1163 55),Z4939,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R (R Z2027 u104 104) u119 119),Z5797,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6939 u13 13) u41 41),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩,⟨Z4096,(R (R (R Z7380 u11 11) u41 41) u75 75),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4164,(R (R (R Z7411 u13 13) u83 83) u85 85),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),Z4972,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5975,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z6970 u83 83),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z333,Z4362,Z7533,Z333⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5202,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2341,(R Z6330 u13 13),Z2341,Z2341⟩,⟨Z3463,Z7086,Z3463,Z3463⟩⟩,⟨⟨Z702,Z4598,(R Z7748 u41 41),Z702⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5414 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2628,(R (R Z6752 u10 10) u85 85),Z2628,Z2628⟩,⟨Z3675,(R Z7205 u10 10),Z3675,Z3675⟩⟩,⟨⟨Z1034,Z4807,Z1034,Z1034⟩,⟨Z1919,Z5589,Z1919,Z1919⟩,⟨Z2866,Z6860,Z2866,Z2866⟩,⟨Z3883,(R (R Z7314 u11 11) u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z175,Z4226,(R Z7444 u13 13),Z175⟩,⟨(R u25 (R u9 Z1264 9) 25),(R Z5028 u127 127),(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R Z2188 u110 110),(R Z6050 u83 83),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7009 u41 41),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z378,(R Z4418 u127 127),(R (R Z7573 u83 83) u85 85),Z378⟩,⟨(R u32 Z1523 32),(R Z5312 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R Z6425 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,(R Z7113 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R Z771 u75 75),Z4658,Z7795,(R Z771 u75 75)⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R Z2677 u114 114),(R (R (R Z6772 u11 11) u41 41) u75 75),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3762,(R (R Z7232 u10 10) u85 85),Z3762,Z3762⟩⟩,⟨⟨Z1100,Z4839,Z1100,Z1100⟩,⟨Z1948,(R Z5646 u127 127),Z1948,Z1948⟩,⟨(R u124 Z2985 124),(R Z6888 u83 83),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4014,(R (R (R Z7335 u11 11) u75 75) u85 85),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4272,(R (R Z7471 u13 13) u41 41),(R u65 Z233 65)⟩,⟨Z1352,Z5080,Z1352,Z1352⟩,⟨(R Z2240 u75 75),Z6146,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3335,(R Z7044 u10 10),Z3335,Z3335⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4476,(R Z7647 u85 85),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1561 96),Z5340,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2461 48),Z6547,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3578,(R Z7156 u41 41),Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4735,(R Z7822 u41 41),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨Z2742,(R Z6794 u85 85),Z2742,Z2742⟩,⟨Z3820,(R Z7267 u10 10),Z3820,Z3820⟩⟩,⟨⟨Z1141,Z4899,Z1141,Z1141⟩,⟨Z1990,Z5721,Z1990,Z1990⟩,⟨(R (R Z3051 u121 121) u127 127),(R (R Z6924 u11 11) u75 75),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩,⟨Z4066,(R (R Z7365 u11 11) u75 75),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z288,Z4318,(R (R Z7494 u41 41) u83 83),Z288⟩,⟨(R (R Z1411 u75 75) u83 83),Z5146,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z6254 u11 11) u75 75),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3397,(R (R Z7063 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨Z617,Z4530,(R (R Z7670 u41 41) u85 85),Z617⟩,⟨(R u96 Z1603 96),(R Z5381 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),Z6729,(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3639,(R (R (R Z7185 u10 10) u11 11) u75 75),Z3639,Z3639⟩⟩,⟨⟨Z989,(R Z4767 u127 127),Z989,Z989⟩,⟨Z1859,Z5544,Z1859,Z1859⟩,⟨Z2780,(R Z6821 u85 85),Z2780,Z2780⟩,⟨Z3855,(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),Z3855,Z3855⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4944,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z5810 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,(R Z6944 u13 13),Z3105,Z3105⟩,⟨Z4116,(R (R Z7386 u11 11) u75 75),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4186 u127 127),(R (R Z7417 u13 13) u83 83),(R u65 Z127 65)⟩,⟨(R u96 Z1238 96),Z4981,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,Z5991,Z2165,Z2165⟩,⟨Z3163,(R Z6977 u85 85),Z3163,Z3163⟩⟩,⟨⟨Z344,Z4382,(R Z7546 u41 41),Z344⟩,⟨(R Z1490 u13 13),Z5225,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2345 u110 110),(R Z6349 u83 83),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3488,Z7092,Z3488,Z3488⟩⟩,⟨⟨Z718,Z4616,Z7767,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5422,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2651 u50 50),(R (R Z6757 u10 10) u41 41),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3710,(R Z7210 u10 10),Z3710,Z3710⟩⟩,⟨⟨(R Z1039 u83 83),Z4816,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R Z6864 u41 41),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,⟨Z3976,(R (R (R (R Z7320 u11 11) u75 75) u83 83) u85 85),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z185,Z4246,(R Z7450 u13 13),Z185⟩,⟨(R u25 (R u9 Z1273 9) 25),(R Z5041 u127 127),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z6106 u11 11) u75 75),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R u55 Z3229 55),(R Z7017 u41 41),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z385,Z4432,(R Z7591 u83 83),Z385⟩,⟨(R u32 Z1533 32),Z5318,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R Z6458 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,Z7132,Z3524,Z3524⟩⟩,⟨⟨(R Z775 u75 75),Z4674,(R Z7801 u41 41),(R Z775 u75 75)⟩,⟨(R (R Z1789 u3 3) u33 33),Z5466,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u49 Z2687 49),(R (R Z6777 u11 11) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3767,(R Z7248 u10 10),Z3767,Z3767⟩⟩,⟨⟨Z1105,Z4859,Z1105,Z1105⟩,⟨Z1960,(R Z5671 u127 127),Z1960,Z1960⟩,⟨Z2999,Z6895,Z2999,Z2999⟩,⟨Z4024,(R (R (R Z7340 u11 11) u75 75) u85 85),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z261,Z4280,(R Z7476 u13 13),Z261⟩,⟨(R Z1356 u89 89),(R Z5087 u127 127),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6183 u10 10) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z7048 u10 10),Z3352,Z3352⟩⟩,⟨⟨Z565,Z4486,(R Z7652 u85 85),Z565⟩,⟨(R u32 Z1574 32),Z5346,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R Z6647 u41 41),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,Z7171,Z3613,Z3613⟩⟩,⟨⟨Z920,Z4739,(R Z7830 u41 41),Z920⟩,⟨Z1832,(R Z5498 u127 127),Z1832,Z1832⟩,⟨Z2749,Z6800,Z2749,Z2749⟩,⟨Z3824,(R (R Z7273 u10 10) u41 41),Z3824,Z3824⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4920 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1999,(R Z5760 u127 127),Z1999,Z1999⟩,⟨(R u124 Z3086 124),(R (R Z6929 u11 11) u75 75),(R u124 Z3086 124),(R u124 Z3086 124)⟩,⟨Z4076,(R (R (R Z7370 u11 11) u41 41) u75 75),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4330,(R Z7500 u83 83),(R Z295 u66 66)⟩,⟨(R u32 Z1418 32),Z5159,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2303,(R (R Z6262 u11 11) u75 75),Z2303,Z2303⟩,⟨Z3434,(R Z7068 u13 13),Z3434,Z3434⟩⟩,⟨⟨Z654,(R Z4550 u127 127),(R Z7676 u85 85),Z654⟩,⟨(R u32 Z1639 32),Z5385,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u49 Z2578 49),(R Z6735 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3645,(R (R (R Z7189 u10 10) u13 13) u83 83),Z3645,Z3645⟩⟩,⟨⟨Z997,Z4789,Z997,Z997⟩,⟨(R Z1866 u104 104),Z5553,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2785 u114 114),(R Z6828 u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3869,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3869,Z3869⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z4951 u127 127),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2045 48),(R Z5837 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3117,Z6953,Z3117,Z3117⟩,⟨Z4130,(R (R Z7396 u11 11) u75 75),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4198,(R (R Z7424 u13 13) u85 85),Z159⟩,⟨(R u96 Z1245 96),Z4993,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2172,Z6006,Z2172,Z2172⟩,⟨Z3182,(R Z6994 u41 41),Z3182,Z3182⟩⟩,⟨⟨Z348,Z4390,Z7552,Z348⟩,⟨(R (R Z1514 u85 85) u89 89),Z5269,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z6361,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3496,(R Z7099 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R Z723 u110 110),Z4626,Z7775,(R Z723 u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5432,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2661,(R Z6763 u10 10),Z2661,Z2661⟩,⟨Z3733,(R (R Z7218 u10 10) u83 83),Z3733,Z3733⟩⟩,⟨⟨(R Z1064 u17 17),Z4824,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1930,Z5611,Z1930,Z1930⟩,⟨(R u49 (R u25 Z2902 25) 49),Z6872,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,⟨Z3988,(R (R (R (R Z7325 u11 11) u41 41) u75 75) u83 83),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4256,(R Z7455 u13 13),(R Z189 u66 66)⟩,⟨(R u25 Z1312 25),(R Z5056 u127 127),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2223,(R Z6118 u83 83),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7022,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z403 u104 104),Z4442,(R Z7610 u83 83),(R Z403 u104 104)⟩,⟨(R u96 Z1547 96),Z5328,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),(R Z6474 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3536,Z7143,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4690 u127 127),Z7809,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,Z5474,Z1808,Z1808⟩,⟨(R u55 (R u49 Z2694 49) 55),(R Z6783 u13 13),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3774,(R Z7257 u10 10),Z3774,Z3774⟩⟩,⟨⟨Z1119,Z4864,Z1119,Z1119⟩,⟨(R (R Z1974 u104 104) u110 110),Z5685,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3016,(R Z6903 u10 10),Z3016,Z3016⟩,⟨Z4042,(R (R Z7354 u11 11) u75 75),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4290,(R Z7481 u13 13),(R (R Z269 u2 2) u5 5)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨(R u48 Z2260 48),(R Z6227 u10 10),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3378,(R (R Z7054 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z591 u10 10),Z4506,(R Z7659 u85 85),(R Z591 u10 10)⟩,⟨(R u32 Z1578 32),Z5356,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2499 49),(R Z6714 u10 10),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3617,(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83),Z3617,Z3617⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4743,Z7846,(R (R Z934 u66 66) u114 114)⟩,⟨Z1843,Z5515,Z1843,Z1843⟩,⟨(R Z2756 u50 50),(R Z6809 u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3830,(R Z7280 u10 10),Z3830,Z3830⟩⟩,⟨⟨(R u55 Z1152 55),Z4933,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2021,Z5777,Z2021,Z2021⟩,⟨(R u124 Z3093 124),(R (R Z6933 u13 13) u83 83),(R u124 Z3093 124),(R u124 Z3093 124)⟩,⟨Z4084,(R (R Z7375 u11 11) u75 75),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z300,Z4338,(R Z7506 u85 85),Z300⟩,⟨(R u32 Z1430 32),Z5170,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2333,(R (R Z6285 u11 11) u75 75),Z2333,Z2333⟩,⟨Z3451,(R Z7073 u13 13),Z3451,Z3451⟩⟩,⟨⟨(R Z667 u73 73),Z4570,(R Z7685 u85 85),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z5395,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u55 (R u49 Z2588 49) 55),(R Z6741 u41 41),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3658,(R (R (R Z7195 u10 10) u13 13) u41 41),Z3658,Z3658⟩⟩,⟨⟨Z1010,Z4793,Z1010,Z1010⟩,⟨Z1873,Z5566,Z1873,Z1873⟩,⟨(R u55 Z2796 55),Z6845,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3875,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3875,Z3875⟩⟩,⟨⟨(R u32 Z1209 32),Z4959,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2130 u121 121),(R Z5849 u127 127),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3127,(R Z6961 u83 83),Z3127,Z3127⟩,⟨Z4142,(R Z7401 u13 13),Z4142,Z4142⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R Z7408 u13 13),(R u65 Z26 65)⟩,⟨(R u32 Z1218 32),Z4969,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2150,Z5958,Z2150,Z2150⟩,⟨Z3151,(R Z6966 u83 83),Z3151,Z3151⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4348,Z7526,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5181,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R Z6310 u13 13),Z2338,Z2338⟩,⟨Z3458,(R Z7082 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4590,Z7745,(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1652 96),Z5404,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2604 113),(R (R Z6749 u10 10) u13 13),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3668,(R (R Z7201 u10 10) u13 13),Z3668,Z3668⟩⟩,⟨⟨Z1029,Z4804,Z1029,Z1029⟩,⟨Z1905,(R Z5583 u127 127),Z1905,Z1905⟩,⟨(R u55 Z2813 55),(R Z6856 u41 41),(R u55 Z2813 55),(R u55 Z2813 55)⟩,⟨Z3880,(R (R Z7311 u11 11) u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z172,Z4216,(R (R Z7431 u13 13) u85 85),Z172⟩,⟨(R u25 Z1258 25),Z5015,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R Z2183 u110 110),(R (R Z6038 u11 11) u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3202,Z7004,Z3202,Z3202⟩⟩,⟨⟨Z353,Z4406,(R (R Z7568 u83 83) u85 85),Z353⟩,⟨(R u32 Z1520 32),Z5292,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R Z6410 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3506,(R Z7109 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z765,Z4650,(R Z7781 u41 41),Z765⟩,⟨(R (R Z1761 u66 66) u114 114),Z5447,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u124 Z2672 124),(R (R Z6769 u11 11) u75 75),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3759,(R (R Z7229 u10 10) u85 85),Z3759,Z3759⟩⟩,⟨⟨Z1096,Z4831,Z1096,Z1096⟩,⟨Z1937,(R Z5631 u127 127),Z1937,Z1937⟩,⟨(R (R Z2970 u50 50) u60 60),(R (R Z6885 u11 11) u75 75),(R (R Z2970 u50 50) u60 60),(R (R Z2970 u50 50) u60 60)⟩,⟨Z4006,(R (R (R Z7331 u11 11) u75 75) u83 83),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4266,(R Z7467 u13 13),(R u65 Z225 65)⟩,⟨Z1349,Z5076,Z1349,Z1349⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z3328,(R (R Z7040 u10 10) u83 83),Z3328,Z3328⟩⟩,⟨⟨Z501,(R Z4466 u127 127),(R Z7644 u85 85),Z501⟩,⟨(R u96 Z1558 96),Z5334,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),Z6535,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,(R Z7152 u41 41),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4730 u127 127),(R Z7818 u41 41),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1817,Z5481,Z1817,Z1817⟩,⟨(R u113 Z2713 113),(R Z6791 u13 13),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3800,(R Z7263 u10 10),Z3800,Z3800⟩⟩,⟨⟨Z1138,Z4881,Z1138,Z1138⟩,⟨Z1984,(R Z5701 u127 127),Z1984,Z1984⟩,⟨(R u124 Z3033 124),(R (R (R Z6920 u11 11) u75 75) u85 85),(R u124 Z3033 124),(R u124 Z3033 124)⟩,⟨Z4058,(R (R Z7362 u11 11) u75 75),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z281,(R Z4310 u127 127),(R (R Z7489 u83 83) u85 85),Z281⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5128,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z6243 u11 11) u75 75) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3393,(R (R Z7060 u11 11) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R Z613 u75 75),Z4518,(R Z7666 u85 85),(R Z613 u75 75)⟩,⟨(R u96 Z1599 96),Z5374,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2516 113),(R Z6724 u41 41),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z3633,Z3633⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4760,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1853,Z5525,Z1853,Z1853⟩,⟨Z2774,(R Z6817 u83 83),Z2774,Z2774⟩,⟨Z3849,(R Z7291 u10 10),Z3849,Z3849⟩⟩,⟨⟨(R u55 Z1164 55),Z4940,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R (R Z2028 u104 104) u119 119),Z5800,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6940 u13 13),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,⟨Z4098,(R (R (R Z7381 u11 11) u41 41) u75 75),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4166,(R (R Z7413 u13 13) u83 83),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u96 Z1232 96),Z4973,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2161 u10 10) u41 41),(R Z5977 u83 83),(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R Z3156 u121 121),(R Z6973 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z334,Z4370,Z7534,Z334⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5206,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R Z2342 u110 110),(R Z6338 u13 13),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3464,(R Z7088 u41 41),Z3464,Z3464⟩⟩,⟨⟨Z703,Z4600,(R Z7751 u41 41),Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6754 u10 10),Z2647,Z2647⟩,⟨Z3684,(R Z7206 u10 10),Z3684,Z3684⟩⟩,⟨⟨(R Z1036 u83 83),(R Z4812 u127 127),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1920,Z5591,Z1920,Z1920⟩,⟨Z2879,Z6861,Z2879,Z2879⟩,⟨Z3885,(R (R Z7315 u11 11) u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z176,Z4228,(R (R Z7446 u13 13) u41 41),Z176⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5030,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨Z2189,(R Z6054 u85 85),Z2189,Z2189⟩,⟨(R (R Z3210 u110 110) u128 128),Z7013,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z379,Z4422,(R (R Z7576 u83 83) u85 85),Z379⟩,⟨(R u32 Z1530 32),Z5314,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z6426 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3517,(R Z7115 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R Z772 u75 75),Z4666,(R Z7797 u41 41),(R Z772 u75 75)⟩,⟨Z1770,Z5457,Z1770,Z1770⟩,⟨Z2681,(R (R Z6773 u11 11) u75 75),Z2681,Z2681⟩,⟨Z3763,(R (R Z7233 u10 10) u85 85),Z3763,Z3763⟩⟩,⟨⟨Z1101,Z4840,Z1101,Z1101⟩,⟨Z1950,(R Z5662 u127 127),Z1950,Z1950⟩,⟨(R u124 Z2988 124),(R Z6889 u85 85),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4016,(R (R (R (R Z7336 u11 11) u41 41) u75 75) u85 85),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4274,(R (R Z7472 u13 13) u41 41),(R u65 Z238 65)⟩,⟨Z1353,Z5081,Z1353,Z1353⟩,⟨(R Z2241 u75 75),(R (R (R Z6170 u10 10) u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3337,(R Z7045 u10 10),Z3337,Z3337⟩⟩,⟨⟨(R Z508 u73 73),Z4478,(R Z7649 u85 85),(R Z508 u73 73)⟩,⟨Z1570,Z5342,Z1570,Z1570⟩,⟨(R u48 Z2465 48),Z6570,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3579,(R Z7157 u41 41),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4736,(R Z7824 u41 41),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z5493 u127 127),Z1822,Z1822⟩,⟨Z2743,Z6796,Z2743,Z2743⟩,⟨Z3821,(R Z7269 u10 10),Z3821,Z3821⟩⟩,⟨⟨(R Z1142 u85 85),Z4907,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u55 Z1991 55),Z5723,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u124 Z3080 124),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u124 Z3080 124),(R u124 Z3080 124)⟩,⟨Z4070,(R (R Z7367 u11 11) u75 75),Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z289,Z4322,(R Z7495 u83 83),Z289⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5151,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6257 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3399,(R (R Z7065 u11 11) u75 75),Z3399,Z3399⟩⟩,⟨⟨Z647,Z4534,(R (R Z7671 u41 41) u85 85),Z647⟩,⟨(R u96 Z1604 96),Z5382,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2575,(R (R Z6732 u11 11) u75 75),Z2575,Z2575⟩,⟨Z3641,(R (R (R Z7186 u10 10) u11 11) u75 75),Z3641,Z3641⟩⟩,⟨⟨Z990,Z4768,Z990,Z990⟩,⟨Z1860,Z5549,Z1860,Z1860⟩,⟨(R Z2781 u114 114),(R Z6823 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3861,(R (R (R (R Z7295 u11 11) u13 13) u75 75) u85 85),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4945,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z5817,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R Z6946 u83 83),Z3108,Z3108⟩,⟨(R Z4118 u127 127),(R (R Z7390 u11 11) u75 75),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4190,(R (R Z7418 u13 13) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u96 Z1241 96),Z4982,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2166,Z5994,Z2166,Z2166⟩,⟨Z3179,(R Z6979 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z345,Z4384,(R Z7547 u41 41),Z345⟩,⟨Z1502,(R Z5234 u127 127),Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R Z6350 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩,⟨⟨(R Z719 u110 110),(R Z4618 u127 127),(R Z7769 u41 41),(R Z719 u110 110)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R (R Z2652 u50 50) u60 60),(R Z6758 u10 10),(R (R Z2652 u50 50) u60 60),(R (R Z2652 u50 50) u60 60)⟩,⟨Z3715,(R Z7212 u10 10),Z3715,Z3715⟩⟩,⟨⟨(R Z1040 u83 83),Z4817,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1925,Z5608,Z1925,Z1925⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6866 u41 41),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,⟨Z3978,(R (R (R Z7322 u11 11) u75 75) u83 83),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z186,Z4248,(R Z7451 u13 13),Z186⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5045,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R Z2214 u11 11),(R Z6110 u13 13),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3234,(R Z7019 u41 41),Z3234,Z3234⟩⟩,⟨⟨Z391,Z4434,(R Z7597 u83 83),Z391⟩,⟨(R u32 Z1534 32),Z5320,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),(R Z6459 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,Z7137,Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4678,(R Z7802 u41 41),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u33 33),Z5467,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u49 Z2688 49),(R (R Z6778 u11 11) u75 75),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3769,(R (R Z7250 u10 10) u41 41),Z3769,Z3769⟩⟩,⟨⟨Z1112,Z4860,Z1112,Z1112⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨Z3011,Z6896,Z3011,Z3011⟩,⟨Z4026,(R (R (R Z7341 u11 11) u75 75) u85 85),Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z262,Z4282,(R Z7477 u13 13),Z262⟩,⟨(R Z1357 u89 89),Z5093,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6194 u10 10),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,(R Z7051 u10 10),Z3359,Z3359⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4490,(R (R Z7653 u41 41) u85 85),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1575 32),(R Z5351 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z6662,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,Z7172,Z3614,Z3614⟩⟩,⟨⟨(R Z931 u114 114),Z4740,(R Z7831 u41 41),(R Z931 u114 114)⟩,⟨Z1833,Z5511,Z1833,Z1833⟩,⟨Z2750,Z6804,Z2750,Z2750⟩,⟨Z3825,(R (R Z7275 u10 10) u41 41),Z3825,Z3825⟩⟩,⟨⟨(R Z1146 u85 85),Z4923,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2014,Z5766,Z2014,Z2014⟩,⟨(R u124 Z3087 124),(R (R Z6930 u11 11) u75 75),(R u124 Z3087 124),(R u124 Z3087 124)⟩,⟨Z4078,(R (R Z7371 u11 11) u75 75),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4332,(R Z7503 u85 85),(R Z296 u66 66)⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2309,(R (R (R Z6266 u11 11) u41 41) u75 75),Z2309,Z2309⟩,⟨Z3436,(R (R Z7069 u13 13) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z660,Z4564,(R Z7677 u85 85),Z660⟩,⟨(R u32 Z1642 32),(R Z5389 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2579 49),(R Z6736 u85 85),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,(R (R (R Z7190 u10 10) u13 13) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z999,Z4790,Z999,Z999⟩,⟨(R Z1869 u104 104),(R Z5558 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2786 u114 114),(R Z6841 u41 41),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3870,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),Z3870,Z3870⟩⟩,⟨⟨Z1201,Z4954,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z5841,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3118,Z6954,Z3118,Z3118⟩,⟨Z4134,(R (R Z7397 u11 11) u75 75),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4202,(R (R Z7425 u13 13) u85 85),Z160⟩,⟨(R u96 Z1247 96),Z4996,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2176,Z6018,Z2176,Z2176⟩,⟨Z3184,Z6996,Z3184,Z3184⟩⟩,⟨⟨Z349,Z4394,Z7555,Z349⟩,⟨(R Z1516 u85 85),Z5277,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),Z6363,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3498,(R (R Z7100 u41 41) u83 83),Z3498,Z3498⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4634,(R Z7776 u41 41),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5434,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u124 Z2662 124),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3739,(R (R (R Z7220 u10 10) u41 41) u83 83),Z3739,Z3739⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z4825 u127 127),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,(R Z5616 u127 127),Z1931,Z1931⟩,⟨(R u49 Z2904 49),Z6873,(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3990,(R (R (R Z7326 u11 11) u75 75) u83 83),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4258,(R Z7456 u13 13),(R Z190 u66 66)⟩,⟨(R u25 Z1316 25),Z5062,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2226,(R Z6119 u83 83),Z2226,Z2226⟩,⟨Z3318,Z7029,Z3318,Z3318⟩⟩,⟨⟨(R Z404 u104 104),Z4444,(R (R Z7612 u41 41) u83 83),(R Z404 u104 104)⟩,⟨(R u96 Z1548 96),Z5330,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R Z6482 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,(R Z7145 u41 41),Z3557,Z3557⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4692 u127 127),Z7810,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1812,Z5475,Z1812,Z1812⟩,⟨(R u49 Z2698 49),(R Z6784 u13 13),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3793,(R (R Z7258 u10 10) u41 41),Z3793,Z3793⟩⟩,⟨⟨Z1121,Z4866,Z1121,Z1121⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5686 u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3018,(R (R Z6904 u10 10) u83 83),Z3018,Z3018⟩,⟨Z4044,(R (R (R Z7355 u11 11) u41 41) u75 75),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4294,(R Z7482 u13 13),(R (R Z270 u2 2) u5 5)⟩,⟨(R u25 Z1362 25),Z5109,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2269 112),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3380,(R (R (R Z7055 u11 11) u75 75) u83 83),Z3380,Z3380⟩⟩,⟨⟨Z605,Z4508,(R (R Z7660 u41 41) u85 85),Z605⟩,⟨(R u32 Z1579 32),Z5361,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z6715 u11 11) u75 75),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3618,(R (R (R (R Z7176 u10 10) u11 11) u75 75) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z941,Z4744,Z7852,Z941⟩,⟨Z1846,(R Z5520 u127 127),Z1846,Z1846⟩,⟨(R Z2757 u50 50),(R (R Z6811 u41 41) u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3831,(R Z7281 u10 10),Z3831,Z3831⟩⟩,⟨⟨Z1159,Z4935,Z1159,Z1159⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5778 u127 127),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u124 Z3094 124),(R (R Z6934 u13 13) u85 85),(R u124 Z3094 124),(R u124 Z3094 124)⟩,⟨Z4086,(R (R Z7376 u11 11) u75 75),Z4086,Z4086⟩⟩⟩,⟨⟨⟨Z308,Z4340,(R Z7511 u85 85),Z308⟩,⟨(R u96 Z1440 96),Z5172,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2334,(R (R Z6286 u11 11) u75 75),Z2334,Z2334⟩,⟨Z3452,(R (R Z7075 u13 13) u41 41),Z3452,Z3452⟩⟩,⟨⟨(R Z669 u73 73),Z4582,(R Z7686 u85 85),(R Z669 u73 73)⟩,⟨(R u96 Z1646 96),(R Z5396 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2589 49),Z6742,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3660,(R (R Z7196 u10 10) u13 13),Z3660,Z3660⟩⟩,⟨⟨Z1014,(R Z4798 u127 127),Z1014,Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),Z5570,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u55 Z2797 55),(R Z6849 u41 41),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3876,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3876,Z3876⟩⟩,⟨⟨(R u32 Z1210 32),Z4960,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5852 u127 127),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3130,(R Z6962 u83 83),Z3130,Z3130⟩,⟨Z4146,(R Z7402 u13 13),Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R Z7409 u13 13),(R u65 Z27 65)⟩,⟨(R u32 Z1219 32),Z4970,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2153,(R (R Z5966 u11 11) u75 75),Z2153,Z2153⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z6968 u83 83),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z330,Z4352,Z7530,Z330⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z5192 u127 127),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2339,(R Z6313 u13 13),Z2339,Z2339⟩,⟨Z3460,(R Z7083 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z695 u13 13),Z4594,Z7746,(R Z695 u13 13)⟩,⟨(R u96 Z1653 96),Z5406,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2615 113),(R Z6750 u10 10),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3670,(R (R Z7202 u10 10) u83 83),Z3670,Z3670⟩⟩,⟨⟨Z1030,Z4805,Z1030,Z1030⟩,⟨Z1906,(R Z5586 u127 127),Z1906,Z1906⟩,⟨Z2840,Z6857,Z2840,Z2840⟩,⟨Z3881,(R (R Z7312 u11 11) u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z173,Z4220,(R (R Z7432 u13 13) u85 85),Z173⟩,⟨(R u25 (R u9 Z1260 9) 25),(R Z5020 u127 127),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R Z2184 u110 110),Z6045,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7006,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z354,Z4414,(R (R Z7569 u83 83) u85 85),Z354⟩,⟨(R u32 Z1521 32),Z5308,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R Z6411 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,(R Z7110 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z766,Z4652,Z7788,Z766⟩,⟨(R (R Z1762 u66 66) u114 114),Z5450,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2673,(R (R Z6770 u11 11) u75 75),Z2673,Z2673⟩,⟨Z3760,(R (R Z7230 u10 10) u85 85),Z3760,Z3760⟩⟩,⟨⟨Z1098,Z4832,Z1098,Z1098⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨(R Z2971 u50 50),(R Z6886 u13 13),(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z4010,(R (R (R Z7333 u11 11) u75 75) u85 85),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4268,(R (R Z7468 u13 13) u41 41),(R u65 Z227 65)⟩,⟨Z1350,Z5078,Z1350,Z1350⟩,⟨(R Z2237 u75 75),Z6138,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3331,(R (R Z7041 u10 10) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z504,Z4470,(R (R Z7645 u41 41) u85 85),Z504⟩,⟨(R u96 Z1559 96),Z5338,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),(R Z6542 u41 41),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3572,(R Z7153 u41 41),Z3572,Z3572⟩⟩,⟨⟨Z883,(R Z4732 u127 127),(R Z7820 u41 41),Z883⟩,⟨Z1818,(R Z5487 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2724 113),(R Z6792 u13 13),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3810,(R Z7264 u10 10),Z3810,Z3810⟩⟩,⟨⟨Z1139,(R Z4888 u127 127),Z1139,Z1139⟩,⟨(R u55 Z1987 55),(R Z5704 u127 127),(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u124 Z3034 124),(R (R Z6922 u11 11) u75 75),(R u124 Z3034 124),(R u124 Z3034 124)⟩,⟨Z4060,(R (R (R Z7363 u11 11) u41 41) u75 75),Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z283,Z4314,(R Z7491 u83 83),Z283⟩,⟨(R (R Z1408 u83 83) u89 89),Z5131,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R (R Z6245 u11 11) u75 75) u85 85),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3394,(R (R (R Z7061 u11 11) u41 41) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z614 u75 75),Z4522,(R (R Z7667 u41 41) u85 85),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),Z5375,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2517 113),Z6725,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R (R (R Z7182 u10 10) u11 11) u75 75),Z3635,Z3635⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4762,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1854,(R Z5531 u127 127),Z1854,Z1854⟩,⟨Z2775,(R Z6819 u85 85),Z2775,Z2775⟩,⟨Z3852,(R Z7292 u10 10),Z3852,Z3852⟩⟩,⟨⟨(R u55 Z1167 55),Z4942,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2032 48),Z5802,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6941 u13 13),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩,⟨Z4106,(R (R (R Z7382 u11 11) u41 41) u75 75),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4174,(R (R Z7414 u13 13) u83 83),(R u65 Z115 65)⟩,⟨(R u96 Z1235 96),Z4975,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u10 10),(R Z5978 u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z6974 u85 85),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z335,Z4374,Z7538,Z335⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R Z2343 u110 110),(R Z6342 u13 13),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3465,Z7089,Z3465,Z3465⟩⟩,⟨⟨Z705,Z4606,(R Z7752 u41 41),Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2649 u50 50) u60 60),(R Z6755 u10 10),(R (R Z2649 u50 50) u60 60),(R (R Z2649 u50 50) u60 60)⟩,⟨Z3707,(R (R Z7208 u10 10) u41 41),Z3707,Z3707⟩⟩,⟨⟨(R Z1037 u83 83),Z4813,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1922,Z5592,Z1922,Z1922⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),Z6862,(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,⟨Z3886,(R (R Z7318 u11 11) u75 75),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z177,Z4230,(R Z7447 u13 13),Z177⟩,⟨(R u25 Z1267 25),Z5032,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨Z2197,Z6063,Z2197,Z2197⟩,⟨(R u55 Z3222 55),Z7014,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z380,Z4426,(R Z7588 u83 83),Z380⟩,⟨(R u32 Z1531 32),Z5315,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R Z6438 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3519,(R Z7117 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R Z773 u75 75),Z4668,(R Z7798 u41 41),(R Z773 u75 75)⟩,⟨(R Z1786 u33 33),Z5459,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6774 u11 11) u75 75),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3764,(R (R Z7236 u10 10) u85 85),Z3764,Z3764⟩⟩,⟨⟨Z1102,Z4842,Z1102,Z1102⟩,⟨Z1956,Z5663,Z1956,Z1956⟩,⟨Z2991,Z6892,Z2991,Z2991⟩,⟨Z4018,(R (R (R Z7337 u11 11) u75 75) u85 85),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4276,(R (R Z7473 u13 13) u41 41),(R Z244 u85 85)⟩,⟨(R Z1354 u89 89),Z5082,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2242,(R (R Z6174 u10 10) u13 13),Z2242,Z2242⟩,⟨Z3339,(R (R Z7046 u10 10) u41 41),Z3339,Z3339⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4480,(R Z7650 u85 85),(R (R Z509 u66 66) u73 73)⟩,⟨Z1572,Z5343,Z1572,Z1572⟩,⟨(R u48 Z2471 48),Z6578,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3593,Z7166,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4737,(R Z7825 u41 41),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨Z2744,Z6797,Z2744,Z2744⟩,⟨Z3822,(R Z7271 u10 10),Z3822,Z3822⟩⟩,⟨⟨(R Z1143 u85 85),Z4910,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 Z1993 55),(R Z5724 u127 127),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u124 Z3081 124),(R (R Z6926 u11 11) u75 75),(R u124 Z3081 124),(R u124 Z3081 124)⟩,⟨Z4072,(R (R Z7368 u11 11) u75 75),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z293,Z4324,(R Z7496 u83 83),Z293⟩,⟨Z1413,(R Z5156 u127 127),Z1413,Z1413⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z6258 u11 11) u75 75),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3432,(R (R Z7066 u11 11) u75 75),Z3432,Z3432⟩⟩,⟨⟨Z648,Z4538,(R (R Z7672 u41 41) u85 85),Z648⟩,⟨(R u96 Z1606 96),Z5383,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R Z6733 u13 13),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3642,(R (R (R Z7187 u10 10) u11 11) u75 75),Z3642,Z3642⟩⟩,⟨⟨Z992,Z4774,Z992,Z992⟩,⟨Z1864,(R Z5550 u127 127),Z1864,Z1864⟩,⟨(R Z2782 u114 114),(R Z6826 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3866,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4946,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2041 48),(R Z5827 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,Z6950,Z3109,Z3109⟩,⟨Z4126,(R (R Z7391 u11 11) u75 75),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4192,(R (R Z7421 u13 13) u83 83),Z141⟩,⟨(R u96 Z1242 96),Z4984,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,Z5998,Z2170,Z2170⟩,⟨Z3180,(R Z6981 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z346,Z4386,(R Z7549 u41 41),Z346⟩,⟨Z1508,Z5238,Z1508,Z1508⟩,⟨(R u48 Z2350 48),(R Z6351 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3491,Z7094,Z3491,Z3491⟩⟩,⟨⟨(R Z720 u110 110),Z4622,Z7770,(R Z720 u110 110)⟩,⟨Z1723,(R Z5430 u127 127),Z1723,Z1723⟩,⟨(R u124 Z2659 124),(R Z6761 u10 10),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3716,(R Z7214 u10 10),Z3716,Z3716⟩⟩,⟨⟨Z1041,Z4818,Z1041,Z1041⟩,⟨Z1927,Z5609,Z1927,Z1927⟩,⟨(R u49 Z2895 49),(R Z6867 u41 41),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3982,(R (R (R Z7323 u11 11) u75 75) u83 83),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z187,(R Z4250 u127 127),(R Z7452 u13 13),Z187⟩,⟨Z1307,(R Z5046 u127 127),Z1307,Z1307⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7020 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z400,Z4436,(R (R Z7598 u41 41) u83 83),Z400⟩,⟨(R u32 Z1535 32),Z5321,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z6462 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3528,(R Z7138 u41 41),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4686,Z7805,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,(R Z5472 u127 127),Z1797,Z1797⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6780 u13 13) u83 83),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3771,(R Z7254 u10 10),Z3771,Z3771⟩⟩,⟨⟨Z1114,Z4861,Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5679 u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3012,Z6898,Z3012,Z3012⟩,⟨Z4028,(R (R (R Z7342 u11 11) u75 75) u85 85),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z263,Z4286,(R Z7478 u13 13),Z263⟩,⟨(R Z1358 u89 89),(R Z5101 u127 127),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z6205 u10 10) u41 41),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R Z7052 u10 10),Z3372,Z3372⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4494,(R Z7655 u85 85),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1576 32),Z5353,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R u112 (R (R Z2487 u104 104) u110 110) 112) u128 128),Z6666,(R (R u112 (R (R Z2487 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2487 u104 104) u110 110) 112) u128 128)⟩,⟨Z3615,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z3615,Z3615⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4741,(R Z7832 u41 41),(R (R Z932 u66 66) u114 114)⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨Z2754,Z6805,Z2754,Z2754⟩,⟨Z3828,(R (R Z7276 u10 10) u41 41),Z3828,Z3828⟩⟩,⟨⟨Z1148,Z4929,Z1148,Z1148⟩,⟨Z2016,Z5768,Z2016,Z2016⟩,⟨(R u124 Z3088 124),(R (R Z6931 u11 11) u75 75),(R u124 Z3088 124),(R u124 Z3088 124)⟩,⟨Z4080,(R (R Z7372 u11 11) u75 75),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4334,(R Z7504 u85 85),(R Z298 u66 66)⟩,⟨(R u32 Z1424 32),Z5163,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z6274 u11 11) u75 75),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3437,(R (R Z7070 u13 13) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z665 u73 73),Z4566,(R Z7679 u85 85),(R Z665 u73 73)⟩,⟨(R u96 Z1643 96),Z5390,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u55 (R u49 Z2586 49) 55),Z6739,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3651,(R (R Z7192 u10 10) u13 13),Z3651,Z3651⟩⟩,⟨⟨Z1005,Z4791,Z1005,Z1005⟩,⟨(R Z1870 u104 104),Z5564,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u55 Z2792 55),Z6842,(R u55 Z2792 55),(R u55 Z2792 55)⟩,⟨Z3873,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3873,Z3873⟩⟩,⟨⟨(R u32 Z1203 32),Z4956,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),(R Z5842 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3121,Z6958,Z3121,Z3121⟩,⟨Z4136,(R (R Z7398 u13 13) u83 83),Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4206,(R (R (R Z7427 u13 13) u41 41) u85 85),Z161⟩,⟨Z1250,(R Z5001 u127 127),Z1250,Z1250⟩,⟨Z2177,Z6022,Z2177,Z2177⟩,⟨Z3189,Z6998,Z3189,Z3189⟩⟩,⟨⟨Z350,Z4398,Z7556,Z350⟩,⟨(R (R Z1517 u85 85) u89 89),Z5279,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z6377,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3500,(R Z7101 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R Z748 u13 13),Z4642,(R Z7777 u41 41),(R Z748 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5436,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u124 Z2663 124),(R (R Z6765 u11 11) u75 75),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3741,(R (R Z7221 u10 10) u83 83),Z3741,Z3741⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4826,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1932,Z5618,Z1932,Z1932⟩,⟨(R u49 (R u25 Z2908 25) 49),Z6875,(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,⟨Z3994,(R (R (R Z7327 u11 11) u75 75) u83 83),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4260,(R Z7458 u13 13),(R Z191 u66 66)⟩,⟨(R Z1333 u10 10),Z5064,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2227,(R Z6122 u85 85),Z2227,Z2227⟩,⟨Z3320,Z7030,Z3320,Z3320⟩⟩,⟨⟨(R Z405 u104 104),Z4446,(R (R Z7615 u41 41) u83 83),(R Z405 u104 104)⟩,⟨(R u96 Z1549 96),Z5331,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),(R Z6486 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,Z7147,Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4714,Z7811,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1813,Z5476,Z1813,Z1813⟩,⟨(R u49 Z2699 49),(R (R Z6786 u13 13) u41 41),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3794,(R Z7259 u10 10),Z3794,Z3794⟩⟩,⟨⟨Z1133,(R Z4867 u127 127),Z1133,Z1133⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨(R Z3021 u60 60),(R (R Z6905 u10 10) u85 85),(R Z3021 u60 60),(R Z3021 u60 60)⟩,⟨(R Z4046 u127 127),(R (R Z7356 u11 11) u75 75),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4298,(R Z7486 u13 13),(R (R Z272 u2 2) u5 5)⟩,⟨(R u25 Z1371 25),Z5113,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2273 112),(R (R Z6238 u11 11) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R (R (R Z7056 u11 11) u75 75) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4510 u127 127),(R Z7661 u85 85),Z606⟩,⟨(R u32 Z1580 32),(R Z5362 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2511 113),Z6717,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R (R Z7178 u10 10) u11 11) u75 75),Z3619,Z3619⟩⟩,⟨⟨Z943,Z4745,Z943,Z943⟩,⟨Z1847,Z5522,Z1847,Z1847⟩,⟨(R Z2759 u50 50),(R Z6812 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3832,(R Z7282 u10 10),Z3832,Z3832⟩⟩,⟨⟨Z1160,Z4937,Z1160,Z1160⟩,⟨(R Z2025 u104 104),Z5784,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3098 124),(R Z6936 u13 13),(R u124 Z3098 124),(R u124 Z3098 124)⟩,⟨Z4090,(R (R (R Z7377 u11 11) u41 41) u75 75),Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z309,Z4342,Z7522,Z309⟩,⟨(R u96 Z1445 96),Z5173,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,(R (R Z6290 u11 11) u75 75),Z2335,Z2335⟩,⟨Z3454,(R Z7076 u13 13),Z3454,Z3454⟩⟩,⟨⟨(R Z670 u73 73),Z4584,(R Z7687 u85 85),(R Z670 u73 73)⟩,⟨(R u96 Z1648 96),Z5397,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2590 49),Z6745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3661,(R (R Z7197 u10 10) u13 13),Z3661,Z3661⟩⟩,⟨⟨Z1015,Z4799,Z1015,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5571 u127 127),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 Z2807 55),Z6853,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3877,(R (R (R Z7307 u11 11) u75 75) u83 83),Z3877,Z3877⟩⟩,⟨⟨(R u32 Z1212 32),Z4962,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5858,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3131,(R Z6963 u83 83),Z3131,Z3131⟩,⟨Z4150,(R (R Z7404 u13 13) u41 41),Z4150,Z4150⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4162,(R Z7410 u13 13),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),Z4971,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5973,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z6969 u83 83),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z331,Z4354,(R Z7532 u41 41),Z331⟩,⟨(R u96 Z1456 96),Z5199,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R Z6315 u13 13),Z2340,Z2340⟩,⟨Z3462,Z7085,Z3462,Z3462⟩⟩,⟨⟨(R Z697 u10 10),Z4596,Z7747,(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),(R Z5407 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2626 u83 83) u119 119),(R (R Z6751 u10 10) u83 83),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3672,(R (R Z7203 u10 10) u85 85),Z3672,Z3672⟩⟩,⟨⟨Z1031,Z4806,Z1031,Z1031⟩,⟨Z1918,Z5588,Z1918,Z1918⟩,⟨(R u55 Z2841 55),Z6858,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3882,(R (R (R Z7313 u11 11) u41 41) u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z174,Z4222,(R (R Z7433 u13 13) u85 85),Z174⟩,⟨(R u25 Z1261 25),Z5022,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R Z2185 u110 110),Z6046,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7008,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z377,Z4416,(R (R (R Z7571 u41 41) u83 83) u85 85),Z377⟩,⟨(R u32 Z1522 32),(R Z5309 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,(R Z6414 u83 83),Z2401,Z2401⟩,⟨Z3512,(R (R Z7111 u41 41) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z770,Z4654,Z7794,Z770⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5453 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u124 Z2674 124),(R (R Z6771 u11 11) u75 75),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3761,(R (R (R Z7231 u10 10) u41 41) u85 85),Z3761,Z3761⟩⟩,⟨⟨Z1099,(R Z4837 u127 127),Z1099,Z1099⟩,⟨Z1945,(R Z5637 u127 127),Z1945,Z1945⟩,⟨(R u124 Z2984 124),Z6887,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4012,(R (R (R Z7334 u11 11) u75 75) u85 85),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4270,(R (R Z7469 u13 13) u41 41),(R u65 Z231 65)⟩,⟨Z1351,Z5079,Z1351,Z1351⟩,⟨(R Z2239 u75 75),(R Z6142 u41 41),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3333,(R Z7043 u10 10),Z3333,Z3333⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4474,(R Z7646 u85 85),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),(R Z5339 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),(R Z6543 u41 41),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,(R Z7155 u41 41),Z3575,Z3575⟩⟩,⟨⟨Z894,Z4734,(R Z7821 u41 41),Z894⟩,⟨Z1820,Z5488,Z1820,Z1820⟩,⟨Z2734,(R Z6793 u83 83),Z2734,Z2734⟩,⟨Z3813,(R (R Z7265 u10 10) u41 41),Z3813,Z3813⟩⟩,⟨⟨Z1140,Z4892,Z1140,Z1140⟩,⟨(R u55 Z1989 55),Z5719,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u124 Z3035 124),(R (R Z6923 u11 11) u75 75),(R u124 Z3035 124),(R u124 Z3035 124)⟩,⟨Z4062,(R (R Z7364 u11 11) u75 75),Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z287,Z4316,(R Z7492 u83 83),Z287⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z5137 u127 127),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6246 u11 11) u75 75) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3395,(R (R Z7062 u11 11) u75 75),Z3395,Z3395⟩⟩,⟨⟨(R Z616 u75 75),Z4526,(R (R Z7668 u41 41) u85 85),(R Z616 u75 75)⟩,⟨(R u96 Z1601 96),Z5376,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2520 113),Z6726,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3637,(R (R (R Z7183 u10 10) u11 11) u75 75),Z3637,Z3637⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4764,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1858,Z5543,Z1858,Z1858⟩,⟨Z2776,(R Z6820 u85 85),Z2776,Z2776⟩,⟨Z3854,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3854,Z3854⟩⟩,⟨⟨Z1169,Z4943,Z1169,Z1169⟩,⟨(R u48 Z2035 48),(R Z5806 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6943 u13 13),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩,⟨Z4114,(R (R Z7385 u11 11) u75 75),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4176,(R (R (R Z7416 u13 13) u41 41) u83 83),(R u65 Z118 65)⟩,⟨(R u96 Z1236 96),Z4979,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R Z5982 u85 85),Z2164,Z2164⟩,⟨Z3158,(R (R Z6975 u41 41) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z336,Z4378,Z7541,Z336⟩,⟨(R u25 Z1484 25),Z5215,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R Z2344 u110 110),(R Z6346 u13 13),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3467,Z7090,Z3467,Z3467⟩⟩,⟨⟨Z714,Z4614,Z7758,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5421,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2650 u50 50) u60 60),(R Z6756 u10 10),(R (R Z2650 u50 50) u60 60),(R (R Z2650 u50 50) u60 60)⟩,⟨Z3708,(R Z7209 u10 10),Z3708,Z3708⟩⟩,⟨⟨(R Z1038 u83 83),Z4814,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1923,(R Z5597 u127 127),Z1923,Z1923⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R Z6863 u41 41),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,⟨Z3974,(R (R Z7319 u11 11) u75 75),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z184,Z4232,(R Z7448 u13 13),Z184⟩,⟨(R u25 (R u9 Z1270 9) 25),(R Z5035 u127 127),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2206,Z6066,Z2206,Z2206⟩,⟨(R u55 Z3226 55),(R Z7016 u41 41),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z382,Z4430,(R (R Z7590 u41 41) u83 83),Z382⟩,⟨(R u32 Z1532 32),Z5317,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),(R Z6442 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,Z7129,Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z4670 u127 127),(R Z7800 u41 41),Z774⟩,⟨(R (R Z1788 u3 3) u33 33),Z5464,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u49 Z2686 49),(R (R Z6776 u11 11) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3765,(R (R Z7237 u10 10) u85 85),Z3765,Z3765⟩⟩,⟨⟨Z1104,(R Z4848 u127 127),Z1104,Z1104⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6894 u41 41),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4022,(R (R (R Z7338 u11 11) u75 75) u85 85),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z247,Z4278,(R Z7474 u13 13),Z247⟩,⟨(R Z1355 u89 89),Z5086,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6182 u10 10) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R Z7047 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4482,(R Z7651 u85 85),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1573 32),Z5345,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),Z6606,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3595,Z7170,Z3595,Z3595⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4738,(R Z7826 u41 41),(R (R Z909 u2 2) u50 50)⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨Z2748,(R Z6799 u41 41),Z2748,Z2748⟩,⟨Z3823,(R (R Z7272 u10 10) u41 41),Z3823,Z3823⟩⟩,⟨⟨(R Z1144 u85 85),Z4913,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u55 Z1996 55),Z5754,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u124 Z3082 124),(R (R Z6927 u11 11) u75 75),(R u124 Z3082 124),(R u124 Z3082 124)⟩,⟨Z4074,(R (R Z7369 u11 11) u75 75),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4326,(R Z7498 u83 83),(R Z294 u66 66)⟩,⟨(R u32 Z1414 32),Z5158,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,(R (R Z6259 u11 11) u75 75),Z2295,Z2295⟩,⟨Z3433,(R (R Z7067 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨Z653,Z4546,(R Z7675 u85 85),Z653⟩,⟨(R Z1624 u127 127),Z5384,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2577 49),Z6734,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3644,(R (R Z7188 u10 10) u13 13),Z3644,Z3644⟩⟩,⟨⟨Z993,Z4785,Z993,Z993⟩,⟨(R Z1865 u104 104),Z5552,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2783 u114 114),(R Z6827 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3868,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3868,Z3868⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4950,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),Z5833,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R Z6952 u41 41),Z3115,Z3115⟩,⟨Z4128,(R (R Z7395 u11 11) u75 75),Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4194,(R (R Z7422 u13 13) u83 83),Z158⟩,⟨(R u96 Z1244 96),Z4992,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2171,Z6005,Z2171,Z2171⟩,⟨Z3181,Z6992,Z3181,Z3181⟩⟩,⟨⟨Z347,Z4388,(R Z7551 u41 41),Z347⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5257 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R Z6354 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3495,(R Z7098 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R Z721 u110 110),Z4624,Z7773,(R Z721 u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5431,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2660,(R Z6762 u10 10),Z2660,Z2660⟩,⟨Z3719,(R (R Z7217 u10 10) u83 83),Z3719,Z3719⟩⟩,⟨⟨Z1044,Z4819,Z1044,Z1044⟩,⟨Z1929,Z5610,Z1929,Z1929⟩,⟨(R u49 Z2898 49),(R Z6868 u41 41),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3986,(R (R (R Z7324 u11 11) u75 75) u83 83),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4254,(R (R Z7454 u13 13) u41 41),(R Z188 u66 66)⟩,⟨(R u25 Z1309 25),(R Z5053 u127 127),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2218,Z6115,Z2218,Z2218⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7021 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z401 u104 104),Z4438,(R Z7602 u83 83),(R Z401 u104 104)⟩,⟨(R u96 Z1546 96),(R Z5326 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),(R Z6470 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3531,Z7139,Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4688,Z7807,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6781 u13 13) u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3773,(R Z7256 u10 10),Z3773,Z3773⟩⟩,⟨⟨Z1117,Z4862,Z1117,Z1117⟩,⟨(R (R Z1972 u104 104) u110 110),Z5680,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3015,(R (R (R Z6901 u10 10) u11 11) u75 75),Z3015,Z3015⟩,⟨Z4034,(R (R Z7353 u11 11) u75 75),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z267,Z4288,(R Z7480 u13 13),Z267⟩,⟨Z1359,Z5107,Z1359,Z1359⟩,⟨(R u48 Z2255 48),(R (R Z6206 u10 10) u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3375,(R (R (R Z7053 u11 11) u13 13) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z590 u11 11),Z4498,(R Z7657 u85 85),(R Z590 u11 11)⟩,⟨(R u32 Z1577 32),Z5354,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2496 49),Z6713,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3616,(R (R (R Z7174 u10 10) u11 11) u75 75),Z3616,Z3616⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4742,Z7842,(R (R Z933 u66 66) u114 114)⟩,⟨Z1840,Z5514,Z1840,Z1840⟩,⟨(R Z2755 u50 50),(R Z6808 u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3829,(R (R Z7277 u10 10) u41 41),Z3829,Z3829⟩⟩,⟨⟨Z1149,Z4931,Z1149,Z1149⟩,⟨Z2018,(R Z5773 u127 127),Z2018,Z2018⟩,⟨(R u124 Z3092 124),(R Z6932 u13 13),(R u124 Z3092 124),(R u124 Z3092 124)⟩,⟨Z4082,(R (R Z7374 u11 11) u75 75),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4336,(R (R Z7505 u41 41) u85 85),(R Z299 u66 66)⟩,⟨(R u32 Z1425 32),Z5166,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R (R Z6282 u11 11) u75 75),Z2332,Z2332⟩,⟨Z3439,(R Z7072 u13 13),Z3439,Z3439⟩⟩,⟨⟨(R Z666 u73 73),Z4568,(R Z7681 u85 85),(R Z666 u73 73)⟩,⟨(R u96 Z1644 96),Z5391,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u55 (R u49 Z2587 49) 55),Z6740,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3656,(R (R Z7193 u10 10) u13 13),Z3656,Z3656⟩⟩,⟨⟨Z1009,Z4792,Z1009,Z1009⟩,⟨Z1871,(R Z5565 u127 127),Z1871,Z1871⟩,⟨(R u55 Z2795 55),Z6843,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3874,(R (R (R Z7302 u11 11) u13 13) u75 75),Z3874,Z3874⟩⟩,⟨⟨(R u32 Z1206 32),Z4957,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z5848,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3124,(R (R Z6959 u83 83) u85 85),Z3124,Z3124⟩,⟨Z4138,(R (R Z7399 u13 13) u85 85),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4210,(R (R Z7428 u13 13) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 Z1255 25),Z5012,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨Z3191,Z6999,Z3191,Z3191⟩⟩,⟨⟨Z351,Z4400,Z7560,Z351⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5284 u127 127),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z6402 u83 83) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3501,(R Z7104 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R Z749 u11 11),Z4644,(R Z7779 u41 41),(R Z749 u11 11)⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨Z2664,(R (R (R Z6766 u11 11) u75 75) u83 83),Z2664,Z2664⟩,⟨Z3756,(R (R Z7224 u10 10) u83 83),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4828,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1933,Z5620,Z1933,Z1933⟩,⟨(R u49 (R u25 Z2911 25) 49),Z6882,(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,⟨Z3998,(R (R (R Z7329 u11 11) u75 75) u83 83),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4262,(R Z7459 u13 13),(R Z193 u66 66)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨Z2229,(R Z6123 u85 85),Z2229,Z2229⟩,⟨Z3322,(R (R (R Z7037 u10 10) u11 11) u75 75),Z3322,Z3322⟩⟩,⟨⟨Z497,Z4454,(R Z7630 u83 83),Z497⟩,⟨(R u96 Z1556 96),Z5332,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R Z6490 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3561,Z7149,Z3561,Z3561⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4716,Z7815,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1814,Z5477,Z1814,Z1814⟩,⟨(R u49 Z2700 49),(R Z6787 u13 13),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3795,(R Z7260 u10 10),Z3795,Z3795⟩⟩,⟨⟨Z1134,Z4870,Z1134,Z1134⟩,⟨Z1978,(R Z5692 u127 127),Z1978,Z1978⟩,⟨(R Z3023 u60 60),(R (R (R Z6917 u11 11) u13 13) u75 75),(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨Z4050,(R (R Z7357 u11 11) u75 75),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z276,Z4306,(R Z7487 u13 13),Z276⟩,⟨(R u25 Z1375 25),(R Z5114 u127 127),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R (R Z6241 u11 11) u75 75) u83 83),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3385,(R (R Z7058 u11 11) u75 75),Z3385,Z3385⟩⟩,⟨⟨Z607,Z4514,(R Z7662 u85 85),Z607⟩,⟨(R u32 Z1581 32),(R Z5372 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2513 113),(R Z6718 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R (R (R Z7179 u10 10) u11 11) u75 75),Z3620,Z3620⟩⟩,⟨⟨Z954,(R Z4750 u127 127),Z954,Z954⟩,⟨Z1848,Z5523,Z1848,Z1848⟩,⟨Z2762,(R Z6815 u83 83),Z2762,Z2762⟩,⟨Z3847,(R Z7284 u10 10),Z3847,Z3847⟩⟩,⟨⟨(R u55 Z1161 55),Z4938,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R (R Z2026 u104 104) u119 119),Z5790,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6937 u13 13),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩,⟨Z4094,(R (R (R Z7378 u11 11) u41 41) u75 75),Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z310,Z4344,(R Z7524 u41 41),Z310⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5176,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2336,(R (R Z6298 u13 13) u83 83),Z2336,Z2336⟩,⟨Z3455,(R Z7077 u13 13),Z3455,Z3455⟩⟩,⟨⟨Z671,(R Z4586 u127 127),Z7738,Z671⟩,⟨(R u96 Z1649 96),Z5398,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2591 49),Z6747,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3663,(R (R Z7199 u10 10) u13 13),Z3663,Z3663⟩⟩,⟨⟨Z1027,Z4801,Z1027,Z1027⟩,⟨(R (R Z1897 u5 5) u33 33),Z5575,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u55 Z2809 55),Z6854,(R u55 Z2809 55),(R u55 Z2809 55)⟩,⟨Z3878,(R (R (R Z7308 u11 11) u75 75) u85 85),Z3878,Z3878⟩⟩,⟨⟨(R u32 Z1215 32),(R Z4965 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5871 u127 127),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3139,(R (R Z6964 u41 41) u83 83),Z3139,Z3139⟩,⟨Z4154,(R Z7405 u13 13),Z4154,Z4154⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30136 ok30136)
