import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 8707809069770579001418) (lf 90117)) (node (lf 1071961176664227982) (lf 8855355991966666555450) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 1157552661139882058) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 7748434229762512535566) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913676) (lf 6862972507520915324956) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65424633258023) (lf 9298276023513268551766) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 107762206408726) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511255) (lf 7231925400095752077334) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14832345243) (lf 8043735266125826129950) (lf 14832345243) (lf 14832345243)) (node (lf 4094124077) (lf 1071945231396356108) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 135253487173706) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 9076743924857162055706) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786663461) (lf 7896026214343152943150) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105521) (lf 1157559254988521498) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 7453286323483111211020) (lf 778333) (lf 778333)) (node (lf 3522857) (lf 9224173768856100552742) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5033287691) (lf 8043618164838932889616) (lf 9224444009022999085138) (lf 5033287691)) (node (lf 11879686289) (lf 9298239979323086733370) (lf 11879686289) (lf 11879686289)) (node (lf 5302214671) (lf 1157560359734657128) (lf 5302214671) (lf 5302214671)) (node (lf 62129856946225) (lf 8560199055398266290190) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47282624118807) (lf 9297996768450533867548) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076653869361651925142) (lf 141303216980001) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482325) (lf 129752707727386) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 8707773012386257649686) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614550798350) (lf 9297996775047603634216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 1157536164438687758) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 135255903092846) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578824383) (lf 9076545771971115532324) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044936280432255140) (lf 9150512897748741242926) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14228750533) (lf 1157555957124677668) (lf 14228750533) (lf 14228750533)) (node (lf 1810641) (lf 8560235083095773691916) (lf 1810641) (lf 1810641)) (node (lf 3473729) (lf 8781713119864653971494) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552966797) (lf 6862963498122637312024) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266796671155) (lf 9372026963314640552008) (lf 102266796671155) (lf 102266796671155)) (node (lf 1071978771065200782) (lf 78074720927756) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818463007429755056) (lf 9003074035555431710734) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 9372026939125384740892) (lf 14563877015) (lf 14563877015)) (node (lf 16711622839) (lf 13557309514) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176150) (lf 97867675353126) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445854497302812229816) (lf 7231862351899992031258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 9372080988917983051816) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 1157516373765963798) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9224011624975863758860) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 7748542328248197529636) (lf 2105585) (lf 2105585))) (node (node (lf 59926403915789) (lf 9371783757939645825076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874766045380) (lf 1071947978161569825) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61579698176040) (lf 7453160223793056235534) (lf 61579698176040) (lf 61579698176040)) (node (lf 3375457) (lf 8560235103986494619698) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13892722831) (lf 7379409283991684235292) (lf 13892722831) (lf 13892722831)) (node (lf 16443154611) (lf 9298239990318203011150) (lf 16443154611) (lf 16443154611)) (node (lf 16174948557) (lf 90169483231246) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 7453223278585886048278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 7527109338470707314718) (lf 120409073885339) (lf 120409073885339)) (node (lf 8254873651) (lf 1157503178955145228) (lf 8254873651) (lf 8254873651)) (node (lf 14564384969) (lf 134152364916786) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 7231925402294775332890) (lf 2072701) (lf 2072701))) (node (node (lf 98967590600869) (lf 7600977387255553949740) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056825) (lf 1107974029086474262) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 6567779557548658819084) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 9224416962136467374116) (lf 3424537) (lf 3424537))) (node (node (lf 4228243495) (lf 9371846809433940754486) (lf 4228243495) (lf 4228243495)) (node (lf 59928551710789) (lf 1157536168062566468) (lf 59928551710789) (lf 59928551710789)) (node (lf 68177238007884) (lf 7453223274187839537166) (lf 68177238007884) (lf 68177238007884)) (node (lf 3424633) (lf 9002920942854914785348) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 4630814725) (lf 7895891089861657165840) (lf 8781695125257353756746) (lf 4630814725)) (node (lf 7583703087) (lf 9371873833230728282170) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 1157560357721391178) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 9002812826777043746830) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670941) (lf 6863008536317934354460) (lf 14295670941) (lf 14295670941)) (node (lf 93696104730989123407855638) (lf 9298239996915272777818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200349672429731908) (lf 129752439291926) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69277286588502) (lf 8707664925995200561174) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8117414157133615939724) (lf 9150566932148176764958) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 1157560353560641548) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 130855977467986) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 9003083049351756234778) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10920940896786848227364) (lf 8043618181331607306286) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 46734412161093) (lf 747687700647411745) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 9002812825677532119052) (lf 761937) (lf 761937)) (node (lf 3375413) (lf 9076680881059448520742) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155085) (lf 9371864802941729341456) (lf 9224435013918372233320) (lf 1155085)) (node (lf 16174686353) (lf 8855355999663247949896) (lf 16174686353) (lf 16174686353)) (node (lf 7449731087) (lf 1157559260491448428) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279995991998988336) (lf 9224281842053018107918) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282175639) (lf 9371846795140289593372) (lf 12282175639) (lf 12282175639)) (node (lf 3825655861) (lf 10805673996) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 137449289236506) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 9224281846451064619030) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122606218076311) (lf 9298059825442386935848) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 1157554856136638478) (lf 4228341807) (lf 4228341807)) (node (lf 138003407790235) (lf 5534662810227242549260) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099734106334) (lf 7748434241857140441124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3959808011) (lf 9298113871936450363438) (lf 3959808011) (lf 3959808011)) (node (lf 639048) (lf 801731996492808225) (lf 639048) (lf 639048)) (node (lf 2105561) (lf 9224317869750525509644) (lf 2105561) (lf 2105561)) (node (lf 3457353) (lf 7748515314347014651954) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112161730035853) (lf 9371864807339775852568) (lf 112161730035853) (lf 112161730035853)) (node (lf 64324987412517) (lf 9371900864724097204300) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 91268860657676) (lf 5436465169) (lf 5436465169)) (node (lf 2007219) (lf 9224470993237368012814) (lf 2007219) (lf 2007219))) (node (node (lf 17044376608779) (lf 6862963501421172195358) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416524441) (lf 15570575464) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951382) (lf 127554489745446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827377979483) (lf 8781388854094412939290) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 9371729710346070769708) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 909815645481811990) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 7453160222693544607756) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 9002920925262728740900) (lf 3482023) (lf 3482023))) (node (node (lf 103915460010125) (lf 9371864822732938641460) (lf 103915460010125) (lf 103915460010125)) (node (lf 49483258363979) (lf 882803394304573490) (lf 49483258363979) (lf 49483258363979)) (node (lf 132506789159081) (lf 9076473702282449567758) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490145) (lf 9224317890641246437426) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113811198828687) (lf 7895918118056491204636) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 9371909876321398472788) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 111060204470286) (lf 16174948497) (lf 16174948497)) (node (lf 16980582645) (lf 8781388851895389683734) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983952629915) (lf 8043618172535514284062) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399648923) (lf 1157515273583230988) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 115461874925636) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 8781451904489196240922) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1368103) (lf 7896134299634698403884) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 747682203089248282) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 8560027917512914272268) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 9076870031144286797860) (lf 3375389) (lf 3375389))) (node (node (lf 61026049777679) (lf 9371900852629469298742) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468941) (lf 1157552660737228868) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 8781388847497343172622) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539321) (lf 8781596042767016542276) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1368215) (lf 6346391609265000529936) (lf 9076897073632771997770) (lf 1368215)) (node (lf 3288670225) (lf 8855401027962940342330) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1157555960211685458) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084813006) (lf 7748515294555805351950) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 14228553884) (lf 7379535384781250838556) (lf 14228553884) (lf 14228553884)) (node (lf 105015642841255) (lf 9298276037806919712880) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368595) (lf 137449020801046) (lf 14564368595) (lf 14564368595)) (node (lf 17114800375) (lf 9224173760060007530518) (lf 17114800375) (lf 17114800375))) (node (node (lf 52228882915351) (lf 9298275992726942973982) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107741) (lf 725164211931660302) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 129757942218856) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 6567788577942053109796) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 128104984289447) (lf 9371783754641110941742) (lf 128104984289447) (lf 128104984289447)) (node (lf 41786274258948) (lf 1157522971775352868) (lf 41786274258948) (lf 41786274258948)) (node (lf 1056849) (lf 7748515293456293724172) (lf 1056849) (lf 1056849)) (node (lf 3506487) (lf 9224281855247157641254) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42333143965709) (lf 9372080975723843518480) (lf 42333143965709) (lf 42333143965709)) (node (lf 31889461510195) (lf 9150512912042392404040) (lf 31889461510195) (lf 31889461510195)) (node (lf 131406606491851) (lf 1157562559026380908) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192107217) (lf 9002956941965119864846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782210711) (lf 8043708243428550230044) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 17248141326) (lf 3825639465) (lf 3825639465)) (node (lf 5839151127) (lf 111061680865316) (lf 5839151127) (lf 5839151127)) (node (lf 66528440295481) (lf 9224317875248083648534) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122608365592719) (lf 8855364989270316662824) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228309023) (lf 1107974028549603342) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029609626) (lf 7231763265011608305676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 9002812838871671652388) (lf 2105473) (lf 2105473))) (node (node (lf 3892690954) (lf 9298140893534214635566) (lf 3892690954) (lf 3892690954)) (node (lf 7047028805) (lf 945847186716147745) (lf 7047028805) (lf 7047028805)) (node (lf 9445732885817342951584) (lf 9003083041655174840332) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457357) (lf 9076680887656518287410) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43432789811215) (lf 9372062965723380514840) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 9298276018015710412876) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 115458116829196) (lf 7583965257) (lf 7583965257)) (node (lf 2056403) (lf 7231817313704694988822) (lf 2056403) (lf 2056403))) (node (node (lf 50029859659787) (lf 7600842271570151194654) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124083) (lf 17248927854) (lf 4094124083) (lf 4094124083)) (node (lf 5973401625) (lf 135251071254566) (lf 5973401625) (lf 5973401625)) (node (lf 69277555056730) (lf 6567788572444494970906) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 24741763391493) (lf 9297978762848117375020) (lf 24741763391493) (lf 24741763391493)) (node (lf 516157) (lf 1157552657650221078) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 9076473701182937939980) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 8707809048879858073636) (lf 3375377) (lf 3375377))) (node (node (lf 846773498580074636) (lf 9150666023434607001652) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 1157540564901183538) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033337000) (lf 7231817309306648477710) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408241) (lf 8781713126461723738162) (lf 3408241) (lf 3408241)))) (node (node (node (lf 82209907429036952849072140) (lf 9297870667660967264284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 9372026969911710318676) (lf 31339772796967) (lf 31339772796967)) (node (lf 5772050515) (lf 130851414065166) (lf 5772050515) (lf 5772050515)) (node (lf 16980549813) (lf 6567788570245471715350) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 9371783745845017919518) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260109979) (lf 1157522970164740108) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 134153572876356) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 7748515301152875118618) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3624206375) (lf 9371927868729675431980) (lf 3624206375) (lf 3624206375)) (node (lf 1548473) (lf 1157532866709061658) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 7231871351402665394188) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 9224480012531250675748) (lf 3490077) (lf 3490077))) (node (node (lf 131404458746023) (lf 9372026953419035902006) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 1071964474259128388) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554573168844) (lf 6567788565847425204238) (lf 138554573168844) (lf 138554573168844)) (node (lf 3441021) (lf 9076843027138708570180) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 106507) (lf 8043492064049366286352) (lf 9224416987425234813010) (lf 106507)) (node (lf 11879702697) (lf 9150566947541339553850) (lf 11879702697) (lf 11879702697)) (node (lf 5436465227) (lf 1157562557281550418) (lf 5436465227) (lf 5436465227)) (node (lf 139654017433774) (lf 9002893891570336563214) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 47830836387863) (lf 7896044218846057807900) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 88520082333708) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416787) (lf 107762474844186) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 9076680872263355498518) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696838159) (lf 8855220874082240544808) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1157516373229092878) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 137454523727976) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 8560036937906308562980) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8560118009301034123428) (lf 9371846805035894243374) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 116561924391109) (lf 1157552658589745188) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 7748542315054057996300) (lf 1827025) (lf 1827025)) (node (lf 3522875) (lf 9224317884044176670758) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2804103272981491433476) (lf 7895909108658213191704) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 102816619602099) (lf 9371900862525073948744) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978771065200842) (lf 1157560360539963508) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507057856721) (lf 8781695092272004923406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028833030774806) (lf 8855419025868775440412) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639529) (lf 11946696754) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 130852890460196) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 9003083047152732979222) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843072142) (lf 9298239969427482083368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 725164212468531222) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 8707502790911056789516) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 7748515306650433257508) (lf 1056881) (lf 1056881))) (node (node (lf 7315234853) (lf 9372062977818008420398) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 1044926381672955942) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 5682272792713718054926) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424599) (lf 8707773027779420438578) (lf 3424599) (lf 3424599)))) (node (node (node (lf 351306060776202250) (lf 6420178592157042720796) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 103915996995749) (lf 9150548944137946316878) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448521) (lf 135249326424076) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 9224065673668950442006) (lf 2007157) (lf 2007157))) (node (node (lf 405355854179819530) (lf 6863008537417445982238) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 4228341787) (lf 17248993398) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 115460666966066) (lf 8120901705) (lf 8120901705)) (node (lf 17114833147) (lf 8560036932408750424090) (lf 17114833147) (lf 17114833147))) (node (node (lf 24191940468740) (lf 9297996777246626889772) (lf 24191940468740) (lf 24191940468740)) (node (lf 499769) (lf 1071945232067444758) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 6567734521552385032204) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 9224317882944665042980) (lf 3490065) (lf 3490065))) (node (node (lf 1062952877763625100) (lf 9372062981116543303732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14631403723) (lf 1157559256599134258) (lf 14631403723) (lf 14631403723)) (node (lf 68727060930637) (lf 9076491716680959082510) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 9003083062545895768114) (lf 3506545) (lf 3506545)))) (node (node (node (lf 114908697059469) (lf 6862963500321660567580) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 9371927891819419615318) (lf 65424767508503) (lf 65424767508503)) (node (lf 14698586323) (lf 84672461881366) (lf 14698586323) (lf 14698586323)) (node (lf 136905641074869) (lf 8707610882799672016918) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280076) (lf 9371864810638310735902) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004373065261210) (lf 945844441829752844) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 127556905664586) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245805) (lf 9224254827052323602458) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282306727) (lf 9372062976718496792620) (lf 12282306727) (lf 12282306727)) (node (lf 1515697) (lf 1157552657918656538) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 8707610877302113878028) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8707664934791293583398) (lf 3490079) (lf 3490079))) (node (node (lf 1071961176731410598) (lf 8043681238323460374586) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 112713566560397) (lf 1157560357318737988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 8781397854696597929998) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3359103) (lf 9224434994127162933316) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 81924) (lf 3506559) (lf 8781596046065551425610) (lf 81924)) (node (lf 3288719405) (lf 8043708259921224646714) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 1157554860163170378) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 8560090969007209201678) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990681) (lf 8043564128240474112028) (lf 12147990681) (lf 12147990681)) (node (lf 65424633258007) (lf 9372062999808240975958) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 111060741341206) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 7453286328980669349910) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 121506572230797) (lf 8043744273325080887326) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 1157555955514064908) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 137452510462026) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 9224317877447106904090) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31338833174565) (lf 9150404811357684154414) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105505) (lf 1157560354500165658) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 7748434228663000907788) (lf 778329) (lf 778329)) (node (lf 3359023) (lf 8560172046994641551398) (lf 3359023) (lf 3359023)))) (node (node (node (lf 221195) (lf 9371783738148436525072) (lf 9076897078030818508882) (lf 221195)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330891) (lf 1126027460996972648) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722695761) (lf 8707773007988211138574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 9371783744745506291740) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 141303619682337) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416773) (lf 130852219371546) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 8781559988681230073878) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550765582) (lf 9371783751342576058408) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 945844441963970574) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 137454926381166) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388959) (lf 9224119724561060380708) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3959808045) (lf 9298086850338686091310) (lf 3959808045) (lf 3959808045)) (node (lf 5839118409) (lf 1098968476816801825) (lf 5839118409) (lf 5839118409)) (node (lf 2105565) (lf 8707809035685718540300) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 9076861025044543668262) (lf 3506497) (lf 3506497)))) (node (node (node (lf 94568470151309) (lf 9371765728147973521432) (lf 94568470151309) (lf 94568470151309)) (node (lf 1482805) (lf 9298276015816687157320) (lf 1482805) (lf 1482805)) (node (lf 1071978770998050958) (lf 82472767504396) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023669) (lf 9076861011850404134926) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 9372062967922403770396) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 17248632906) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 107763280150566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 7453223280784909303834) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270353) (lf 7600842279266732589100) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 801729254424723478) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 6051207673089068548108) (lf 6241820701) (lf 6241820701)) (node (lf 3391749) (lf 8560199067492894195748) (lf 3391749) (lf 3391749))) (node (node (lf 97318390243469) (lf 7527172400960118521908) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1157555957258895398) (lf 1663051) (lf 1663051)) (node (lf 65977744687144) (lf 7748308128972945932302) (lf 65977744687144) (lf 65977744687144)) (node (lf 3408225) (lf 8707809056576439468082) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113810124972175) (lf 7526983236581629083676) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622757) (lf 9372026966613175435342) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 91268994875406) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944340) (lf 7748371183765775745046) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120409073901723) (lf 7600896314765679738910) (lf 120409073901723) (lf 120409073901723)) (node (lf 67623924949019) (lf 725162012774154252) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 135251876560946) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 7748434236359582302234) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11544101029) (lf 9150503889449974857772) (lf 11544101029) (lf 11544101029)) (node (lf 1056817) (lf 1157560354231730198) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 7231862344203410636812) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 9003074047650059616292) (lf 3473689) (lf 3473689))) (node (node (lf 3154436111) (lf 9371864823832450269238) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 945863679390810145) (lf 42336231399437) (lf 42336231399437)) (node (lf 68177238007852) (lf 7748371179367729233934) (lf 68177238007852) (lf 68177238007852)) (node (lf 3449251) (lf 9224281871739832057924) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1170973288927690757) (lf 5829873768000938803216) (lf 9224416983027188301898) (lf 1170973288927690757)) (node (lf 3288703017) (lf 8043735281518988918842) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 1157562556744679498) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 9076599803072016171022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12080873624) (lf 7896026204447548293148) (lf 12080873624) (lf 12080873624)) (node (lf 93696104730989123407757334) (lf 9372026973210245202010) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230546) (lf 130851950936086) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 567519531733008438) (lf 8781451902290172985366) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 1302559) (lf 9298140884738121613342) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1125988426924900364) (lf 8389107765) (lf 8389107765)) (node (lf 104575551798932480008470554) (lf 134154512400466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827243728959) (lf 9076897047244492931098) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 97318121824421) (lf 8855274920576303972398) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734143692805) (lf 747687706754334756) (lf 46734143692805) (lf 46734143692805)) (node (lf 729169) (lf 9076599801972504543244) (lf 729169) (lf 729169)) (node (lf 3391797) (lf 9224254833649393369126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 15944059559941) (lf 9371900831738748370960) (lf 9076897092324469669996) (lf 15944059559941)) (node (lf 8855234388183685070992) (lf 9150503904843137646664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 100949364644900102929465358) (lf 1108015261510713452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 8560235084195285319694) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429659287) (lf 8043699236229295472668) (lf 14429659287) (lf 14429659287)) (node (lf 3825655849) (lf 17248124940) (lf 3825655849) (lf 3825655849)) (node (lf 6376054867) (lf 91270471270436) (lf 6376054867) (lf 6376054867)) (node (lf 66528440393817) (lf 8707809041183276679190) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 105014032031887) (lf 9371846801737359360040) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 1157555955648282638) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 5682236762817187397644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 8560090981101837107236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3892690988) (lf 9371900848231422787630) (lf 3892690988) (lf 3892690988)) (node (lf 704584) (lf 1157522971909570598) (lf 704584) (lf 704584)) (node (lf 1777825) (lf 8707908114877520871436) (lf 1777825) (lf 1777825)) (node (lf 3490121) (lf 8707746006181656166450) (lf 3490121) (lf 3490121)))) (node (node (node (lf 918828892453732493) (lf 8855419023669752184856) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864357) (lf 8855419052257054507084) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 97865930522636) (lf 5436448841) (lf 5436448841)) (node (lf 2056439) (lf 9224480000436622770190) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 7527046288075924013086) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 17248878696) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 129753513033766) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 9002749782979330211866) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 8855247897879028072492) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 1157536164975558678) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 7748308127873434304524) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 9076707901557701165092) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884133) (lf 8855364995867386429492) (lf 130304812884133) (lf 130304812884133)) (node (lf 42886054371338) (lf 1157532868319674418) (lf 42886054371338) (lf 42886054371338)) (node (lf 136904835670185) (lf 9224047654872394416142) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 8707908135768241799218) (lf 3514795) (lf 3514795)))) (node (node (node (lf 927837191354318991) (lf 8043492070646436053020) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154597) (lf 9371927890719907987540) (lf 16443154597) (lf 16443154597)) (node (lf 1728595) (lf 115458251046926) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 9002749780780306956310) (lf 16712114389) (lf 16712114389))) (node (node (lf 119859250954395) (lf 8855274911780210950174) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001394393243) (lf 747686058225090572) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 127556503011396) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 9002812833374113513498) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30239724216359) (lf 8855364991469339918380) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 747682209196195866) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 9076536751577721241612) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9224443983734231646244) (lf 3391773) (lf 3391773))) (node (node (lf 91277957943850287122137102) (lf 8855401025763917086774) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 1062957275004371012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 9002749776382260445198) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375485) (lf 9002956971651933814852) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 11141300366) (lf 6862900443329807499280) (lf 9224471026222716846154) (lf 11141300366)) (node (lf 7583703081) (lf 9298122885732774887482) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 1157559258746617938) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654084812974) (lf 8560172033800502018062) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 116560313417880) (lf 7527109337371195686940) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015642841239) (lf 9372063014101892137072) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330785989) (lf 90170288537626) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 7453367393773962166294) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696870927) (lf 9372062969021915398174) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 1157515273717448718) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 130857453863016) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747998) (lf 7231871364596804927524) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104984289445) (lf 7600959373956556062766) (lf 128104984289445) (lf 128104984289445)) (node (lf 46184320770052) (lf 882795697723179044) (lf 46184320770052) (lf 46184320770052)) (node (lf 106390194915959185433296928) (lf 8560172032700990390284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 8707809049979369701414) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217707533) (lf 5829873772398985314328) (lf 42334217707533) (lf 42334217707533)) (node (lf 3624304691) (lf 9371873840927309676616) (lf 3624304691) (lf 3624304691)) (node (lf 122609439694991) (lf 1157559260625666158) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107185) (lf 9076743918260092289038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386419859607) (lf 8043735265026314502172) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825639449) (lf 10805788698) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 115459727441956) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077785) (lf 9076843001849941131286) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191075032088930599054) (lf 9150512894450206359592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341879) (lf 1157560353694859278) (lf 8523341879) (lf 8523341879)) (node (lf 9224362949183415074970) (lf 7453124193896525578252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056895) (lf 9076599815166644076580) (lf 1056895) (lf 1056895))) (node (node (lf 1417261) (lf 9150666020136072118318) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 945847189870624806) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 9076897039547911536652) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 9224254840246463135794) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43433863553039) (lf 9372080980121890029592) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 9372062994310682837068) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 127552744914956) (lf 5436416017) (lf 5436416017)) (node (lf 2056371) (lf 7748326147769501958166) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 8043564129339985739806) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254890043) (lf 16375881844) (lf 8254890043) (lf 8254890043)) (node (lf 5973385289) (lf 137450094542886) (lf 5973385289) (lf 5973385289)) (node (lf 69277555056698) (lf 7231871359099246788634) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 29139809902597) (lf 9371765739143089799212) (lf 29139809902597) (lf 29139809902597)) (node (lf 516153) (lf 1062938032812687382) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 9224047653772882788364) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 8781596025174830497828) (lf 3408145) (lf 3408145))) (node (node (lf 1062952877965025444) (lf 9298239976024551850036) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119860593524939) (lf 1157552659529269298) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355079848104) (lf 7748326143371455447054) (lf 136355079848104) (lf 136355079848104)) (node (lf 3441009) (lf 9003074055346641010738) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10035389090458612408334) (lf 9371657643955939688476) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 31339772796951) (lf 9372062998708729348180) (lf 31339772796951) (lf 31339772796951)) (node (lf 6040485971) (lf 134149948997646) (lf 6040485971) (lf 6040485971)) (node (lf 16443416757) (lf 7231871356900223533078) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069837) (lf 8043681222930297585694) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 882794047046451212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398278219) (lf 135253084520516) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8707745992987516633114) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3624255527) (lf 9150666019036560490540) (lf 3624255527) (lf 3624255527)) (node (lf 1548465) (lf 1157536165243994138) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7453232280287582666764) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 7231925408891845099558) (lf 3522845) (lf 3522845))) (node (node (lf 131403384938639) (lf 9298276005921082507318) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 1157555959272161348) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573168812) (lf 7748380186566983991310) (lf 138554573168812) (lf 138554573168812)) (node (lf 3473789) (lf 9224416979728653418564) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 5033271307) (lf 6862963493724590800912) (lf 8781713144053909782610) (lf 5033271307)) (node (lf 11879702673) (lf 9298140900131284402234) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806795) (lf 1157554862176436328) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 9076680867865308987406) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 8043618171436002656284) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 88520216551438) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368581) (lf 111061009776666) (lf 14564368581) (lf 14564368581)) (node (lf 136905775308983) (lf 9224254824853300346902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431767) (lf 9150368779262130241576) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685058205) (lf 1157522970298957838) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 130857722298476) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711701987074490430) (lf 8707610890496253411364) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1044931881915957412) (lf 9298077843139431333934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 116561924391109) (lf 1062939682818326564) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105567) (lf 9002920912068589207564) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 8707908129171172032550) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 9371909869724328706120) (lf 12282405043) (lf 12282405043)) (node (lf 999913480378728590) (lf 1157562559563251828) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9445818464107210014928) (lf 9076842997451894620174) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330573028833030774806) (lf 9150566931048665137180) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 17248436274) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 134151425392676) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 9224470997635414523926) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 9372026945722454507560) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 1157509776696098838) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 8781289767206029213708) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 8781532974780047196196) (lf 2105599) (lf 2105599))) (node (node (lf 4094009357) (lf 9372080992216517935150) (lf 4094009357) (lf 4094009357)) (node (lf 1044953874766045380) (lf 1157552658723962918) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66527500509225) (lf 6051207674188580175886) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539287) (lf 8781560004074392862770) (lf 3539287) (lf 3539287)))) (node (node (node (lf 351306061715726346) (lf 6641539521041959993372) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12685058227) (lf 9298122896727891165262) (lf 12685058227) (lf 12685058227)) (node (lf 16174948559) (lf 137448349712396) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 6125057705276382412822) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 405355854314037258) (lf 8043600158137004769310) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 8254906427) (lf 16778535034) (lf 8254906427) (lf 8254906427)) (node (lf 5973286937) (lf 127555295051826) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 8707610884998695272474) (lf 17114816699) (lf 17114816699))) (node (node (lf 28589986979844) (lf 9371783753541599313964) (lf 28589986979844) (lf 28589986979844)) (node (lf 499761) (lf 1157555956185153558) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 8707556834106585333772) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 8707908128071660404772) (lf 3522833) (lf 3522833))) (node (node (lf 8707709976289488437388) (lf 8043618185729653817398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631420107) (lf 1157560356110778418) (lf 14631420107) (lf 14631420107)) (node (lf 68727060930605) (lf 6125057700878335901710) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539313) (lf 9224443991430813040690) (lf 3539313) (lf 3539313)))) (node (node (node (lf 936836693155233932) (lf 7527046286976412385308) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 34638307680295) (lf 9150666042126304673878) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698602707) (lf 90170020102166) (lf 14698602707) (lf 14698602707)) (node (lf 139104664330421) (lf 8781397859094644441110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020239958028) (lf 8043708244528061857822) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126003273486450842) (lf 1157540562351046668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909905995) (lf 129755928952906) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067180221) (lf 9076707896060143026202) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282355879) (lf 9372080991117006307372) (lf 12282355879) (lf 12282355879)) (node (lf 1515681) (lf 1062938033081122842) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 8781397853597086302220) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 8781451911086266007590) (lf 3424553) (lf 3424553))) (node (node (lf 1071953480082833550) (lf 9150485882748046737466) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306960629963) (lf 1126007669787672644) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 9002758783581515202574) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 9224471022924181962820) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 2483134469) (lf 3539327) (lf 9076743951245441122378) (lf 2483134469)) (node (lf 3288719401) (lf 8855364999165921312826) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 1157555959674814538) (lf 130306155323533) (lf 130306155323533)) (node (lf 61580100878382) (lf 8707664921597154050062) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14295474329) (lf 6862999529118679597084) (lf 14295474329) (lf 14295474329)) (node (lf 65425170161703) (lf 9372081014206750490710) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045651) (lf 115458787917846) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 7748434234160559046678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861581) (lf 9371909846634584522782) (lf 12684861581) (lf 12684861581)) (node (lf 8389107771) (lf 1098966829160628236) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 127557442535506) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 9003074042152501477402) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 9371765740242601426990) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 1125988427864424474) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 8707664920497642422284) (lf 778321) (lf 778321)) (node (lf 3457327) (lf 8707745999584586399782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033385995) (lf 9150485859658302554128) (lf 9224480037820018114642) (lf 5033385995)) (node (lf 11879653521) (lf 9298276008120105762874) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534031) (lf 1157562558757945448) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722695729) (lf 9002920913168100835342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985504407) (lf 8043681221830785957916) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 141303753916449) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 134150754304026) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371592886) (lf 9002920917566147346454) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421577519247) (lf 7527172394363048755240) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 1157552657113350158) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 120410684874907) (lf 137455329034356) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388927) (lf 7231925407792333471780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3154485259) (lf 9371873826633658515502) (lf 3154485259) (lf 3154485259)) (node (lf 5772001352) (lf 1157560355171254308) (lf 5772001352) (lf 5772001352)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 9003083055948826001446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112160656195725) (lf 8043618169236979400728) (lf 112160656195725) (lf 112160656195725)) (node (lf 64325255864371) (lf 9372062992111659581512) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 84671790792716) (lf 5436465225) (lf 5436465225)) (node (lf 2056437) (lf 9224434964440348983310) (lf 2056437) (lf 2056437))) (node (node (lf 972878685320454294) (lf 6862945487022662680606) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416622745) (lf 14094180434) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068054) (lf 111061815083046) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854496202495295672) (lf 7748371185964799000602) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319071) (lf 8855220876281263800364) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 1157522970835828758) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 6124994649384040972300) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 8707773020082839044132) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577765) (lf 9371846808334429126708) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081294923) (lf 1157559255793827878) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 8559964868217642598414) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440993) (lf 8781596032871411892274) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13892837519) (lf 7600770212876601507868) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025317) (lf 9372062995410194464846) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 97866064740366) (lf 16174948553) (lf 16174948553)) (node (lf 68177774944308) (lf 8560027923010472411158) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 102265185861787) (lf 7822257243650597011486) (lf 102265185861787) (lf 102265185861787)) (node (lf 8254873627) (lf 725164211797442572) (lf 8254873627) (lf 8254873627)) (node (lf 14564368585) (lf 137450899849266) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 8560090975604278968346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12080971941) (lf 9298077842039919706156) (lf 12080971941) (lf 12080971941)) (node (lf 96718788214909369626001440) (lf 1125988427595989014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7453223273088327909388) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9076861023945032040484) (lf 3490073) (lf 3490073))) (node (node (lf 7449468967) (lf 7896134305132256542774) (lf 7449468967) (lf 7449468967)) (node (lf 59928551710733) (lf 945863684692525124) (lf 59928551710733) (lf 59928551710733)) (node (lf 61579966644268) (lf 8560027918612425900046) (lf 61579966644268) (lf 61579966644268)) (node (lf 3473785) (lf 8560235113882099269700) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1237135) (lf 6862891436130552741904) (lf 9076861044835752968266) (lf 1237135)) (node (lf 3288702993) (lf 9371900854828492554298) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1157552661676752978) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507191861423) (lf 9224173755661961019406) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14228357272) (lf 8043600157037493141532) (lf 14228357272) (lf 14228357272)) (node (lf 101717107957911) (lf 9298276025712291807322) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262711230532) (lf 134150485868566) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 65978684325942) (lf 9002812831175090257942) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 17044242358287) (lf 9371927861033094037534) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094009373) (lf 1157562552583929868) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 135254024044626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243663455) (lf 9224470999834437779482) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 101716168335525) (lf 9150422825756193669166) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412128261) (lf 801730896981164065) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056857) (lf 9224173754562449391628) (lf 1056857) (lf 1056857)) (node (lf 3424565) (lf 7748542329347709157414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740152582149) (lf 9372026932528314974224) (lf 9224480052113669275756) (lf 24740152582149)) (node (lf 1466419) (lf 9298077857433082495048) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 1157560360003092588) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279994892218925104) (lf 8707809036785230168078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782161559) (lf 8855355975473992138780) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 9529729038) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 97867541135396) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393785) (lf 8781596017478249103382) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 122606218076303) (lf 9371864816135868874792) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 1098966829294845966) (lf 8523341883) (lf 8523341883)) (node (lf 8191345281055680184474) (lf 6051171644292049518604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099197104318) (lf 8707664933691781955620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3087368202) (lf 9150548926545760272430) (lf 3087368202) (lf 3087368202)) (node (lf 704590) (lf 882796797234806822) (lf 704590) (lf 704590)) (node (lf 2105553) (lf 9224416948942327840780) (lf 2105553) (lf 2105553)) (node (lf 3539273) (lf 8781532982476628590642) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1171471) (lf 9372026936926361485336) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 9150666036628746534988) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 107761535320076) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 6051225692985136201750) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 8043555122140730982430) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 17248911468) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 130853024677926) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 9076536759274302636058) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1157540563022135318) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 8707538819708075819020) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 9224281854147646013476) (lf 3547567) (lf 3547567))) (node (node (lf 130303739076749) (lf 9371900851529957670964) (lf 130303739076749) (lf 130303739076749)) (node (lf 49483124137994) (lf 1157536166854606898) (lf 49483124137994) (lf 49483124137994)) (node (lf 136355549880520) (lf 6051225688587089690638) (lf 136355549880520) (lf 136355549880520)) (node (lf 3539297) (lf 8781695112063214223410) (lf 3539297) (lf 3539297)))) (node (node (node (lf 26939175854093) (lf 8855148809891132719132) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 9150666041026793046100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 50033618231379) (lf 127552879132686) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114357) (lf 9076536757075279380502) (lf 16712114357) (lf 16712114357))) (node (node (lf 119859250970779) (lf 9150422816960100646942) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015911276699) (lf 1157516373094875148) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 129755526299716) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 9076599809669085937690) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29689901285415) (lf 9371873825534146887724) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564833) (lf 1157522971104264218) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 9224110704167666089996) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9076897052742051069988) (lf 3440925) (lf 3440925))) (node (node (lf 131403519221927) (lf 9371909859828724056118) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1157554859760517188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 9076536752677232869390) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391869) (lf 9076743947946906239044) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 9224480033421971603530) (lf 1006739467)) (node (lf 7583703057) (lf 9371909862027747311674) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 1157560358258262098) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436039342) (lf 8707745986390446866446) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1237015) (lf 7600896313666168111132) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 9372081028500401651824) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804051) (lf 91269800181786) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 7748515298953851863062) (lf 16712130743) (lf 16712130743))) (node (node (lf 52228882915343) (lf 9372080983420424912926) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 747675606019481614) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 134155988795496) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634747966) (lf 7453232293481722200100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128105521160357) (lf 8855337970971087274030) (lf 128105521160357) (lf 128105521160357)) (node (lf 46184589205508) (lf 909817293339967524) (lf 46184589205508) (lf 46184589205508)) (node (lf 1827037) (lf 9002893890470824935436) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 8781596026274342125606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 3892740147) (lf 9150539933640156676168) (lf 3892740147) (lf 3892740147)) (node (lf 131405532717199) (lf 1157560360137310318) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 9224317870850037137422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 8043744272225569259548) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 11007172644) (lf 8120639541) (lf 8120639541)) (node (lf 7986667543) (lf 127554355527716) (lf 7986667543) (lf 7986667543)) (node (lf 113643749955258445950943288) (lf 9224416954439885979670) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104918) (lf 9298140890235679752232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 1125988427059118094) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956382669815962) (lf 7748272099076415275020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056893) (lf 9224173767756588924964) (lf 1056893) (lf 1056893))) (node (node (lf 7315267629) (lf 9298239972726016966702) (lf 7315267629) (lf 7315267629)) (node (lf 12101532535098593321028) (lf 1157540564095877158) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642313) (lf 9224470992137856385036) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391829) (lf 7748542335944778924082) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43433863667727) (lf 6198817663272125448220) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 9372081008709192351820) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965201) (lf 129751768203276) (lf 7583965201) (lf 7583965201)) (node (lf 1728691) (lf 8707556839604143472662) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 6862999530218191224862) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624059232283) (lf 17248977012) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 107764085456946) (lf 8120901717) (lf 8120901717)) (node (lf 68177976049722) (lf 7453232287984164061210) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 29140078338053) (lf 7527109346167288709164) (lf 29140078338053) (lf 29140078338053)) (node (lf 516145) (lf 1157554856673509398) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 6051225687487578062860) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 9002956954059747770404) (lf 3440913) (lf 3440913))) (node (node (lf 1062946280693858444) (lf 9372026952319524274228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860593524939) (lf 1157554858552557618) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117024664621220008) (lf 8707556835206096961550) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457393) (lf 9076861031641613434930) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10035389090458612408332) (lf 6862945485923151052828) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 65424767508531) (lf 8855419057754612645974) (lf 65424767508531) (lf 65424767508531)) (node (lf 6040502355) (lf 135249460641806) (lf 6040502355) (lf 6040502355)) (node (lf 139104933028053) (lf 7748380190965030502422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478020867438799962124) (lf 8043699237328807100446) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126004373065261234) (lf 1157532865769537548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 51133398278171) (lf 137452107808836) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 8781532969282489057306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059377319) (lf 9298239971626505338924) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 945844442769276954) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7748380185467472363532) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 7748434242956652068902) (lf 3359007) (lf 3359007))) (node (node (lf 131404458745999) (lf 9372062982216054931510) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849541) (lf 1098986072023400516) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957301805228) (lf 8560036925811680657422) (lf 131957301805228) (lf 131957301805228)) (node (lf 3506557) (lf 9003074065242245660740) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1812062219) (lf 7896026197850478526480) (lf 9224435001823744327762) (lf 1812062219)) (node (lf 16174686383) (lf 9371927876426256826426) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 1157555961688080488) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946281) (lf 9224254820455253835790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 8855274910680699322396) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 141300398063649) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443449557) (lf 115459056353306) (lf 16443449557) (lf 16443449557)) (node (lf 17114783959) (lf 7748542320551616135190) (lf 17114783959) (lf 17114783959))) (node (node (lf 86441664234464075638292494) (lf 9371765736944066543656) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091061) (lf 882794047180668942) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 135255768875116) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889967) (lf 8781397866791225835556) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1044936279962468516) (lf 8043708253324154880046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13691846853) (lf 1157554857613033508) (lf 13691846853) (lf 13691846853)) (node (lf 1826977) (lf 9076707888363561631756) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 8781695105466144456742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479126669) (lf 6862900447727854010392) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 9150666034429723279432) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656526) (lf 1126035157578367094) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107209818288) (lf 9224416950041839468558) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261056277933719577) (lf 9298140883638609985564) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416639157) (lf 13154656324) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 135250937036836) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 6125057707475405668378) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 9298275998224501112872) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 738678859641421846) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9002650696090946486284) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 9076680879959936892964) (lf 2105597) (lf 2105597))) (node (node (lf 7315365933) (lf 9371765743541136310324) (lf 7315365933) (lf 7315365933)) (node (lf 118761216090308) (lf 1062940778772611105) (lf 118761216090308) (lf 118761216090308)) (node (lf 65978214719560) (lf 6567716508253387145230) (lf 65978214719560) (lf 65978214719560)) (node (lf 3359067) (lf 9002920932959310135346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10671497359) (lf 6715326497336932417564) (lf 10671497359) (lf 10671497359)) (node (lf 12148170917) (lf 9371909873022863589454) (lf 12148170917) (lf 12148170917)) (node (lf 14027448465) (lf 82472901722126) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 6567779563046216957974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 9371765731446508404766) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450011) (lf 17249026170) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 129754318340146) (lf 8120901657) (lf 8120901657)) (node (lf 16846119099) (lf 9002758790178584969242) (lf 16846119099) (lf 16846119099))) (node (node (lf 28590255415300) (lf 7527172396562072010796) (lf 28590255415300) (lf 28590255415300)) (node (lf 499745) (lf 1098966829831716886) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 9076491715581447454732) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 8781695104366632828964) (lf 3375385) (lf 3375385))) (node (node (lf 1433647) (lf 9297996782744185028662) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157562555134066738) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 6567779558648170446862) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375481) (lf 9224471013028577312818) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7674638256168252850316) (lf 8043555121041219354652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161715) (lf 9298239994716249522262) (lf 65425170161715) (lf 65425170161715)) (node (lf 119861130461395) (lf 91269531746326) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135043461982617780) (lf 9002758787979561713686) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10537361549) (lf 8855364983772758523934) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078618) (lf 1157552656979132428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626341195859) (lf 130855440597066) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345131196) (lf 8707809043382299934746) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100067236446375) (lf 7822230230848925761582) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105529) (lf 1157554856941944858) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 9076545758776975998988) (lf 14966972575) (lf 14966972575)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))) (node (node (lf 1071961176731410574) (lf 9371846811632964010042) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793849485) (lf 1157562556342026308) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 7231925395697705566222) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408255) (lf 9224480030123436720196) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 4630618117) (lf 6715299469142098378768) (lf 9224317903835385970762) (lf 4630618117)) (node (lf 3288719377) (lf 9298086856935755857978) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 1157559258209747018) (lf 130306960629957) (lf 130306960629957)) (node (lf 69276682272814) (lf 8781451897892126474254) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14295670937) (lf 8043591149838238384156) (lf 14295670937) (lf 14295670937)) (node (lf 65424633159703) (lf 9150666044325327929434) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 127553416003606) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 8560090973405255712790) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345229) (lf 8855419026968287068190) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 1157559254048997388) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 129756465823826) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 9224434971037418749978) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10920940896786848227366) (lf 7600896323561772761134) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1613893) (lf 1157562553523453978) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 8781451896792614846476) (lf 761945) (lf 761945)) (node (lf 3506479) (lf 8781532975879558823974) (lf 3506479) (lf 3506479)))) (node (node (node (lf 614411) (lf 9371846788543219826704) (lf 9003074085033454960744) (lf 614411)) (node (lf 16174686377) (lf 9372062984415078187066) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 1157555961956515948) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722499121) (lf 9076707889463073259534) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171548823) (lf 9150485866255372320796) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 137449759055994) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 135250265948186) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9076707893861119770646) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031895) (lf 7600959370658021179432) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341815) (lf 1062938032275816462) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 137455463252086) (lf 138003407855771) (lf 138003407855771)) (node (lf 140203773386943) (lf 7453286336677250744356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3959791627) (lf 9150539919346505515054) (lf 3959791627) (lf 3959791627)) (node (lf 5772001352) (lf 1125990077601628196) (lf 5772001352) (lf 5772001352)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 7453367409167124955186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112161729937549) (lf 9371846792941266337816) (lf 112161729937549) (lf 112161729937549)) (node (lf 64325524299827) (lf 9372081006510169096264) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965263) (lf 90169349013516) (lf 7583965263) (lf 7583965263)) (node (lf 2007251) (lf 9076870019049658892302) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 8043537107742221467678) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 17248698450) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101206) (lf 115459861659686) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056315) (lf 8707601877799440515098) (lf 2056315) (lf 2056315))) (node (node (lf 1319069) (lf 9297942734051098345516) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 882794047717539862) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 6567716507153875517452) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 8781559996377811468324) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577741) (lf 9298077846437966217268) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081278475) (lf 1157560355305472038) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803241) (lf 9002686725987477143566) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473761) (lf 9002956961756329164850) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13892968591) (lf 7822131141761518780444) (lf 13892968591) (lf 13892968591)) (node (lf 16443187381) (lf 9372081009808703979598) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 107761669537806) (lf 14027399313) (lf 14027399313)) (node (lf 68177573347380) (lf 8707601875600417259542) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 119857371906203) (lf 7896044219945569435678) (lf 119857371906203) (lf 119857371906203)) (node (lf 94905178124558541550665754) (lf 738678858970333196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 111063828348996) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 8707664928194223816730) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12081004709) (lf 9371864818334892130348) (lf 12081004709) (lf 12081004709)) (node (lf 1564861) (lf 738678859909857306) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7748371178268217606156) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9224434976534976888868) (lf 3522841) (lf 3522841))) (node (node (lf 7449468943) (lf 9150512902146787754038) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 945863682545041476) (lf 59928551661581) (lf 59928551661581)) (node (lf 68177036410924) (lf 8707601871202370748430) (lf 68177036410924) (lf 68177036410924)) (node (lf 3506553) (lf 8707809066472044118084) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1368207) (lf 8043483056850111528976) (lf 9224434997425697816650) (lf 1368207)) (node (lf 7583703085) (lf 8043744288718243676218) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1157554860700041298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773255855) (lf 7453367389375915655182) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14228553880) (lf 9371765730346996776988) (lf 14228553880) (lf 14228553880)) (node (lf 135802102669479) (lf 9372063002007264231514) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 135249997512726) (lf 119311307530437) (lf 119311307530437)) (node (lf 69277219209270) (lf 9076599807470062682134) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 34636696870935) (lf 9372026940224896368670) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107757) (lf 1157507577135939598) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 137453047332946) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663423) (lf 9224480007033692536858) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128104447402149) (lf 9297996778346138517550) (lf 128104447402149) (lf 128104447402149)) (node (lf 46184589230149) (lf 801730902282879012) (lf 46184589230149) (lf 46184589230149)) (node (lf 729121) (lf 7453367388276404027404) (lf 729121) (lf 729121)) (node (lf 3359031) (lf 8781559997477323096102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 9372062961325334003728) (lf 9224480056511715786868) (lf 24740957921293)) (node (lf 32439284441139) (lf 8855365006862502707272) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 1126029660020228204) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107241) (lf 8781596013080202592270) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 9371864809538799108124) (lf 14429708439) (lf 14429708439)) (node (lf 8120639543) (lf 10805690382) (lf 8120639543) (lf 8120639543)) (node (lf 7986667603) (lf 107763145932836) (lf 7986667603) (lf 7986667603)) (node (lf 66528440295513) (lf 9002956946363166375958) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122608365592727) (lf 7896134297435675148328) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228309039) (lf 1157559254183215118) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 6567680478356856487948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881518900173848766) (lf 8781451909986754379812) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3892674570) (lf 9371909855430677545006) (lf 3892674570) (lf 3892674570)) (node (lf 1646665) (lf 1157536166049300518) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9076861010750892507148) (lf 1712289) (lf 1712289)) (node (lf 3391821) (lf 9002893911361545863218) (lf 3391821) (lf 3391821)))) (node (node (node (lf 25840603766799) (lf 9298275989428408090648) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 9372026965513663807564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448785) (lf 111060070252556) (lf 5436448785) (lf 5436448785)) (node (lf 2023603) (lf 6567734527049943171094) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 6862972508620426952734) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 15973228654) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 134151559610406) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 9224110711864247484442) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 9297969755648862617644) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 1044923634303172630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 9002686724887965515788) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 8560235096289913225252) (lf 3383707) (lf 3383707))) (node (node (lf 130304812884109) (lf 8855419039062914973748) (lf 130304812884109) (lf 130304812884109)) (node (lf 49483258355722) (lf 945853789087875122) (lf 49483258355722) (lf 49483258355722)) (node (lf 136355549880488) (lf 6567734522651896659982) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375473) (lf 9003056040948131495986) (lf 3375473) (lf 3375473)))) (node (node (node (lf 44531361898509) (lf 9150296715071022415900) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 9298239993616737894484) (lf 1499191) (lf 1499191)) (node (lf 49483795300435) (lf 129751902421006) (lf 49483795300435) (lf 49483795300435)) (node (lf 16980549845) (lf 9224110709665224228886) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 138001528610971) (lf 801729253753634828) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 130855037943876) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 9224173762259030786074) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3087335463) (lf 9298140892434703007788) (lf 3087335463) (lf 3087335463)) (node (lf 2105535) (lf 882794047985975322) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 6567788564747913576460) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9224471005331995918372) (lf 3473693) (lf 3473693))) (node (node (lf 131403519221903) (lf 9371927874227233570870) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1071964470836232225) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 9224110705267177717774) (lf 139104127393965) (lf 139104127393965)) (node (lf 3416479) (lf 9224317900536851087428) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1812045835) (lf 7895918111459421437968) (lf 8707908153360427843666) (lf 1812045835)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1126015366369067090) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 8781532962685419290638) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 30238650343447) (lf 7822257242551085383708) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 9372081032898448162936) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916741) (lf 97866870046746) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672215) (lf 9002893895968383074326) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 7379481348182792060968) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107357) (lf 747675612126429198) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 135255500439656) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186634616894) (lf 7748380198661611896868) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828759099802173604) (lf 9150485876150976970798) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111747322053) (lf 1157536165915082788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 9224254819355742208012) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 9076743931454231822374) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1623439588072972435460) (lf 6862891440528599253016) (lf 1623439588072972435460) (lf 1623439588072972435460)) (node (lf 3892756531) (lf 9298113886230101524552) (lf 3892756531) (lf 3892756531)) (node (lf 131406606491791) (lf 1157562559160598638) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192074417) (lf 8707908115977032499214) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261038684137005078) (lf 9298122869240100470812) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825541145) (lf 11141390374) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 129753378816036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 9003074039953478221846) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 9371927866530652176424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 1157562552718147598) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 8559928838321111941132) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 7453367401470543560740) (lf 1056889) (lf 1056889))) (node (node (lf 3020201997) (lf 9298276001523035996206) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 1044926379994693665) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 9224479999337111142412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424597) (lf 8560199075189475590194) (lf 3424597) (lf 3424597)))) (node (node (node (lf 207182076607324170) (lf 6346391615862070296604) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 12416622771) (lf 8855401038958056620110) (lf 12416622771) (lf 12416622771)) (node (lf 14027448525) (lf 134149814779916) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149123762) (lf 9002704744784033169430) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 261225272941174794) (lf 8043591150937750011934) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 4228341811) (lf 16510099574) (lf 4228341811) (lf 4228341811)) (node (lf 5973385241) (lf 111062620389426) (lf 5973385241) (lf 5973385241)) (node (lf 69277487677498) (lf 7748380193164053757978) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 28590255439909) (lf 8043618180232095678508) (lf 28590255439909) (lf 28590255439909)) (node (lf 1056831) (lf 1071939182068506646) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9076743930354720194596) (lf 3457297) (lf 3457297))) (node (node (lf 1062952877965025420) (lf 9298276004821570879540) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13826097355) (lf 1157555958064201778) (lf 13826097355) (lf 13826097355)) (node (lf 1941613) (lf 8781343811501069385742) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 9224434984231558283314) (lf 3482023) (lf 3482023)))) (node (node (node (lf 97316511015053) (lf 8043537106642709839900) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 9298140915524447191126) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410953392339) (lf 137448483930126) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 8560036930209727168534) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958042) (lf 8855355976573503766558) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 909815644810723340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626206978123) (lf 115462277578826) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 9002893898167406329882) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745435815) (lf 9372026947921477763116) (lf 11745435815) (lf 11745435815)) (node (lf 2105533) (lf 1157540563290570778) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 8560036924712169029644) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 8560090982201348735014) (lf 3408159) (lf 3408159))) (node (node (lf 855780697969049742) (lf 9372080996614564446262) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871749) (lf 1157559257807093828) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554371571884) (lf 8707610878401625505806) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539325) (lf 9076861041537218084932) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 122891) (lf 9371765723749927010320) (lf 9076870056433054236754) (lf 122891)) (node (lf 11879686313) (lf 9150666026733141884986) (lf 11879686313) (lf 11879686313)) (node (lf 7449731147) (lf 1157559260223012968) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946257) (lf 7748542316153569624078) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47282624069655) (lf 9150422815860589019164) (lf 47282624069655) (lf 47282624069655)) (node (lf 9076653869361651925158) (lf 141300800765985) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804037) (lf 127553684439066) (lf 14832804037) (lf 14832804037)) (node (lf 17114783927) (lf 8560199059796312801302) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572614550798358) (lf 8043618178033072422952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 909815644944941070) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 137454792163436) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824415) (lf 9002758795676143108132) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1044936280432255142) (lf 8855364992568851546158) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14228717765) (lf 1071946878649925665) (lf 14228717765) (lf 14228717765)) (node (lf 1810649) (lf 9224281840953506480140) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 9003056034351061729318) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552868493) (lf 8043492068447412797464) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 9298239987019668127816) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297806) (lf 1157562559697469558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464106941382832) (lf 8781713106670514438158) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 9371927859933582409756) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 17248583748) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 137449960325156) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238745) (lf 6567779565245240213530) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270365) (lf 9372062974519473537064) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 747680004065992726) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9076437672385918910476) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 9224254832549881741348) (lf 2105593) (lf 2105593))) (node (node (lf 7315234829) (lf 8043618184630142189620) (lf 7315234829) (lf 7315234829)) (node (lf 127557846040777) (lf 1157554857747251238) (lf 127557846040777) (lf 127557846040777)) (node (lf 65978214719528) (lf 7231799294908138962958) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539291) (lf 9224281861844227407922) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11745239183) (lf 6862900449926877265948) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 9150666037728258162766) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 84671925010446) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 7231862349700968775702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 7379535385880762466334) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840795) (lf 725157614727577612) (lf 3959840795) (lf 3959840795)) (node (lf 14564384981) (lf 130853829984306) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 9224119719063502241818) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517413531813) (lf 9150485875051465343020) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 1157559254720086038) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 6125057699778824273932) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 9076843009546522525732) (lf 3408153) (lf 3408153))) (node (node (lf 3288719399) (lf 9371783759039157452854) (lf 3288719399) (lf 3288719399)) (node (lf 59928820162635) (lf 909834887673495620) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 7231862345302922264590) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408249) (lf 7748542345840383574084) (lf 3408249) (lf 3408249)))) (node (node (node (lf 936845490254913678) (lf 9297933718055750565916) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 30239992635415) (lf 9372026971011221946454) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 97866601611286) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 9224119716864478986262) (lf 2023543) (lf 2023543))) (node (node (lf 12684861595) (lf 9371873817837565493278) (lf 12684861595) (lf 12684861595)) (node (lf 4094124085) (lf 1157554856002420748) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195851) (lf 134153975529546) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445872513900345000124) (lf 9002956948562189631514) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 9297969756748374245422) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 1157555956453589018) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 7231925394598193938444) (lf 17114587295) (lf 17114587295)) (node (lf 3506473) (lf 9076599816266155704358) (lf 3506473) (lf 3506473))) (node (node (lf 8781505959783715618958) (lf 8043699252721969889338) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 1157540566511796298) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 7453286324582622838798) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441023) (lf 8560235117180634153034) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p35261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1054014803f0082207c4478143042a152418889ed0ea61d143b580faa2bb1cec3a089f10e7a27dc2ed89530e7e27d42d4837d05720aec15a891d108626f488f80112145456e39d873f13ea27a426a873d13ee196c3a089f122a217644f185db12a6277c398838106ee1aec3f087470eaa2b2c8a68ad5103e085433e89ed03b645560af85ce93db00a401f881f028627b28a8c9df159945264ef873b0e8227c439e89f7072e278c2ec8acc93db115403a49dfa292175c39d873f13ea1d044f8873d13ee1cc42d485a30be617c44ef89ed0b0e162c26a84d909ba27a44f08843072e129432c8085111e0c4437b87ed0e8a45343e8881f13df085431649ed93be1d0439e85f12292175c39d873f13ea27dc39885a90b46166c8a886590cb619744f489bd094a021c04483f71086223c0a08549062227b43a2876b0fda03dc37a80c70a5a27bc283850917fd27b639d873f13ea0aec0a087310b52166c3af87df01721ae404a84b50cfe130c4f65151a292175c39d873f13ea1d044f8873d13ee1cc42d6838307024544447813f0a920c448a786f706be1fb43fa87450e961f443b8862d01f611540148081103d45468a485d70e761cfc4fa873122a21aec3ef87e70e8a1d2c3f6876522aa210c8acc1410179455e10a84550c59455639e873b13ee1cc4042808313d226f42a0915386161bda8a8c2bb056a210c04189bca29f0c442a486bb0dee1f7c82fc7ef0fd9277e39d873f13ea277c48e82b908d61cf48a489f70e62435c82f89e8a29b16b41c183812299417e3a0873f1596125c82f514d807e020286bc65b09aa150435d848b21ae1f7a8a5c0090729277e3a0873d0be61cec39f89f513ee0df41bb836f0c8e195432890bd137a197489b89dea2931cec3a089f10e7e27d42da89e10b6616b42d483bea28f1d0439e838106fa43bc2f951458fc61fc28a1c74d0ecd45065e982e11849277e17a89dea27f0034851513d81ee44ee3b587450ebe02f289cc54901f544de61d82e117b144d60048390a2672bfc0db8b9ca26300841e5512f984e07945df512d883e30da895c2f101c944a607e812501cd449e3a0873b0c2144961c0836f002200340fb51238e7615ec2d851218b8e1b1288fc21f02be065a43fd11f060a0c0443f511f90f20c3c450511d8e6e133c2ae8592a20f117c883511ba1b203ea88cc19f033a087c0b350e98b361cec874413786de166c09b51178c9e0a7288ac5930e2e43443e05105828e154488251138f16094a1a1c343043205d40fb5111828e0c5c19d8384a21f128c047510da1e214b2885c3970121442610b81d6a20f0e5c1de51058ae216c287ac4590ae243f487a85b107a2440e27283a0a2030a0c11b50ff95e62bd41c246418e82190287ec54b0a9a0e8287dc79d06c943e61378232a1ef187430250f588b210ea879c3d1087543c623e86510a61434e8698364a1df057c0d050ed8d4a43ae32684c0a1d3184c22050e7853a439632782a4a1c71d343e650e182ea0a7286fc7470fc143662c9876b0fde1f0a85bc53721b103d685b80f4a1b3157486c424f864e093a86ec17703ed436e0a3855b0082042286cc4cb08da164c24487c321af1fbc3da47c98e961f242c950d58b2e10ea869c79b21a31fec3fc50cb9eb214147a6424f85fe0aa411783652196093a867c7ef0f154336129836521971e2c3f7879ca193128c13650c78b961b12862c21f0632057c0e850c38292428c2d48384a183102c0e950bf81f6094c3b687e30f1942f60af90bb863209b285cc397078142de3b883650e961e8a85ac1f10e421862859c7210c2542c613190af831a0592854c08b21520242856c2c9215142ae0d981aca15313a485150a784ba022a852c14909da0312851c149018942863fd87928e371ccc38d509f8e6a15241b280fb0f3a42763f7876aa1371ce4315909986ca1f543eb87a0a12f1cd439c85e2a12b09ac0b3509383c605ba822c7410e7a1cec53385ff14c1266e39e9045133526160b487410e760e041b789850c22184c03381f6a12307740b7508f803e42360f181b0a11709740b250898d0a16ec1d55087882e0f3a06dc10d01b5421621083cea1071d0439f90818b9a41fe1d783a8a0fb0ebc1d8839d17f1418625783ac930b1cf439d837706de261436f865305e54146004815c930b418432884f102d20e041b7907d03f2194c5eb81690e7e1cec1be836f0c96194c5ed829f03ca26148288474a0fb194c5e8507b8e821cf4835507987f20e8283bc48708e541d62578474a0e7197411a50718cbe11ca830c6510c8a192c8308b7720d23052830d061170230e4834c2df20b941868348169045a0dbc1be829f20c141be0f281aca0c313c439f873d0466418423949858e7e1cec0f28985130641b63408474a0d70fdc2f8506985022b62833cc39090e2fe2832c18502e1418e20f8c34a0c3197c33089f2a0bf16b42d483bd0ba941761408236a0b7092411a5059892e024282bc1b3035d415624b83a0a0a70f7482650518d0a413e34389b8a09b009c1e650478d0a2992822c7410e7a411c822504b87c20f32824c2df046d411e3a0873d0bba177c4da5045928e17644a250438366410612e8166a07f06fc0d7503d804e06c281dc023036140e620f83aca06f008c81ac1e5036140ce0f28c1c976b30440f28bb4a063114410985b90c55) (ReplayFast.packedGroup 6 0x17642ef897691bb1d0439f85ad0b5222be1de85cc911f128c1d0481f8b5a0e0c1c0837d111e065a3d6c65d0616094435d878b0fde1f7a08cc73b0e7a295408c89530e82293c3d685db103e259a3d6c95302322e743d688af0742458c5f683af226922be4a98119173a11fc457914b17d922be4a988af02321cfc39d8a530e7a295446e89c90cba128c61448dd86fa0ddc86448af909200a44a988dd0c9230a23adc74d0eb521261c081190e76254c39e8a550e82293c1bb81db12ce176c89947ad82321eb44a9881e8f5b04644a9873b0e7e294c39e8a550e82293c1c0837d12ce176c60d85b7034224b208cc11904d61eb208cc7ad04861cfc39d8a530e82293c08c892d0b6e254c39e8a551092196c4578c1b0dc63094329864b0ca22f4c61089e3181927a61c0836f13bf07e400781fc91f314a45bc48af8e7e1d0408c85ce90931cfc39d8a530e82293c08c892d0b6e173c60f47ad82ca04663d6873b0e7e294c39e8a550232197432d89c91492057c414c089009104663d68029029a1cfc39d8a530e7a295408c8829109222bc02485490622057c4e482b5027e42fa424c7ad12a61cec39e8a550e82293c01d89de8233254c39d873d14aa1d04527811902be259c2ed826b185104663a0873b149e115410a81430f5a00a40a6873f14a61cf452a873113920c2c15a81191092094c3c5878d0e8a1d1c3a9879d0eda01c41b288f9227222ba47cc04d0e7e1cf439d838301fa021409b867d11f2044c5c041198e7e1cec52984dd056a1cf452a830b0e82293c22a821502861eb4014814d0e62166c1c1836f04a61e2c3a287530ebe1e7403880b906ca013404a8119027223e23d6c95307020ddc0eb87ad0e761d0452789530e7a29544efc9670bb6425461447ad8e761cfc5298741149e27a42db892d157e20a44a9873d14aa197432d89c91492057c4b387ad13bd2afe2d68383070202024f4c9530e7e1cec529873d14aa1d0452789e91392444c89d815f157e259c45785db1852022432d8a48a277254c1c0837703ae058a889c73b13d209ac4e44abf8e7627a44e489530e7a29543a08a4f0b5a0e0c1c0815f12ce02043d6882893db1d0439f818f0b9d27a64f689530e7e1cec529873d14aa1d041be836f0cba27a4614864917aa190c2e78c2d031e27d64fa8bbe93d31cec39e8a5512a61d04527838106ee27a24fac29f13e30a0408d49ed86ee254c1c0873b0e82293c39e8a55183627a62ed81d712cd278e119868508e127862db8aca90871cf43a088430bf1277e04488ae91bb1cfc39d8a530e7a295432e865b11ba27224dec76b0fde1d7a4a9c73d0e8217c248ec7490fa923765248089010e22bc424813f0a920c4407d84dd057644ea447c00f00fd210e1c0837703a1207e1c0837703a51eb607781b30bb600bc0258afe8f532afc1d88aca8f030e041be819e82371d0439f873d0e761cc44fb89f113ea45244f0845109b216d446e884302820aec08d8953041e176c31691510fa5046e39d874113e21cfc4fa914913c216d44ef873d13ee0e041bb87a90cba26f408d89e30bb2306c0e987410e7e057c2ea411b8e761cfc4fa88dd10860aec0a0914913c213643a089f108a21e040148041007e223c40f821513da1d4c3aa87570e8a1d1c3a4876b0ec21e843e3811b01751e0639d873f13ea1cf44fb87a90cba26f446e884305761d044f8914913c216d426c845113be16b42d1838106ee10540ed8387029a057c1da891d0f5a084c0c4874d0f011ea639d873f13ea237442182bb22be1d044f8914913c216d426c845113be1cf44fb87310b5a168c61486bb0bb21f944f187490f520ed48b38387082923764f4873b0e8227c439f89f5229227842da84d913be1cf44fb873107020ddc8b49165010e02144de888f06160ad435d88dd0fbe076c3a2814d222545964f4873b0e7e27d439e916513ed45a68af89e90e761d044f8873f13ea277c39e89f712a6176c61491658cba45928afc7410e7e45242e6915ea2cf00a439d874113e21cfc4fa914913c216d426c84510e620aec35d87e10e8e23740a08755111e00ec40f821500e92376014873b0e8227c439f89f5229227842da84d90e7a27dc398914f11ba176440f803f13c5457e32c89e90e761d044f8873f13ea45244f085b509b2277c39e89f70b5a168c60d85db0bb2254c4f1915f082a00a401f8041103e223c46e82bb056a210c8b2c0871379457e25189e9a2920e7c39d89e92292458c2d185ad13be1cec39e89f70e8227c48a489e10712278c20a80290e7e27d42da838106fa306c2ed8953007e010440f888f22be0ae415a891d21de26f28b1c7410e7e17321c4c5d907122fb28b0c5a90b5a0ef246ec73d0e7627dc18885490e8227c422a821502861cfc4fa8731070623728afc73d0e7627dc18885490e8227c422a821502861cfc4fa87310706196c26a88dd8d761f7c3f087450e8e1dac3aa87c501f201c42c980c7022a013409b88dca293277c39d873f13ea1d044f8873d13ee16b42d4838106fa45242d985b7123a2b341e081a10bb617644a989e302be0e5c4de867d0cba2b528aec07522b71d548a8c7470ec202f208dc0950e7a1cec4fb87310b360e0c1b785490622164c07c83650236031c09a88dca293277c39d874113e21cf44fb85ad0b4645442ed85d912a6278c8ae915b2292)) (q (ReplayFast.packedGroup 6 0x16b41c083510b520ef4107847f06fa142c5299163108f067c417cacb0f7f1d0439d87bf0b6a211a3dfc7410e7625ec520450b811e23742d485ad077a1cec3ab850b12cd1d5e1c0837d21dd142e3d4835d93c224aa107c35112a6150423f87410e7e1cec549835d0a16214426b808d011e1efc3ab802907fe010401e80fd12f220bc10789bd0e7e1cec39885ad0b360e0c09b843b122629942b580510b2601c43a687c68eaf1efc39f873b0e6216b42d1838307020ddc2088109018e26f43ab807d07b6299441780df01c2244c513856b00a20cac2c9812113b312243e047578e761cfc3a08a930e6216b42cd838306de0f445478757105e085422085fb0c521f543a487c70b2615742b18a83122602bc09c49bd8e821cf41be800f149e447c2f947578b5a0e0c1c087568f7f1cec39f8741152616b41c18381088e11544de8a65105e0ffc3abc06100f9162e3b087e30f89142e1ae873f0e760d444a985410b16230c188850b13b11d363a487568a171cfc39d88c30e822a4c39885ad0b520e041be837706de1efc48983bd2186291405584d308a22a0c2b3911b00521d3428547bf8b520df452a474d8b5a168c208873f0e76042c4fa80e707a22992285c5ad0b4610441e1873f0e7627bc48989f514ca0f4454780cd0ac62dc407b84870ee6142c3a687be93eb1cfc39d85ad0b520e041be837706de0ef48618a4501560e8c54149ef8b360e0c1b780a30269276639f873b0b16230c188835d0a821cc42d1859b06ee0dbc37b87f50e961dc407b80c715aa1924322864705ee14bc51380cf151d162e39f873b1282020c4ec866115a90d7639f873b027e050446188511282020c551866113b10d464a9873f0e7616b41c1838108160d741a88143010220ba1a8c73f0e760d7423f839f12a6102c2d4837d06a2160c2c584cb09ae2a0c42889ef018e428c39d873f0e822a4c39885ad0b520e0c1c08095015a029c04083bf0236244c41785b3066227d24f7c73b06ba1cfc1a884cb1506135c428858b0b061d04549847f073e254c20583f70a821cc42d685a90b46166c1c1838106ee04244618311147614c436386f50fda1d143e88081077e20bc2d989ee94771cfc39d85a90b362a3c51d8abfa1d6131a51dc73b0e7e1d0454987310b5a16a41c18381012a02b40538081077e046c489882f0b660cc406689f5842a18b408f87758f9e12263fd877486a30d744a983f7070e1504398835113ea12244de85928913254c1c383f706ba0d4423f840b0b460e0c1bb8585147604242444a3b8e7e1cec3a085ad0b3628ec5478abf122615ac53284390876019c3094abf8b520df406f808d14ab028c8514a3b8e7e1cec2d6859b0abe158c532891300ca10ea244c5410e7e1cec39885a30b3628ec547852d0a6211ac36384890dea45143db4a3b88fe1cfc39d87310b360e0c1b790b70ac62a0c4898135014e02324fac5410e7e1cec39885a90b46166c3e087c30f8a1d3c3a287470eea1dac3da87ed0ec2123424486f50cc211ac36389d90a562a3c36685070a0611b427e8a2701ee2dcc54188c301ba13040418913012a214408f835301710d4639f873b0a821cc42d4859b06ee0d441888305061e230c513897921b6031c07080dd151e244c2b189bd0b2642dc3e087c315061d3c3a287750f6a047c244809508d613024dec73b0e7e1d0454985ad0b36111c22a8a65105e018421d435d88fe254c20583f7070e0f742a087410e7e1cf4398838106ee196c26a848d0f6a1edc3a287470f861fc437b835d137a19f413581d10be526f63988c07160e006c1e58419083a164a496c0bd137a03ea482cc0f095e30b2339c7410e7a1cec4968673152922be170823491532f54616837d06de27d2423c5bb12750e264a98905111e22a408c838106fa0e2451d826b03410e2644789050712250442388a902321d0439f873d0b5a16a42cd838307020df41b789530cfa126451d819f02ee05e4008800f21d2046c26081390c860f5c4578c2d14932fe41f08c08947716b42d483c10e76259c52785d90f52306c4bdc5b71255250639f873d010a020c33e48478b5a16a41e0873b0f52211a482c88f11b922be3a0873b1282241453f8097115d25063a0873f0e761a1404d8a93115f17645aa48a98e7a1cec2d685a9077a458c3d48a4690871a1453f481f8e7e1cf439d8a970d0a2a12339c5dd12f50e261c4888f0e821cfc2d685a907020df4339826b2152059400888af033d19ce08c881f008a210c339481f8e7a1cec39f8a970e822a542d685a907060e0440f807f1282017c03085b7077a26ec30b8a670baa180460e46738e7a1cec3a08a950b5a0e0c1c083770102076c418897b0066177457f4389911e196408c87410e7e1cec2d685a907060e041be837706de19cc046809114a609ac8618197001a02ac05483bd00fe046c8b180451152210c5498a45071229ca339c88f023219cc51d808a925b1d0439d892c9477294c3a0873f0b5a16a41c0837d06ee0dbc86180ab01520ef408d85cd0b5216b41de86590e7e1cec1be9119149222a62d485ad077a0abc3d487410e761cc4520892b115228ec2ec85b7099e453a529c38106fa0ddc1b780112185293e3a0873f0b5216b41de85d50e7629263d48a4493c716e456549c98b6a2b2a4b3c7410e7e175439d8a93127629042dd8aca925b) (ReplayFast.packedGroup 6 0x1cc442883c10d75029e39d874100da27543ef879d0e7a2a54188813f00761cfc54987310b5a0e0c1c080a7015a243c08d82af06620d944288087010229c441684d50422083435d893b12ee0f062d9875680db1e743bb875f0e7a1cec3a08a95062204fc01d873f15261cc42d6838307020ad44bd884d0782160c2678a7f1056029c056890f02360cc41b28123009a01f441689c50e821cec2d4837d06aa01b4091890f014e428a08ec7c30eee1cf439d8741152a152409f803b0e7e2a4c39885ad07060e04342811b014a243c2b38593023a0134037807d10590f0639d873f0e822a4c15a873d152a197439887df0d6e19fc35d875f12f621344e2873d0e761d0454a873f15261974121837d06de0f045af867d0932210c08d864914a60a721e0c5b30e761cfc3a08a93048603bc01d85ad07060e041be8081105a00c442483c10f7e00440cf43c18b5a16a488583c0938b00ec555497b856a04fc26e80b88efb1f5c3be492d828224b2489c73d0e761d0454a85490a8223040448a7090871cec39f8741152616a42cd8b630986210a3cfc36501761e7c3b0c7e30ec11ad63cf8364861f1d0439d85ad21d2185a01dc73b0e7e1d045498913109a0aec26e80290e7a2a541bb86b506b60c4418788c112ee03f486d803b023220b4227893e8d6b1cec39f87411526244c42682bb09ba00a439e8a950d6a16242a4854511820464020803d12ee20b4106893f828245723d6c7610fc61d5235ac73b0e7e1d045498913109a0aec26e8731127e1ad400789c50b661eb435c86bb0cfe19644de897a8f5b1cec39f87411526244c42682bb09ba0504014873d152a1cc42d4859b07060df41b787df0fce1d143a5876b0eca1d2405c88c101fa04d44878099012e29fc08d84c1053a11ac11690d70f5a2736538808913a927162d685a907020df40cf83bf12cd26f63a0873b0b52166c1be836f098e0a9453f809b02351ad649f873b0e82244c42685a90b360e0c1b78139121e1ad44de8099157e29fa4dec73b0e7e1d045498913109a0aec26e814100521cf454a87310b46166c5a580b912f61d7c32c87450ed61fb43a486f311821b1c07e85311676254e2848a8a8d6b1cec3a0859b127e0dbc1c18139121e1cfc5498913109a0aec26e81410e7a2a54398895307f226f453f8099161e02e44bd875f0ec219643a287470d6a1e7c46080fd008200f459d8977105a044c1068364937b166c2d48abe92a71cec3a0859b06de0e0c09c890f122621341c4897b013229fc4a983d892f71cec39f87411526244c42682bb09ba0504014873d152a2d7c05c865b0cba1d7c53889d50e8a02243b587491181254e39d87410b360dbc1c18139121e1cf454a873f152616a426084770a4a29c432d8b81165e04345af493f8e761cfc3a08a931226213415d84dd028200a439e8a950e6216b42d4859b0706025400680b90ebe1d843a287470ed61ebc3e28749118203f409b890f127e164c2b1856b1516298c21d83d1078604641f58387077a29042e687a8927f1cec3a085ad07020e0c03f882d0b52166c2248453089e298c5208119087624ae1fc83bc92271cec3a0873f152620ac05480ab02361a9453f868515b1214639e873b0e822a5439f8a930cb61974538808713a9211e0f38bc28f1f1fec3c7482b87020df41bb836f21851f8629786c70de51f4e86c80f88d6b1cc42d685a30ed61fb43a486f70052175c20a450b898212c453f435d8f961d92107d033177507ce3a0873f0b5a16a40f983bd0b9a16a42d681f3077a1d0439f873b0f522904522835d03e61ea42d485ad077a1cec39f8a450a16083c60f865d228e2712107c5a303e6142c2d4873b041e16b41de87a91472129439f873b148a2b54354864d15b107ce3a0873f0e7616b42d4859b07020df435a83bf073a0fdc3e98a93148a278c49f819f0fc22b440f9843b0c211f8639f873b0b5a166c2fd87e108722992413c00f16491f4e2d685a90d6a0efc1ce83f70b360e041be87d3087610e442381f38e821cec0f986128fa71d0439d86110d6a16b42d483bf073a1f4c1fb8ad10fc3107c56147d59802107c60e47d38e821cec51989c914c51ad63a0873f0b9a083c3a0873f0e7a1cec2d486b514e6441c2f8478b801e07e235ac50b041e1ad23a4c31101f51ad62d987410e7e1cf439d87310b520df42e785f10be641ec883914d14e220ac0a18455042a18b43e887d30faa1d143a387490fda1f843e386b514d21e2c4138a6b0d8e194c36e90bd141a273417f865d0de11ad639d87310b52166c1be8851097e19fc32786a1217a046c4e682af0cba1ad2428c73b0e620df423d865514d642f429d89cd105f19748a948278e761cc42d1859b06fa133c3c58a6b0a56195485e89cd0cba0ad435d478b8a764472285c20f0e821cfc39d87310b5a16a42d1859b07060e041c4850b09460fdc205839f14e229cc04083bf0c861914323882b0b6612fc295814308aa08543168a6914d61f5429d87490f8e4472285c73f0e7616b42d483bd11ba1ea452288dd0b5216b41de8649071219643a0873b0e620e041be837706de290428581a1033e05341358167138a19148a682b50616094c17a88270f1627f40a182150e8a093c3ce811b06ca05d419489988a1716a42d683bd11ba20ba1a8c74b02821d9405e420f841e1d0439e85f2841f))) (q (q (ReplayFast.packedGroup 6 0x1b023c6c3110de91dde2ca859908251dc6270857708b216c23b5c59313b2048a3b4c13f0606033c07b47658bde0e8205cc4d1013202e207dc1430062151c07d4759827e0c3401780fa8b170aec26e850b8b26162c05c417b83c2426a062c37d02f60034007836f0eb2439439d873d07060df40bd800d0b520314429873f13ee142c2d4859b0caa13023acc73b0e7a0e0c1be817b001a16a40628853001e1d642d9873f152e166c1b7829d13ee1d9404d8abf15091d9626e82bb02821cc405c8b4516821d9414087cb0fce1ae23acc73d0e761cfc54b803b0b5a16a456585b5077e291a3abc143057613748ad80728e9f0ae40c4474b87f201120bdc74b02f6458a3a5c73b0e7a00ec39f8a9702f62724523417b8e8216b40bd90e90e821cfc2d685a907020dbc1df90dd0b9d05ee39d873d0e8e20c4533817b0e96449439e873b14ce1d044dd861700a62caa3a5c73d0e76299c3a388310706166c1b78139122a014455843eb8f961d620bdc73d0e7600ec39f85a90b360e041b785fb0c0226ec0ff8a5302f6004442989f721da0faa3a3c3830b5a0e0403f4745842a115403843eb898e0faa36ecb5109623032339c4a3073d142e35283ea899f06e45cc448d8a921d2424686f687d71cf439d881f07d62a12246c7f509171f2c3b843eb81362d8a053c0a7117e228c0698872814f029c47880cd14390f061cb841484a7094c17282df17b90e260698b8684a72e1c1708b6c83e7426431640c980761cfc39d8a270b6e248a053c0cf01962432037c2e5035d01b65dd8c2105022f4a01dc1f3019200ec39d87410b461cf454a873f0b5a01b433e84a3014e1052036c7410e7600ec2d1806d1182022453889130e7e2a4c4a0884d05761374064806f0e7a2a5439885ad0b52029c20a8387091a0e7c3da83bf0e8a16cc3ef86ba83e701bc56a40c980de0e2456a406f8e761d0403688c10e7a2a5439f8a930cb619744e6406d8e7a1cec3a08a950622152439f8a9303e629c4036806f109a1374064406f80da01bc39e873b0e822a541888549027e00ec39f8a930e6216b42d1838106ee214404389d501ee1db43b887470e961e343fa82530dee05342eb81db078101b6037806d012a1d0439d85a30b360e0c1b780c7026a243c06580cd14462a2c36e853083e701bc03680950e7a1cec3a08a950622152439f8a930e62168c2cd838306de196c26a81f3018e04d448780cd151614c429686c708d61bcc3f8874707d507ce39d873f0e822a4c26a873d152a196c03783110a9204fc01d87310b5a168c07b876d0ee21d1c3a587b70fea123437b8387082204641c483e7160d032609f82bb227901be3a0873b00de01b40648a8b0a4a1cec3a080950b52166c2858ac6819313c42cd806d012a0dbc1c1806f01de039c09c806507b5029e2eb81f280df0f0c03680950e821cec2cd838306de04d4487806f15160334053884d0e761cfc3a08a930576137439e8a950622152409f913c814f1cec3a0836f0b3601b404a8383026a243c2b180cd0e7a2a541888549027e0ddc42880f717021da43a787bd0a1a1b1c3668a230c920bda037c73d0e761d0454a83110a9204fc05380c9109a214407b8b810ee21d2c3fa806e819301b439d874106de166c04a8383026a243c04c873f1526137405384f10e7a2a541888549027e0324538865b01ee1db43a3847507d71edc24540c98e761d041b7859b00da02541c18135121e16a404c809714fe046c23b86a10985029e39d874106de166c0368095070604d4487806d014e1d0439d806d019216b41c08383007601f4416810d15c200ac00140a7812a1d0439d838106fa0ddc1b7800f2186213404c8097137a29fc350811a80df0c442a487310b46166c32c86470fc101b639d874100760e041bb80a700da07444bb406d8e7a1cec3a08a950a9204fc03687450ed61d2401d85ad07060e04017806e8783104c339811884a7197415a8252814f01b43a2876b0e7a1cec3a08a950a9204fc01d873f152616b41c18381010220b41f5865d13aa1d24017897702be259c01d873b0e8216b41c08383010220b439e8a950a9204fc03687450ed61d240188849078229c42d480a721710fae3a0873b00da1d141e08a710fda1dac39e8a950622152439886f30dee175c363873b0e8216b41c0838300760204416873d152a0c442a4813f0b46166c3a480f70062031c42484150946125c2978c130a0e2a2a1e0c73b0e8216b41c083830076020441687ed0f6a1dac39e8a950622152409f873f15261cc42d1865b09aa1bdc2eb8749091a00c41c38415109104762a480a4814f27b439d87410b5a0e041c1803b010220b403687450f5e1dac39e8a950622152409f85a30b3645841c38397023200c422780f915da0fac063898507862c342988952814b04fc07d406d8e761d0409f873f15261d7c036884d09ba0aec05c406d87020df41bb836f218600ec39d87410b5a0e0c1c0806d00df0204416406d8e761cfc3a08a93014e29fc26787c30eee1cf454a8549027e00ec398806d06a60abc08d80a5121e159c2c9812300de2aaa036c7df0e761d0403689d50e7e2a4c0538a7f099e0f043ce873d152a0c4409f803b0e620ddc1b7836510a21adc342811b014a243c1958a2304720bcc063811d15550f063a0873b06be0844106893b12ee1cec39f87411526) (ReplayFast.packedGroup 6 0x1e123dcc7e30f71002e3f7800a8f5f1fbc3d747958fde1e522c9c7cd0b251f063e385928f471f142c947a18f86164a3a1c7c10b250d963d18364827b1e841b2400b8e86002a08fc13d023d048609e812080e7050c0394123827a048a3dbc5710f6d19ee39e867a80fb052c03e474582861d123b4c53d0ed129ee39c915694f313948834a778586447a539c2c3217929c630090448103052c040407b829601ea03fc14b00fd04260a381088273051409c4135828a04d231fc7410c7d18f63a0863c8c771d0431d4a698e7240c2381c73d0e051b1639f86c48e5f1cec39746c38e7e1b0a360c73f0d8104ce0a281328e5b1cec396472b8e761caa394c73b0e511c0639e87008dff1cf437f46fd8e7a1bf23dfc14b0f7d296e18f90da8ef71f8c3bd4a538c8a3e923fdc61b082e18523d2c3650b26438c3d2479b88ea1e66278879381fa03aa3c4c1dd0f1208da1efc3df19ae1f7c3c9828120ba06a4221479383ba0a047a38f411e8a41743c4c2cf0346296229fc68f08ea1c142788a5287bf296c1ef8fcb1e5a06140b781e31c0a05c414384ad801a3a221efc02707be3f0479481b9035a41940f182871c02003474243df804e1e241ef84a9837206b21efc027171a2e3c0d681b1036a06f40b9828504ee0d943cd87a50ff61e9c3c987cd05ce141423a8473209a12b4254853f07be164a3c4c02703c2078c53481b9035e29c413b828702d6055c3c48e03001a3a1a3c4c2ff095e11d427d850505ce1e643c987a70ff620143c482510d5216fc34487390e3129c68328cda94d70d9417390a10f3529a60f18f2b1bba12bc534828714cd29a634686a90c8a3cc2533c00d1cb929763cd836494b7296c52e88fd850223f2532c3650f4e1e9252ec2811eb63d440b981e31bce0a0482e82cf05be3b1c52e84f1128a399c259868d0d5219147b14a5d88ea12cc0068e6694b70a0447e8cb30502417452d81a302e5296e82e82df059e0a0447e8027035a078c52d8de91d92297427889451cd212cc0508a63821603b252ec475096600347344a5b804e06b40ee8a59a0ea13c45298705095e1a3a529c6df0dc2178c30d8612949f03f404880eb148f11fc278847291fb009c221c1710466054c001443d846e23f423a42018886166421e41fb83f60dac1004767803a1d9a522c0212109046e2cd85ad088230d459589190235290608d86010fc128265048bc28f071f3c3fd8782934b2f0c6088c050a0626942538474934b1d0439f873b0d4a09bc2e7817f02e1046e08d873f0e762692519c73f0e7600ec53285b5146528ee48c841f164128c638386d6944706144f34a0580761d0439e8a04942b1b8c60f4a05940a1b2c5304a0997ae0a0461a49fd8cc22a024f3c24902ad046e39f873b13ce411c08d49e78d021a1c4f349278d521a322ddc741124e27f42dd85b7145d27f63a0873f14be16e451849f78a4a0f6a4fac529130927c661a8bd705062d6a4d2c9a514b927be4ec8c34922f1cfc48b49278e821cfc49349e193c230fa4b4c7410e7a295c52d85db12d1275620b83ac92ef30842578c0c923710a45e149198852275248bc91912ee246c2da891693d71d0439e899f0bb6268a423c1e3108d27960f1817293c706e40d749e1895e30624ecc4af182127562108c04926f1cfc39d803b151e16dc49b496192c22cda4e6c507143927263a0873d00762a243658a16938b13c423a49bd8dc61b523dec7410e761ef247fc73d0e7623fc4608a150d92284a47fc73d0e7623fc50749bb89e21b5a48cc7410e7e24624d7cbc317ae09fc5ad49ad986a12d45ad49a194ca26842ff8a5e934b27943418a58933b1d0439f8a7b0d0627aa4cbc4af096a2d324c9c027079d260e20b898183ba185a468c7410e7e1cf4468497b89620eb24bbc5b70b72265a48cc9b3123216ec4ca496f896a0eb24b3c00d098d25861b7837d053e2cac58c8b3316361c1c4f84953801e2caa4a2c12501d9250e0f28172928318043a0873b140a17fc504493b8a0e11d249cc26f046d24ce25884749263262c36589b4924f24c449985b5124d248e170891584fe08da303c7070c0d1f8639f873b0fc2245434186811301245639d873f0fc2046c34289ae922730d40f28bc6921f30e43238c1491ff29dc3658a7891fb1a1c36b48d1952224e42dd8a3e91831b3c36680c4917f107c613487385ca40ea429d0ab0be5214601390aa909b009c4214849804606ba416c027035d20ae1f08b709037009c1e547f9928a17f44a1438992aa0e0e43c8031103504de39d896d0b5a0f0c2d184130e8225844b589430bfe20c202ac381009a0dbc0fe83c30b46166c1bb82f90a620e2402a89871406079c41640558786168c2cd85310706013409b8427105a23a402a898887130f0c2d1859b0a620e0c02681370e7a1cec41581e7084e1fe44d289a3133a1b2c1c4484387ba0f2a418cb0307ca309a301c9570d9625ba300c6030c0200ea416cb7f0a1230da415cb7f05ca30da40fc05100a6234a3fcc7410e7623fc47e85ff11a11ef64c98a330bfe28ba3b3c10d00b51436399875d0ece1fec3d387f90f7a1f3438c850d0836164a05ec13f056e02f203ec22100f91fb62bc84be8fc3260c82789ac8fbf0a040b947bf88d208a403f47b788ae43ca3dac45f0a9a16c2315c7390c5519ee33d85550dfd1e7639e82c70cee)) (q (ReplayFast.packedGroup 6 0xa141cc81410a7e06d40de84af00ae0a1c0b981e303c2048202bc0570f2b31ec0068c6080af009c0f18057211d14fe0a08027035e06b43fd82cf03ba078c1f08ddf095e003429f8e5e8a2f12bc56c4399850a175c1e18141095e3c4c53f8ebd073206cc0df8d5f01fa010c0248463081e165428b855301d6039c04682ef084b0174051813887330f843fd428597521b1c3298285073212bc21281bd036a1fb414389d502e51e261438172884b12bc5334399895e0e62142c653004e050478884af050a396c1418425046e0b3c16f8ebd09f606fc3cd8d5e89f7009c0d644258ca605047888027050a396c1418788850b12bc0068ddb125e2d320a0c4af1515015e53f84fb02e61094140828504ee0b9c3cb87950ef21ff408f871900ae1a240a1873721f5048604f80a10d1e1a3453f8141057615b4090873314d71de41b249d5850e07744ea47ed804e0eb453f841708421fb40ee817303620a041428277171e2e3453547ed8c321c1434782810fd9299e3fd892f87ba2d2a3f6ca671bb913ee02d8173079e0cc4140828709f60b9c08f87790f2d0e660dc87fb07ba0e640dc8027035a1fec1d783b90fda105c1d347ed83ba11ac33f86190c2a1c143f685c90d1e05ac5dd892e8a7f0a1c29f47fb804e1fea5dec47100060e2c1d54a8b804e06e41d6841715162eee1e28474977309240ae4b4187c20f2a1cccb4107311f4653486f320be1f425dbc00919852ea62fd846b0bae0f0c363824507bf194c1ef4ba3801a39325cec3af08fe0e7a5c3c4f107992e060f181ac96ff0ec41d54b798d1a1a243998333161e1c625b8c505209a2db62398b6387ba2d7e23f83a096ab06cc5aa817f02c52d561ee85dd073a0ebc2e04b4d88420f2a5a5c39d168b0ebc1d54b4188fe11c259bc2eb166d099613290ae967f07740d64b3b88c601fa59bc2ef07092cbe134816696430b3c0d74b1b88120e823ccc799001e004458bcc7119162c56210896e961b12bc51d4a59848608d23ccc02714b22c340078011095e29fc5908b1b036a06fc0de8b1703ba06c432982cf162a1e6451d8ddc8f330a0c23a87991a852c5e58684af162e2756347870513aa186258dcb0d004e06bc0d682cf03ba2c6a590ca3b1b992c6e257853f162f194c656828318f52c56347868d065a1aa423a84fb0d8e1a3c34687330e321ac4322880517462992586c027037206b40ee84af001e2c1e1d684170842186438286450d121aa46394a5994b212bc00783ad0842379252cc1b9004e06b40ee81af14b2194c66d4a59859e296454ac26f045e05f40bf81568ff706b41e585e503ba1fea545c1ad0bca077430d8614950711fc1cd4a53849208ca16bc2c5070909d60028158848b091413a84af05ae29fc76d430785be2bfa16bca95004e0c1c82684f30796031c5de86c7084237dc0068e79050608dc347868d013e0b5c35786b10a1b14348ac430787ba11c423a847f078a0e9c1d783b107323e1213ac24504ea0c1c2578a7f0ca63b424a2c31503ad1a2e2438470860f09d401386c7095e29fc238847516d22dac27d84f30c8a3b743548483090e1a343448ed304fa1c64583868a84eb09d45418275095e0c1c73d82830d1a1aa45294307804e2b641e58421001a37e213ac4af004e1b1c13a8307128a41341e584fb09e610642388645161a1aa4241868d0d121ccc199871915162c3e3e48802928b11d4238847f12892c363298f7c860f009c363847108ea11fc27d84f3128a0f2c18386a909061a34344828304fa1ccc38c8b3f160f200c20c87c8860f009c23a847108fe13c44a283cb082e191473e8283060d2bfe11a81af048606cc0b3494587ba0f841e283a112de39ca183c2370d1e0b3c38286df0c221b8430d85e084eb12bc013827515b20f2c210800d0ca637c213ac4af004e2b641e58945046e08d40d781b104fa09d418381b5001a108458b8b1503d62bb63c2813c928b009c1e5847509e20b3c4a28aed0d521a34344822f0e0a199437086de95db10843228dfa95c303f40244ad988ea0f141d64ab1837e0f942f34a85882e0f2a122c24515092a8e2578a7e848b12bc1228a7f1db109167cd8245004e12bc238847509f62ee45db86c7046e09f413a81af046a06d40de8aa314ca1a2440287188d170e9c313c3cb075e0b461ee839c848b3e6c257847509e613ec2788471059e09141418e77128a28ec6fa424585a20b5c1678bb9176e1b1c1198aa30d161c1438c86df1006201432286e11f3e09142418a650f9206d431385e29547197c3228f9e952b194c7bc4a938e0a1a22545c65317512a163298f769507194c7bd4a7f8a0a11d251dc4210759267607e8090905f18a448e87c08a1b15a428647ef827e446a07ac13f01e9162e0a0858a891b04fc24647e38e6a453a3ebc13f213d1f362fd8a3a817b135c05e47cb933a00ea05cc14101711e3639a878c8f8f1cdc4174749827e1d223e2c73f22411f0e15f90e08f4f1cfc86346bb8e6e1aea35cc7370d7103e609f80f881ef04fc07b47178e661c5a38cc7330e311c4e39987128e2b1ccc38a46b78e6e1ada378c7350de101d60a1807480e3050c038462d8e7218b205bc141016d02ee0a080ba8de71cd437946f78e6a1bda377c7350ddd1bd639a86f48c531ce431447738f4e1dca3d5c7cb0f551de63e587788f631f5c3d847858fae) (q (ReplayFast.packedGroup 6 0x5fc4a485f91786237459589a5146605c24d2c64b0c9a269461b4a33978630d4143800d16b5254e17081ae91bb246484145f99ec626544a485f91232254a2fccf63129216ec4f688dd132a30143a0873d07020ddc2fc81d1081617c22fcc0270e821cf442185f8929316ec4a4841f2105272e0f381e5163125264ca85bb12921cfc3a085cd075e272c5d7800f0f9a0ea24e5c73f0e82173c1c0837d02d2065a3fcc7410e761fe24a4c73f0e82173c0bf89ed129116ee4ca85bb1585252673b8bae8b7716ec4a44917923a2002429c4f1059e1b7a2ddc5ad0b523d8c2cd8995087216ec3dec3bf0f79209e3aa876122b10d461a883648b77214c7b185bb041e079c41345bb8b5a3d8c2cd8995087229c420f83af122e16ec51985ff13962b7452bc6c91325272e39f874114be1cf42d4859b0be217cc322840b0ca2192c86284bf1396295c32e86811871214e01387410e7a214a7cfc6010e821cfc39d89b30bfa26e2600cc0107622f8248bc5a90b5a0eec7b1859b132a10e448b894892d72ff41d88c2492933d8c56847f992d61fe44a44afd87020df41bb836f15fa0ec487f496b8c021d0439d896b0bfe25b2555c0091f4926661ff83d6932b411c7cf85a90b5a41ec1dd8f630e821cf42f883dd07fe265248bc7a90f7916ee48b86010b7526563d48aab0f7a40cc5f947bd8e821cec3de8601132a17f44cc5047a0f6237213ac1b704e93e7e83d8f9e95eb2bd4822c01903591e060078780a067001c1c85031800e3e961d883909f3f105c3d483a89ec71d0439d86129eb7183c39742c185821b0a7a3c1430f821e8c3a6876100e60d7c8ac4edd82120c6c0474ebd863e075a2f2c61d0bc939f621381e715b116fe35485be9cf70ebc2e84ad9804e2b625a8c597077d2d3e5a88b4f070939de0f2816e9cbb1bcc82f90fa95b32b640d64bbb83c62eea6fdc28102e137e614381709bef0e8423f86669beb01fc0234df380ee067a57dc319042e0e1257ccafb15f20e125bbcb7716ea0e126f8c1f12165170e35485c2983f121c3334bf9850208ca5f7c6a90cc92f760d68bcf83661fb40b14bbb8fda2eea5e0c4610c812eee01390ab02c52ea61f283e11ae12e7e111863c96bf0a045a5c17102fe108c0b24b1784de05c2583c6ed0a761e92545c4f105cd25be25783aa8e3f434c38c42458586067a03ec46300f9015e4b7824500ae194438f8f1703ca05cc1408a8a95b30f2c2ee86049517194c794496f848a015c01381b9035a07940f3865112de003c0088a671b8525be6f9800d083e25bc73a4a67883e25ba4eacc9505be330247ec1dd03611fee16086c0848b1944122453f87ba2e1a122c24500ae14fc38fc00f0022378c58a8e628a7f14fc68446278842189a29fc71f0372009c363853f19d11c7e0dc8027035e06b43fd81dd07ba0a9c47e8a6713aa194c5e88bcf07420e7424d849f0c4e0edc2d884170e3d299e0078011190a12d458349d58ca63f0247ec249152a08ca153c6451a150a8e153836905451c7e38f86188c4f189c1d447ed82fe05ba122c65104891f460068c7a848b091402b8cb28f37398c0068de28f33129c1d5453f80120f841e685e70bca0e441ca815d02b214dc18586610fa1091632882448a2f125c1cf424580ae0912286c2cb0d8113ce82683dd074109163298cc711fa336202bc027048a145c02b800f169a3182240c07700850b5e07e879301ce023404882eb05de051416b4447804e000a211c2430465106e121867c87bf05fc1ef419186d60de40f68191054205f2122c53f04890f7e30e85c0848b015c122800f00222c5c25781b9001e1fec1f08a3b18cd0b9e16787928573039c0a381030b610a1628283ce84f31b042e7424580ae1e642d981b9004e1b1c0f084af14fe0f341e581ad035e17942f384f103ba0ca41678209088e1b84182862b0dbe1f3c38290a10d1e2a5417342058506294a0f0c3dd037b12bc5af8470828311fc2394057848a05040de81e10d8e015c3cd8204848b06f436380570282078410284af0a1908160138f3b07c20ae41e641e1837a050402b80270d8e06e40d681af212e07940f081df059e08141e685e709e2141437083050dbe1c14257868f050209dc0b582e702b242840048bef14b908160dc8027037a06b40f2814100ae0f8467741bd8282015c01386c7040a3c745c48b8b1e260f845a0842308360a141e68e5b09e612cc2388481090e1e8c3e490df0fea06f430e85fd0d1e1a2413c86ba837b17942f081bd0de508160a080570a7e06e42eb8027048a2f047c385b307c20f7c10281ac87bf06e44164205865200240ae81590722179417f82b1040a114484d414180ae05041ef84af0a1a1e6e0138797883e0f2a3c1c2bb0f4914360f28027035a17745dd860487bf0f7c36384af08ea0ae625783ad084237a453f8b9f09e600347348287013e05cc347868d02e211c426b81e1057214321efc46b0bae009c1e186c7037206b40d781e503c2077c25783df14fe16cc1d583ad075e111420e82d10bca179c31583050f9e4344850871905ce0a04347414180ae050478e853f895e40e20a0c4af207206e401381af035a0ca42eb82450b6605021ccc1e703590a1601383cb084e00346ed414188ea05041e585e5169a1064104862b0f0607aa0a0c2d1078a0ebc1d34121883e0e9a02bc6c70bf6) (ReplayFast.packedGroup 6 0x32460483df224e30121efc5bb1806068430e803b0b7a1a041d540c9908e105c2dd8c0303421d0439d85a30b360ddc1b7864b0c9e19343088c0b05ea14ac60283df0191211e0d083a8874b1a041d241a18e821cec2d6859b0342184c490861083430e041b781a10b5a166c21c8ad113be2682415c1b912e51f4e4238b2a8f530a0c34644d98e7a1cec0d884c790a611d21e4c67f0e2d0ece89981b9037e2ba20d0c3b30c96068456e43b38b6a00ec0d083af0b660ecc4b58c3f073e1aa4340847f1876191c2388c1887670f2427885b500761d0439e873b0dbe0b3c3228653098e30241d9907d004e18441ee8a84898f1aa4341823717b10ece2d6859b087216d401d83c90ac213640d087410e7a1cc45528c09186a418c1d98a610a7618143e4833710061c5a1e4c5bb0792300c8298a5e88df0f741e643c98b6a0ebc2d983c90bc20f741ce87a887930ebc2d983c907ba177c1ce8c0108a30f8401383cf127a107c5f9444b98160f845fe43c9a09a068460583af0b7616b42d183c9081e0e7c23f844b180e191c2398bfe88971aa43258c0887930ebc2d9839d180106861d785bb0e821cc42d685a30b361b1c228803b12f2068436586c90dce1ba4371844b098e1364237840f14962804295853101c2038c06388ad11ee15b41e48647180d0f2609f83cd0792006c22287d288df0e7c425882b08fe191c46884a708de41345ff48d180761d0453a86810c8611cc487484b8d8e168c2cd852b0c8e20ae8268c06898f16ec3a0873f0b5a168c2cd8a87149a14ac28b840e889725e40d086e308a200ec36586c7075e1d0439f83dd0896287c1ce837706de0bd432488d088970684228803b0d921b1c2d1859b06ee0dbc22580c70a620be44e4447b8e0e30ca225c3af08a20f740d0839d0076112c2b4847b0076295c5f0447b92f216cc1d783dd073a2602225c979075e0f740d0839d1056212c26c844b0dce1cc43d0847b213a131a425ca9d07c22a7a415c82b16e5131e36383af08a225e401d81a10d921b9c37484c70dc616cc425898187c23002425c5a30b3614ac3238bf6898f0f743a088b9073a03e41f383e517c111ee4bc81a10dce1364398844b0e8612243e483dd0dc6114401d86c90d8e0ebc3a085a90b46166c425847b0a5627241ce80dd1492241c3858681023e29d404a84c288f706844bc83dd08a200ec36483af0e8216a42cd847b01ba03844838339023e0e7404a8a490d02131c53a447b87ba25e40d0845100761b2436583af0e8227241ce8a490d0211ec508484b8fce1b1c2d1859b0cfe1adc15d82b513021d044258083139d234660383e117ed068622889790bc2178c1d788d10b660e041be87a916aa06824bcc4510b761d0439e8c0312f2260c5448503181e2a5c3268c2c952f1cf439f8741152216ec54b49838e7a1cfc3a0845112f22a4436385bb0b46166c2958983185a2a5e35486471851260e2d1859b1303193429549798b76300c2288979007517e62dd85f90c8630a24bcc0270d921b2c2dd87410e76295c20b8c2503622604613445188a2260c4bc8a9707ba297e1d785bb0762297a54bc0270b760f2c54b88be92f316d430e85db0dc62b3436489790d8e0ddc1b78af50c920bd257ac6c70b46166c83d86470a552b3636385a30b360ddc1b789790c92191c17a852b208d25e64bc8c32951b1c1c344498388a216d436383af0b761cfc39e85ad0b46166c4c18a8f0c3a1774528840f073e2b342958a8d0a062a5c6084acd88fe191c3318c33152f1d0439d80271036413420b88c111fa185a547c5bb1599297e1ce8bec93071cfc39e873b152e16ec4c18a5f0c9a30b43838979184d297e36385bb0e7e1cf42d1859b181e14ac2818a8c930718742f383dd07c20e745f98979804e297c49ec7410e76009c0d68983079d230e20b8616899b057c0e944518b6630042dd8c03153e16d422886c7075e1cfc39d87310b5a168c2cd8af50bb61b9c37486e30bb224f460389790232191c1cf841317fe14ac23f802900822a3c461850709fa03e4238909d099a1e8257ac5bb180616d436383af0e7e1cf42d1859b073e11fc3318c070c8e14ac54688c1073a0f742f381b315ea059c3248243046a2f3257ac5bb180606e45cb493d8b76300c36486e3180e191c5ff8141073d24de0c2816e926b0ebc39f873d11a216e42da893c8b772bd42dd85ad0b3641d4893892180ce10ea064c9210192230449b49218e821cfc39e893511821b245108a250b6e248249ac73d139241ec2db89350d96247a83dc73f0e7a2a343658a18a08f1cfc39d8a8f1182289a48bc9170c512bf63a0873b07020dbc0fc81f7086a184257acaf520f6411c2dd81dd0e821cf42f885f307ba0ffc0d9904515fa06b4000839095eb41ec2dd81dd0e821cf42f885f307fe06cc57a509f8d521a2284cc3b1075141d64f485baa09f0074001497d8e7e1cf44be4f9f890e11ba612c027036218041e749318e821cf449849b18e7a27242ff89b11311305682f87a0936317fc4d849a19f3e1d0439f873b13412ebe2818474936b17f44da4a5f918206ba4d8c6cb136126a61e8852a9317261c3a0873b131626424d3c00902b125f64d389a90cba25f2519cc150e0e30624c5c5fd13152656612870718412526170823691bb121c1ca45f98d9641ca2ddcf630e821cfc4ca85bb0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x94e42b88cd019e232207bc48b01ed03e607c87450e9a1dba09bc61d182104664128118823706bc2ef86d4819309fc119405580aa2b0c06481dd10a10326129800d02361d0439d8613061e2b0c06482a50e821cfc2d6859b087204dc840820e826f1d0439e813713450c3e0648ac30e821cfc39d84170c2e1f542e7817f083e24a2152c5bb0e821cec60d9083082e185c45f4253823601540d98ac3004e0e041b781f7061e094c0d64137903617644cf411b86ee0e042dd805503a62b0c2d685a9001e27b406483bf164a306c210881b07ba0f841ce8be880ab16ec2d6859b026e0a9402a80c90876046c0b189ed02ee2c9460d830f1232106460e411b80aa032400882a5026e1d0439f85a90b36133c2e7817902ee2afc18785ad0b3610ec39f873b0d4a12f4520811a80ab04dc02a844a897b16ec453405582c60e041be819f054a0e041b781f7061e015425e89a480ab0a941c0836f03ee0c3c1298055094e2b0c1be87f9053e19544f784bd8f9a420a02ac4bd02c605fc02a44bd826e112e064874684a7272c3e94055854a0e041b781f7061e16b42cd843b02c61cfc39d837d033e0154129844b162e1a92225cb1707020dbc0fb830f1586046c0f287f884a716ec5df8b19123625a202ac5ad0b521d0439f816307020df40cf85cd077a0a94009836f03ee059c2cd80ab04a612fc12e838106de07dc18785ad0b3610ec56185bb0b46125c1d0808d082603f402a89851632246c426405580aa2582129c0af061e16b42cd843b1586168c1bb836f097a193c325852b05ea03b402a825308962caa152c1370e821cfc00780c90e8e058c3c082a5168a17323a3c7410e7e0e041be84cf032e173a152c37d06de003c00684a712c60a9456185ad0b36058c3c087470ff225e421c89ad03ca29045e349798e8e3d8a4b5c5bb185a06fc58447f98e821cec3f09083082e185c8314747801e0dbc1c087f8826f0e041b78137001e1d1c3fcc1f900ce449a3a3c1370e821d1c0b1800d001e05fc39d86130b5a166c21c87f912532f0c5ad8171135e0a1c3278c348e8f1d0439f838106fa04dc00780c9032e173c56541379586009c09b8b3f061d04de2d6859b08762b0c2dd838106de24a40fe8b2b12321d1c09b884d008d25960dc815892c71cfc39d837d06de445c352495f8fda173a4aec2e1211d253e50d80cb11792506284899292432484526493d8a120f322eec94f0bba274a494c5ad0b360e041b7843f03fa1fe2492c17703f1248639f873d14a2176c4b1490f80360f8c1e549058a0a11ca47fd0df0f4523c62dd81e7225e003c59448d1890e0e4a267c5bb099e306a02cc01f00b1229e61681b91749212e06287410e7a26d44d14831984218742f148258076176406247bd8076031430e8a14883716ec39f873d0e0e0314344847508e2196c460847f1852106c11a4713896611d2063c023018e1cec2d1859b06ee0dbc363850705ca14bc17c8a1d139217fc0d840db803a036a376c52507b11ace20a80fd01cd17e600f81b08137239c46c809b1079114636488f0889725044c5441d87f20f5a20cc1e713d5068637687a4819303240d0912687bf10841d443bb884244c20d0c1a105a3105c1d440c985a217e406481a10b7616b42d1859b08720eec20985b30e8216b42d483df077e112a1efc38106ee16ec0eb873f0e7a1cc458188311542206c0df8119083210744b283df12c50eee2d6859b08720b441dd80c90bf206842d987410e7e1cf42d48029077e0e741ee844b1542206c20c8421083a11443598a430bb61bac4af8041007e229c41287450ea642743a446b38b6616b42d483bf15420e741ee881b08321074228842116561cf435485b7186a1acc3c089288d671b8c325912c88a31d0439f873d0e6200ec51f8a3d07bf1b8c37586a90d662c3c38942d18b6616b42d483bf0f7a0eec06482d107bd112e30e841f145d0f7e01387410e760f2c20b841f0c2230ca1ddc0c90bf21ef40d085b30b761d042d685a90b46103c1dd83df17ee009c1f08a290c3a30cc542912687bf16b42d185bb081e16a42d983bb07be212c013873d0e76114427881af059e230436f844a90971d0439e88d087bf16ec3a0873f0e7a0e041bb8a29145a28ac425865d0b6e25741ef89c28bf306841d585a90b5a16cc47f83bb0b761ef461481a10bf216ec39f837706de19343288655185a30c417a8bd50d520b844fd45f98b762fb4614873f0e7a1cec2d485a3181e241447b84a5090e192c5ea8a35147228dc2fc8c3091ff16ec0d085b30e7e1cec47f8bd50756129c48789050c961a94618826f1291243e2d685a9092e0efc1cf48ff8756195447bc5bb0c9e24123dec0c90f7a191c47b85bb0c86241247bc5bb0c8e303c23a85030c8a30c2468c5dd0bbe28fa425c7410e7a28a42ed8a2c8f7b0684064884b0f7922b6257847090a730444f784709097009c3a0873d0e7616a42cd837706de190c32286470c9212fc17a884b0c22184c20b81dd07960f3c0d885dd0bbe23044f08a7c9097168c2cd852b0b5a10e4425861d083e048450289e09097166c2d484bf10951ef6064802703421d0439d85ad0b52168c2cd837706de190c32286470c9212fc29582f5035a077430984390f7a212e4f788ff186d211e1f0838e8f7b16cc2d685a9035a07743de43df899a2492064c847082e) (ReplayFast.packedGroup 6 0x2b5456e8069018a02c405685bb07020dbc37182e117aa193c61680c713be2b7403480c5016216ec371813708d601543a0873f0e7616a42d189b90cb61aa430389ab1836105c25285cd072e0f5a063c069018a2b7437188f0816316ec4b18c26815b01a4062803b15ba16ec39d838106ee0dbc0568c290bb61ef44ad81d313da07e45e281e5132102b639f873b00d2289c062813708d62b74371865b0cba246450689c1011226ec0754069826e2b742dd873f0e7a0ddc1b780ad0c86193c17a806917aa30a417080b10b7601a456e80ad0c9e2f5417086431852031c1bb836f05ea1d0439f838120e6287c2ff89df131901a609b80ad0c9e190c56e80690dc62f6436486cb0e7e1cec23a84a712721a92145c3dd047f105c1eb4069847e129c0348add118211d409b423f80aa02b43278069018e08fc8a0861d0bc2178c1ee83d7082e068c87b423f815a1cec39f86a50c9e031c1b785ad0b360e041be823f03f20a7441a800d088108fe39f87410b9e02b439d86a50c86193c034913715ba2304063837706de0bd409b85bb00aa1cf41c0837d13da05d40e9826d106a26c41e8899b0bba17fc8388a9080d32b74063870f0e1a0ddc1b780ad0c9e0bd409b846b0e821cfc39e8381144217fc2fe861d131e281c0fc81fd02d2013403488ef047e1a840ba829b1426173c36e423f8e7a1cfc512867f0e7616a42cd86a513ba130415780950516048c3bc8790818f0ddc1b780ad0c9e0bd4321813715ba16ec39f873d184e30cc5eb86e305c202c6512873f0e7608dc13786a5046a129c32f8470815b04dc56e80550e821cfc0638c35016202b4324847b20da1aa42788c1d0b9a0ebc1ed8417074902b60638c3501621a0c0568add046e24aa058c0ad018e1cfc39e837706de02c4619864905ea135451240b1815a031c61a85bb184e04dc2358add0e7e1cf42d4859b0cb21b8c32b8a25047e27cc34384bf150102b656e80c7186a1c243858137059e230436582d305ca0b845eb864908f641b4056824104861992056cc35026e11ac39f873d0476275c05689d9150102b6550873f0e7a1cc42d4859b07020dbc26180b1015a025414a8911109e07e45e1811f056626dc0ef8a6a89ab16ec0638c27026e2b7436486e3087a192461940c795ba1c1c063816d83ca079c41c8bc6818f2b7438380c7187205b40d99095097905b656e8707018e30e4324892b05c206aa063c5bb15ba1c1c616813708d61d0439e838106de1b8c0638b8310960b3c0b684d50c3e25d425e81a30ff224940b1461f8b7630b43a0873f07020ddc0d981d322aa20c226ac13708d6196402a85bb185a2b7437185a90b460e041bb8961094a13540eb83f9083a03f4428804489ab1d0439e897502ce12f20b6cadd10960b4c167813708d6196432b87070b7630b4371870f0e1a1d0439f873d07020ddc2ff861f0c4224c42e7817f09aa0904137816d178e27b40ba81d3097a251a26ac46b0cb2195c2dd8c2d15ba1b8c02a8aa50e7a1cc41c08377048608ec333866508fe135483384850f4a41e415781d712d62542425c13708d6196432b85bb15ba1c1c61686e30e821cf41c0836f115208f451085ff109607e44c748a9826e2b74383846b0b7630b437186590cae22a44ac873f0e7a0e041b789610bfe212c0fc897f12fa197c4db49618e821cfc39e8a9113a6197c53749598e821cfc2e686590b7630b42358add00aa16a42d184a5072e0f64494c4f1137922a62dd8add0e0e30b43a0873d126220c451081b3097a08f40b3413795ba16ec45481370c8e193423d8929184e1c1c616447b88f630e2494c8a9026e193456e865512560b841bb836f05ea1d0439f873d0dc628945108929126230d43548c1c926318744ca492b92622f5a494c37706de04dc32a82f50c9a22a43a0873d07020df4510892913da07e414f898f13ba17fc504492986ee0dbc09b865505ea22a43268add0b761cf41c081d312b206e425e8707174104de4548add0b761d0439e837706de303c60889290c86193c60982f517a21b8c1708a210bfa04dc8418c0c91532b742dd80c51152190c3268c130dc6303a454c0c500762b742dd873b07020ddc1b789611152303c2ed86e31826192417a8bd105c2256c0e989ed176a06aa454c0c515ba16ec39f873b06fa0ddc1b786470caa0bd44958bd5185222a417089ed144e09b432e89c092570ddc1b7865505ea191c3a0873f0b9a031401d8add00aa16ec39d85ad0b520e0408c85db0dc644dc4ad892b03ad258656e85bb12c225a460d8c1d181a191c3de496986ee0dbc17a803b15ba16ec39f873b026e191c4b48bd5185230b417086a9144d25a6062803b0c3a258e3718c32826f16ec09b8c0e92c32b742dd86550c92303c3de8c108bbb1d0439e85dd138d24c63838bda925328cc6084921929e242a21ecc35087a2f5a48dc0cd1141005600a8002923316ec5be8add0e76168c2cd8c0f0a5e2732453c8a7131d233617081b0917f0b8481d48a793221b244c4487b8e762304365897090a316b42cd80610881212e56e80c50e0e18744ca89ed097a06aa41cc00f166520d6538884a8ff324c401d47d582fe05923e9c7410e7e24823e6c1bf20891e062b6833922291d1e19c8718889721a404b88388873217404c8834883322ac47a80cb13fd0c3e29380e6854b255443d80cb1195)) (q (ReplayFast.packedGroup 6 0x18aa264c2bb09ba02ec3d68072898b13242cb84c49073013c19a8122906b0aec35b48318a0e11ca415c3f9073920960e581c500d9208e0e181c900d919ee18e867a8ff317b40b147e184d605923b2c7650cf91f4e21a83d68f9712c423847bd88fe023203dc18f0f7e01ec23385d08f6b063c0b187bf038617443d3c46700fd1e4622e87798ae211023b8c0fd01c91d061ff81cd008d1cfe39f842908423eea39fce07083e37fa39ec18f058e059239dc3b30dbd1cc62bd870f868e1caa10ec6110c320874320470d8ade02b427084df073d1c2e09b8577073e137c056470987420f641ce84e50ae2152c22c80ac82db15bc0b646e987c60e42373cc150de51b7628184728d63059c16181628d5f119431f46a18aa602b2343c1630d0b0c640b2465d8af63d6a32dc503079d0e4e1d8839282db13840b642c18d2a0b02311c54d0821188615f86008c3f109c1e74601843e0c5403645e1831e174a2eec18f02c516ee0a38149214d16c600f80028b5b0bd407245a9828e052404645a3863a17a433d83a08b3717cc2fa831d0b1f156437f44d988b6183410e863e89ab118431f41358aee02b2071c33f0aea038c09a44cf84fe05c2263c6950ff512f62c3858d0b1e1b2c1968e5c890b0b2c3d342b5856a197435b448387ee0f5a23dc3210bde1c0221ec2290101106e38083b38c8a1c0a082c10501150e1627786c487030ee42e9437d8a460f621bbc40b07390dbe31782fd0696184217ec62f0c290bee0248045044201fa16bc59f020e0ae624a82af8122023416290a2853b18bc2fa403b80762bea13ec03b05ad083e01d82b882ef00ec59b416d80761ed209bc03b0ee1046601d90f481f300ec88240b180764442056c03b0b6101b601d838480ab0bec1b382fc807700ec3228ad5151e046401d8645015a015432885bb0e821cfc39e85a90b460e041be83770162074c136816d00da1aa407c8ba10c3a25cc4e88a910766177c33087d314da0fe425240f981f205b403686a906fa02b401d864506ee02c413683810b76074c547873f037209244a640f982da01b43548377070216ec05881d3151e046405687410e7e2f5c5c8861d105501b60568abb00da03e439f87410b9a0ebc4b7816c80db02c401d80ad0c9604645cc8137099e416c03689e9152905b61be80ad007619141bb80b104da0e042dd81d30c962a3c08c87410e7e30d45ed84bd174a279c124817f1296173c30e8c20826f015401d80ad0e7a1cec5e98237059e0b7c47c86de81630df4056803b0c960dbc058829f00220a82058ca8f02321d0439f80b1026e05b435481770c3a27a44d94177826e2a3c0b686a901f200ec328864b02321b1c2d4859b154212fc42989d9090612143e5909f08ea188c2b08b7882db2a3c02a803b0c96046461a90f7082e05b45e389f507b505b601d864b023230d42148838826f046401d864b026e05b461a413783ba02b4547803b0ca2192c08c813702fa05fc00885bf132e18744f88926826f03e40568a8f0076194432581190b52166c25f84af0f96249c30e8a08816304643a0873f016204dc10785cd075e05dc4b780f882ef046401d864b122504de058803b0c961d0439f8137178e257c61040b181f202b401d86510c961cf439d85a90b3627b45e984bf12ee131c058413780aa00ec328864b0b52166c57e84bf0fc1046601d9127082e015421a80f90c9604648308b32823302b407c803b0c96449c20b801f023241845ed411980aa00ec39e873b0e82184c0ee80f90c9606c416786df0a520b7c26c84af170503e601d8651158d03160dc89e681631cfc39e823508e2197c4fe40ad8ca600ee02a87410e7600ec3098afd0e7e02b40bb85ce815b02b456e82e1157600ec32a864f0c92449c20b80b11826418461c40b195ba02c406286e300aa00ec3a0873b0c262bf48938417075205dc49a40c58c9e195401d9127082e25dc1d640b195ba02b401d9127082e16ec1708bd50caa23dc1d640ad815a02c43a0873b0076184c0ee8055224e10d40d581b10372007c58940b18e821cec01d861303ba015489384350b7617e459440ad815a06cc02a87410e7600ec3098afd02ee058a056c03b0e821cec309806983ba06aa01dcadd0b761cfc39d873107020ddc1b7813700d200ec06280ad0c86192417a80b1184e2a8461a8bd70232176c37486e705c24174513895b1786074c0eb803f13da208c60e821508aa08dc21e86af0d6209f427e87a4816302b403480c500762b7402a85bb0e760e041bb82af0162046430e85db053a03e420d81d312da0f4443d441b8c92450456e89ed03ca0b845d540f995ba16ec09b80ad0c9201a4062803b01620a7437386e90bb604641bb836f05ea1cec1c0895b0dae075c01f80410a0e079c014882301f2228a058c0ad0c8616ec05842af8c020a7605686430b760a74058c0b118590a76056864900d2031401d8add00aa1d0439f8825023218742ed81ab035a4114170914100022bc42e683f9075e0e445e540b186ee0dbc056864905ea01a409b8add0b761cfc39d8bd505c2106c11b8685144d02b603480c515ba16ec02a837706de02c405682cf05ea193c14e86e3185a23c4518860709e2105c1ed429d80aa0dbc1bb80ad05ea193c1678add00d2031405885bb0e821cfc6148c390f7a173451883af018f13c416883da815b) (q (ReplayFast.packedGroup 6 0x17ec38c87ff1006201486f8a650d76081c37588830f92183422488b08e2b1cd40a3814b101e0b740a2813b0b5e19fc3c785b30d721f743f490d114ca0834103821510fa220c45c8b9f0c1617ec38a80a68f1f19fc16e8c2f0e6a051c0a5880f027616bc1bf8641184622e410a85b70bb6299443b887d0fd21adc15a8659110e193c53944b78dc212dc2b3c6df0acd1b9633c88b28acf0b7456d44b78b5616741bd836d096e132e39586450d8112de1828735028a051c435832b0296203c41f82dd027616bc1bf81490cfe1a6434b888d0166025c1568b650e3a18f445c821505be0a2652e878f05110b762ce836d0d8e132c39582dd0d321a5c25b82e5028a052405985a506ea1b1c380814b0276051c2d7837f11d2208450d889b108a283c4ed87350a920c4404e84d10ace0ab41988b530dc62d7435e8641142e085422a87a4896f1b1c2ce836d0e5619fc39685a506ea1c040a2813b029213e4283850106ae180c48d87350dca033441b809b11ce13443d187b9096d1b960a2814710be222444c8097055a134425b87bb228602ea1abc145028e1b9216ec4cb0b4a0dd43638701028a051c16e83570dcb034c06786cd10e10d5e363859d06da1cac33f872d0296051c4bf83570dca20dc066880d08aa112444e860911291b9630184dd057616941ba86c70e02246c39a850109f2052c09d81470b5e0dfc3f287c90b661f9c32086b70dca1e944be80cd101a085444e497d82960514409821511d50d5e2d283750d8e1c0448d86030b3a0db439685fb0e5619fc4be835692ff05140a388ed019a227a48dc145028e246a4bec14b028e20dc0668335101a220422a860b113920de0a581451026115422488eb0c12238a301c145028e052441b80cd10790d5e1aa835306ae140427c81450276051c2d7837f09ba1f943e485b30fce1f6432086b70dc618a447580cd11390b76363859d06da132c39685fb0e5619fc2d283750e02052c0a2813b0b5e0dfc0a486030c82260416e88e91042286c4228a19142e1cd418882bb09ba085422a897d2286299408780ba85bb052c0a2813b05aa0b7441f80cb1212242c40c897f120d26060a5813b028e052444d88bd1176203c41d88b905aa0b744bfc7350576137410a845514ca25f63f487db0d6e1b8c31446038d8e16741b684cb0e5619fc39685a506ea1c042d982e50c0525de45d80cb121123fe2fd814b028e203c3d684491172182445848a781961524485483f828a051c0a4883f019620ea3f2c7370576137447f86b88c0717ec0a581450276051c0a488e91042286c44d884514321cd42a482bb09ba1ae43f287e7123a1eb450b8609140615ac22487c8899716941ba86c70e02052c0a281470b5e0dfc0a480a70e6625cc4b888e91042286c44d88450ada15244bb84cb041a085410882070c06285c48f88a7173e19042e385c90c1a28644fc8a0309ba114c0288f468997051c44d85a506ea1b1c3808a1b0a920c440a288e90ada0ce40a4884502962084399813b0b5e0dfc265836514ca201438d867f12fa285c320897f143217144fc845309b61e924bfc147113616941ba86c70e02286c2a4814511d215b40a4884502962084399813b09ba1f242298449074925f609d8a650fb60524422814b104216ac1bd84550f5a1e942d984dd0d862862265c14511d215b419c8149108a052c41087330b560dec09d82b7055a0aec159891f13b628644df8979142e11544be86c312c619fc34d8a0b0e36283c2658b0e92fb16cc2e5862b13f21f6426d87c892f316bc1bf85c70c8125de2d283750d8e1c040a28147014e25cc4b8889b14360c44474856d0672052c41087330b5e0dfc2fd863d142e17fc10a8455114e0524422814b10420514474813b06fe0db40fc81fd009a048c4ed8175123e0adc4bac0730e9a04f2091c097055a29ac0914973828a051c36786cb124125c60a281470d92246e48d88ee82430e7c1d7812092db007c5c04143827e050c00c803692d7079c30240df81be154408449698c8a1caa4b1c2c70cf21b124b0c2210101257e27484a492b70fdc1ec49598046000a142c02505092546190894d842e07424a5c3d908ae0f6a4a3c54d082524e600c903e926b0734404840b0b4717d42d185f6926311fc048492b8afe1caa386c54d073e117c386492587f20f52310c33b02ce18840b24913891e0e7a25cc491097211f21e8c4830ae20f6211cc4f107a208e448980271249249e0c785d0924b00344998b48922708e445448f9a0fe0e72460c0011f491e2e0a5814506fe0db43c5806a84730f4427888f9122623e41e8846b0b5616740a281491232007c11c800d118108e60a38145029214a407289250472022a492c37506da0bd248cc4bf0165244e23a84af09622d82488c37506fe074c47848f987a2193c2d2859d08d6192c29788f7828e05141ba836d0b5921461d7817f0ba50f464288145028e008c00c88f711e206cc47c8b7501ca0b3c1e848f98046149455948f786f60dd41bf836d15f2149457248f18296051c02148c180462c42454c027003e2c7a451c14b028e011243dc02700322bda429c6e30bcd21460138ac087a30dec1ba837f06da006400f852515f22c8c034814b028a051c03583d10089213e18886f2901307340b341d9902e025c40441d583aa0dcc0ec484b885242623d6c21508aa) (ReplayFast.packedGroup 6 0x2224059809716ca1c7426544898bf6052c0a380cd101a22040278455042a1ce42b186030276137433787c90e861e1c3ec848903d618ac41c85b7012e05c2266c0b9019a02f42ce836d09990cc605e80b9019a16741b68331099b1cbc33f86b912fe19bc05c860309ba0aec0a58147019a203422a82150e7202f42b1813b06ea16941bf87e50f4a1f242db87e710ea1adc32c8703123621fc18584cd11091ae62ce836d0e5e052c0a380cd101a115410a87390ac6180c1bd814502760dd42d2837f02921a6434b88890166226404b82ad16a613445ac861d169e1af43818b5d160e246a198c14b028e033440684550e72158c301813b0c1e2254028866f066225fc34c86971112226404b84d10ed50cc626e83308cdf051c1ba85a50a7614dc4508897076719bc38143318296051c4068455042a1ce409d81138b261d6c03940bd8296051c05c80cd101a180c0a283550672044c08783350662029c44088890f1e1a6444e897f08aa132205cc145028e02e447486b9142e02f419c8335014e1e3c4c440bd828e02e444d814511d216bc1bf86b9142e18f425b894f062215242fd8149108a02f450c84dd05760ecc0a5882105ba04ec38a80a70ada1c6440188050f9229942248207140618344c447158b5e0dfc31e814b10420514474813b0f1e18244c48a03040e15ac22487a48dcf15b43a346b9829202e442280bd1432137415d83b3028e226c0a58821028a23a409d821508aa1ae408b80f1127d1ae60a48845029620840a288e90a87044c08784c8822f045c22a82150f4a0d9407983eb06ba1d1408680ba822f085408b4541842a137415d83110a82045e08b81110f3d1506188854908aa085426e82bb0f4a043c2c540bd876602e40a48845028e226c0a58821028a23a416e85ab06f604ec1ba85a50f7202f415b82ad0566247c4ed89bf12f21a6450b80a708aa15b42a087030d8212144a7867f13f2152426d87808a830524422814711360514474813b0cb219e433b8a0b129e150c26b86e6876702e40a288e905ba051c1ba85a50e6a2a9c1d9894e817b02e43dd87b90a82052442281471136052c410814511d20b742d5837b02760dd42d2837f06ca43ec35a83eb06ba1ecc82f877b13f21c5448f80bd14161ae438186c5129e16cc2e285490f1a062450b814d08aa176c03a89570052076a38ac0b90f761ee42a0814b10420b744bc871508aa285a3ddc14511d2051c19c8331014e1a644ed47b9828e02e444d814511d20dd42d28309062226fc3dc894e8e2b052442281471136051447485ab02760d9487d835d20be1ecc4fc84850d72282c2a184d70e2a1e923d9c35d0dd7136c8ac46b98cb219d44a785490de515060a588210422085448f8979142d02e616e814b028a04ec0a3883f0172032c18188190a82160c2c6858709ae134426d84dd1202240c47989090d721a5c053874f0efa29941088215118e1bac483477d8b56051415b82b3118e235c33c84848e9f16ac1bd8145100a1fdc38b867f0d82196433a87b28d2f16ac2ce837b06da1a5c26546b9828a051c193832d11b615a634c80a68a83051405c80cb02962064181883f0276051c2b488c704220adc35c80a70f76241c39c84550a820c9c46d8699121216dc49f82b7042205140a3837506fe00a4017825322b2076c3b1814d0efa1d3a2a0c2b70a811eee0a58145103204ec2d7837f0c7a18243c788fb00d6234c224881f06522a6c4ba46b9907e0adc0a5814501962064181813b0e660cb42a04569828a02e4065814b103220fc16e813b028e0dd42d286b90ad20d4c15682bb0566236c48488d712f2241c22a8699014e1c4433f869b1206159438b88030f92229c3dcc6770e051c460a2814701961a64053814b1032115418185ab06f604ec3ce86c30ff6229c48586df0b66196461e86f30fe61fd448e87c90e221eb234cc5ab0b3a0db434c89690ff515a616c85688f1f16bc1bf860b0c7915a605c80cb0d72052c0a2881905ba04ec0a383750b5e16941bf878f040e085446989070c7a1bac2fd860d0c1623cc47d80a70e76114c2b487010e32229c58747b38de6242a3c7c13b0172032c35c83030d6a1d848ac883e8dd716bc1bf85c90c811ae60a287390e6e241c4bc8908812719dc33a80928a8308441a840b9828e02e445e84b78b4a0dd420d442b8b3a0db43218968817305140a3886b0656052c407883f0b5e1b8418284b711760aec26e86eb0dbe15042d980b9041a081c10a887d110622e43058b9e81731b8436f84dd05761cd40a3814b101e0514435859d02760db453283650fd21ecc3ed835d0d7219fc39785fb11fe426c45c86510c12182c458806b0ad6014459180b914fe10aa2a0c6e10576137437586df0e6a051c0a5880f0b3a04ec2d7837f06da190445c821508aa29941b287e906ba150435c909b0cfe17ec39745418fee0b742a086f10d52192c6154541828e0dfc2d78641117216d4452814b101e115426e82bb0e6a0514435813b0bb210642a085930e2b044405d45418b56051c2d78541217222ca375c735028e052c407814510d60b742ce813b0b5e0dfc1b68c2f0e2a1cac053856d0dd616cc32088b9042a187438f46eb828a051c435856d0e6a052c407813b0f1e22e410a845514ca1e943f486eb0d751e3e0a2814710d615b439a814b101e04ec2d7837f0c7a)))) (q (q (ReplayFast.packedGroup 6 0x5140a381490996029c0498145028e217c19c8563123625c429d84cd0ddd19be05c86450cb203a42eb8145028e033c06984cb014e1b3c2b0832d0c8221c418286f1099b1fac86887170e3219fc2fd84cc8c8305240a3809284a305140a380e90c8a132c053886b065620fc32c813b05aa25cc1718677110e0acc87d90cf04a118ae0a281471172032c4834567828a051c074859d06da1cac2b380a68bff05140a388770196231a2edc6430acd176615b807501e229922b3c5ab06f61b0c05c862f099b2b6c56b8707159d132e2ce836d0c861caa25bc0e9096e286225fc0e9028a051c49044bd865a1c5a25bc145028e25da228c0e9028a051c4ed88d9019a222220dc3d907830f741ca43b387ba23e2198c62f0c250c9e21a83da8617085431442dd842a115441742b589ba1e0a14bc7070d1d06861708199803206ba08ec3ff07b102e605c80e9828a051c0748ab281ef03dc36686cb121903de22888e8817b03dc1b240b98b560dec0a581450276051c1ba85a502920b7405c80bd01a6033c419880b023a21b439c821508aa0c2c19885fb0332029c0d0832d0e021c6443887fd1002434429d830520be24743a186f30c56137432c85b30d8a21ba0ccc3310bf60c2c0a380b9017a034c0a58145019e202c08e886d08aa1ce409d83750b4a0ccc0cc87ad0fb20ecc3e44199817202f406980cf06660cc4185814702960514405811d10da115410a8739029220cc16e85ab06f604ec1ba85a506fe16cc1e0867f0e3a1c0461788710a760c142ed87a10f461f24129905f21be1bcc32c86c510de0aec2db82b506ca215442d832702be29cc42e829703310f062d98147028a052441985ab06f60dd42d286c310de0aec1e083b38a7614dc43883b310cd0f0619981470296051440584550e720524419813b09110cc61858147017202f4069814b028a033c405811d10da115410a8739029220cc16e85ab06f60dd42d283310e0621c429d83050782029c196841b09a21374434886f0d261b0220dc1450292051c41985ab02761d0c3d290d1055a0aec38b885d10de19fc3fd43c18b3a0db41a8c72f066f192c3964333828e05140a4883309a21374434869710dd0cc61858147017202f4069814b028a033c405811d10da115410a8739029220cc16e813b0cb20cc4438853b060a1bcc3fa87c909ae134426e886710d221bc33c869710b6029c15984bc86630dd42d286450e010c2e05c80bd01a6051c0a280cf0b3a0db42ae856110d2029c1988147017202f406780d3028a0dd42d2830b060a0bfc438885b0ce21c0a185c0bd0172034c0678145028e1584053855f10ca183c42c8329029220cc2ae88690d2e21bc15d85830296202c08e886d042a1ce40edc13b06a1047605c80bd019e034c0a281470b5e0dfc31e811d0ac2157c053860910c9047605c80bd01a6033c0ed811d028a051c2d7837f0c7a12dc43883050a761cd416e85ab06f604ec3e485930fea450c3798659061621bc3608adb0e3a1b7a185c1450292051c41982bb22b1076e0a28149028e20cc26d84dd10c2076c437411d817a051405c80d3019e051c2d7837f0c7a12dc43883050e6a17ec0a5880b029220cc16e813b0b0a1124229886510c20c2c30681db014e2164437832d040e0aec38f40bd81720b740a581450276051c1ba85af0b4a0dfc30180bd10be204c199811d12fe0aec1e0858508aa112447588e30c7a0c2c306841b0bf6029c467891b066e081c188871e8783051405e80b90c06051c42f811d12fe0aec26e83330a7a04ec1e080a70ac2122621585928783051405e83330172180c08e897f09ba051c42f853d02760f042c982bb0857450c8ac43c18172051405e859d06da157447383c108561a74395442b8e3a16ac2ce8651097d0f062ce836d06631a74397430b8b5e0dfc304863c823b0ccc0a280bd0172051c198830b023a15742b088e70d2e029a199c145017a051c1ba85a50e661cd405388ef08561c0a185c145017a051c42f80b90c0616ac1bd84d709a2136c47288e711be1a5c05381db12fa0f0424486c30d8a258c34d867511aa236448d830b05660ccc3eb448983b625f40a288eb0662052c409837f06da16cc2e588c5056e01d43aa83eb0ef61f640c3862b02d217ec2ff81f9119d0f060a2814b1026051c42f85af0b4a00a401883c111c1076e2d7837f03b50cc60a2814b102616bc1bf845508a623ac46f81db8b8a190208ec0b9028a051c05e885f0a7a180c09d87c90f42164c3fa877f213a450c08e88eb12f223140c4c2b722b1047605c8145028e02f442f853d0296204c30182dd0b560dec1ba85a50c36085424486590e061b1448d85b30f1a17642ed88e104a606244728331028a051c42f831103b600a408e41db86ea16bc2d2837f03b610540af83970ba106260a2814710be0dd41bf86610e92235401481db029a057c46282b7031112260a2814710be0dd42d2884f11de1c0c33b833191aa0acc8ac40bd8b4a0dd41988701017a1cea198c0bd0acd06861ba85a50e7502f605e814b028e02e4066880d0ac60b742d5837b028a04ec2d7837f0662227431e878f0c1212dc440889500d619bc48d8207009e11245938b350e6a1c743228b310d822cb44bf86ab0d5a0682198c0bd028e02e4066860305ba16ac2ce837b028a0db40a48331099a12244bf86990d2e) (ReplayFast.packedGroup 6 0x1c444d80e9028a21ac195814b101e03ec2c081170246029c0ed80730ea20ad486883c8856b045c0a38071113612fc1828735028a21ac1958149107602e42eb85ab06f604ec3a983eb20be0d9437882bb0cb21b0425b41db828a051c038886b0296203c1bf836d009a013c44181fd00e2051c0a2886b0296203c02888b1009e220c0748123014e045c079889b0172175c2fd860d0dce245c3154123828e0514038886b0296203c2ce836d03b622c4091804f1106183c19b865c824701c40a384bf01f605142c0889b060a1cd4079886b0656052441d814b101e04ec09141db828e01c425f80fb028a160444d83050e6a03cc435832b029220ec0a5880f02760144091c123111a1a6409ec4b7057625d208bc14700e2226c17280e881f7051c038889b097e0c1439a80f3028a21ac19581491076052c40780e9027603ec36580a7019622c4028856b02460ad44468699096d032e363859d06da05140a380e9097e01c444d86cb014e1cac33f872d0bf6032c348898081f7051c038889b060a1cd4079814510d60cac0a4883b01d202e42eb85ab06f604ec37a87eb0fea1fdc8688a65055a0aec159888d096e221c34c80a70ada1c5c3e4867f09ae1b9436040f3828e01c444d814510d60cac0a4883b0296203c07480b90bae16ac09d85910b12113c22a8449083218ac45885ed0bd212fc43f80cb0dea1fdc53282b7055a0aec43b888d096e171c16040cb81d216740a2814706da1b1c36580a5814e1824396407181d201c407980cb05b20292065c14b028a03a403880cb103202e40a387390e6a18ac48585e90bd623d40258031153103ce0a5814501d201c406588190b3a0db4103821511a618ac1f6814b028a03a403880cb1032085431580b9028e083412985ed11ea17ac45384bf0606175c07b878d0fea122c07d40a5828a03a403880cb060620fc09d814706ea169405285830b0e134426b84dd09b6240c48084b711e61a5c3be80a714ca1d3c36389730cea1bfa052c14501d201c4065883f0172175c0a380a5055a0aec15988db096e235c34c80a701e212fc45386df12e61e343fa87eb21a203cc2b289030d36159c388862a81e7052c0a280e900e2032c40c813b0f92115438b862b0cfe159a078c5ab06ea16943ce86770c961bfa052c0e900e20c0c0ed883e80e303a405c837b0296051409d81470b5e0dfc1b6814911d2211441080f1014a0d8424684b70e6e137418486450996029c19c856d022e285c26385b30c7e17ec0388a0309b226243218207009e192409e81230f0a11440f58169053d01c609d80e9028a23a40a588210292211424684b70e6e13741b080f1028e02e418486450996029c19c8117142e15b405285d708920144038820d12ae17ac25f85490f921fd437b4071827a1e943a680f300e10c260a48845091a12dc26e873706c203c40a58821028a23a4074813b0612285c10a84550a86045a184c14511d203a42ce814706da0c2419c8335014e26241f6c60b06a10c260a48845091a12dc26e873706c20294078814b104202e42eb813b028e16bc1bf84c70b6618fc1848a6507da1fdc4ab802f160a012c2f484bf0a921bda184c149108a123425b84dd0e6e0294078814b1042051447480e90172175c09d8147041a081c4ab8989061217b430584bf13fe029c2a486f7089e15b460a44c78e6e175c3f186bb14361fa42f58a65041a255a246c0a515a603a43dd8361014a03c40a58821029221140a288e90172175c09d81470c8a132c0538733091a285c10a811714ca161c26b87f714161bdc33a8a1a891b05140a380e90c8a132c2ed80a686c30294078814b10420524422814511d203a405c85d70276051c1b082ad05760acc22884b7137e1a64053856d098e19dc33c84bf1416152426b86f7091a1fd401780310f92255c20c84550bda285a263c149108a0aec25b82ad08a216ac26340a5829221142d58659014a0ab415d8451098e12da052c14b104202944ab820d01e2052442280e9027615042c6858709ba1d6425b848b0f760d922a0c14b104202944ab802f041a052442285410b1224fa2a0c14b1042052442280a512ae00bc078892c814b1964078814b10420524422814511d203a405c85ab06f60c2425f87350a920fb41af8211042a247c50b87c50bda12dc4ff84dd089e00c405287ef0eda044421fc76101750fb618484bf0a92052c410814511d202e42eb859d0b5e150450b85ed13fe113c01885470e9a1ec403883ed009a013c02883c31312280c306843e8a8f052c41080b9061212fc2a08a170bda27fc078876f01f515062a4873501e2052c4108149108a051447480e90172175c2d5837b0276051c2a08455096e1b143dd85b314f61f643ed891d07d629942ec82ad123e1144242869913f2029c26d856d0f810c26078814b104202e42f585ef142e27fc018854706121dbc05243098296208422a82150172175c2ce85af0e9a1ec448e874507da18a40268427078617ec21f8a0281e303a405c835906b60c3407883090622255c4df8a1b0bd6285c0a5882108aa052442280b90bae16ac03a893f07d6135c26e87d9141612dc31685b312c51a7637b844f182907ce10a845503e51a3e0a3814b101e226c07480b9041a085443e85eb0c5519c62f48970899b113c01887a10f5e0fb2049c0e90cde02e432286590bae)) (q (ReplayFast.packedGroup 6 0x3de10880f181e2044a04dc14b028e20342eb813b0b12113c44985ed0bd221fc48d8a650fee1bd2038c05101d2013c30182bb09ba02e40a58145028e204c42f853d00e2026c227845511c223ac06ac5ed04a60c34017892c80e3014402780e9017216741b68071106e0d42038c603028a051c42f853d0576137439b85d702760dd42d2842b0fee164c2808070813703a40278145028e029c065856110be14f4028860309ba1cdc05c85d70b5616741bd813b06ea16941b681490f921fd43c6891b0dfe192c32986510b16025415084c30135032e1ba85a50d8e1bfc4b840b788a61222049c455091101ce2d7837f0c1218fa038c78d12361b6437f4051809e03a405c85d70b560dec0a581450276051c0a48051019a14f40678813107a23b40398093090a1b143e288df0b6601c447584db0e7229ec3ec87b30f920ab42b0856908a1024e039804f01d201440668145019e23b429e80b90bae051c2d7837f0cb219142658641014e246c2b0897106221bdc3f590d101260d544be87190b8e17ec31f40938cb20144074804f019e03340a288ed0c82246c188853d0172175c37b87f3123a1fac86881470c8a132c05389710ac201cc0a588130b560dec04983530e2e19fc36185b30b8e01c431688ea8127196402880e9009e033c066814511da190448d83110a7a02e42eb86f70fea01cc0a28149107a16ac1bd87b311be172c0794073809e03a402880cd028a033c4768147118a01cc32284cb0c82029c4b88ada80e703a40278051019e05240a280cd0296204c10888ed0172175c2d5837b028e1b04362807100e601d4017803104a623842f7891b0d221a54349864b01ee026c0598b6480e705140a5881306f616ac36280710b66052441e8211056e1d541f587610fb218b447585c50dd6237a038c45508a623ac2e288de80a3013c07480b90bae16ac1bd814b028e03ec04986c500e2032c301880d00a201cc22a8453113a171444840738296051c40688750422035403940518296051c4068875056e051442f837b0b561b142d985d7009a043402888950222227453d87d906ba02da088c59d0b5e18bc22040d58296051c406887504220adc1bd85ab0d8a16cc3aa83eb0ec21f64316889d0b8a1bac44840cb86f616ac02780930d8a16cc065867f01d202e40a58145028e0524069880b1066044442a82b70422035443685c50c5e218456784db08a6045c3bf81870246209c039412382d205140a3837f06da01340f481ff10b1045e0a3814b028a202c229859d0b5e0fac039804d0852110443240d5828a05240a380e9009e034c419814b101602e42eb8a7b0f9e1f6486880d50666029c36784bc81ab0d740c4407181d2013c07d837b0b56024c36285b30172175c038848501aa052c0a2813b028e180c406885f113a22442b18739042a115453d84db0fb20fac3d587c900ea0ed429c8537000e0e5206ac37b0b56013c04986c50b6603a405c85d7029605140a3814901aa034c405883310da218410a845514f6136c3ec83eb0f5601d41da8115800e000a088c04f01d205140a385610aba029c34b886881f705140a3897f01a621ba065c04f0b560dec04986c080e3013c2d5837b028e01c444f80930f8901c602780e90b560dec0a2814701a621bc33787c4809f03a42d5837b0296051c038889b101e013c108821510ee18ac06584b70f8a171c079c6430d85032e05c8071009e03a40a3889b0296203c10a862b0d1e12fc106887d0bda22ac2a2844f042221dc103888306be0d8c0a2886b029220ec2eb813b06da137406580bb012a025c088888d0f921f0c3fa87c70476221a065c071009e1a3c25f81470296203c106887d017203a444d82150c5617b44558545089e0d6c1b1814510d6175c09d875f0ec2417c3d186f50ad6032c45840f1821a0454285404f828a051c038886b029220ec44d80e901f6045c086812306b20bfc44380f1096e137405d80b9028e01c407d8117009a0514435814b101e013c4418051116207f444d812305fe221c07884b701d20c0443e85eb0c56029c0ed811501e60cac2eb875d0ec6434448e81750c5a16dc2ff4123828a051c074807101f6045c026886b0296203c027888300a222c40fe80a70e66076c08a810d11360cac0a4883b0b560dec09d813d096e048c52e86b521a21d8438b80bb0cfe135c3608675116507f61bf836d0c1e07f20bac14706fe0db438b87190d0617ec446817503fd076e0a38071028a21ac08b80e9021a03ec44d832b029220ec09d83750b4a1b1c16a86ff0996029c3998251096e04f626e82bb0f3d045e07d80f3028e01c444d80e9028a21ac19581491076052c407813b06ea169408b86c705aa1bfc26580a70e66094409e411781f603cc0a3807111360514435832b0296203c2d5837b027601cc1f5811703b612dc36081230f3a19144438aa705fe0d920edc147029601c440780f300e60fac44d814510d60cac0a4883b06f604ec1b68737057613241b28095012e0bfc446888704760a8208bc147029601c440780f300e61d4486883eb11360514435832b029220ec074867f022e12dc26480970132044444688b50e2e1a8c053411781f6051c038889b028a21ac195813b0246076c1b282ff022d076e0a380e9028a1ccc55386d9014d048e0a4814700e220ec159811781e2221a07dc0f3028e) (q (ReplayFast.packedGroup 6 0xf02215c00507d910660c28274881b001c1f6c01900050fae1f3839487a3091c57642e38a0e0b8c4de4393890e0e4a00bc01700050f2625a8283014105860cf8160878312d405043b583ce17e21d2c52907b508fe1ee823f07510e6e21483ac870b0b94424436583720c1a1b1cef905be3eca1b0c42903ce43da1afc47f06b507f60fe897a86bb10a44bd419d890e09240ce435ba0fe0e6a1acc3c107ad0d5e25883aa86ab10340564353830a31b21a8c0fd01190ce625285a8866f16842a982fa866b010c59d804886670c640e9431b84da0c6c046432d81de0362188c3b118d90c360f6817c86070c6c18c830306e60c6c18c807f00850c2e00887cb1b8d0c262068107820e0122183c02305be06ba0edc3e103b50c1620782fa86070124231804286030cec036411187e6044216ec6a90f510b664ac8c5e826b0f6c4a5813485ab12540838090858305240a3808a857718d422f85d4838f073c0e3806c856f00446dd42b583ca1e22156c1e5126d094e172903684a309fc4a14217804a000a10ac24917f1084605a808e841b138c0474207885a0fcc1eb41ff875a07f620b89c507b507ce1d8896e83d3121c45641a5830a002449b800302b306940ac41db8a0a00941e640c9849203220cec0092296199c2ef815c833713c48264189804e061e004800282eb12c45bf413d87c20e541c7800116820e8c5de413b9bfe0f84702412385be416a08bc2e120b5044e004895882230ff4056410f8a5e00b207dc4b10d1503de27883dd07b103c6010862681d3008c183407b8f6a01ea06ac70907ad03461fb83d080e30b2c03840cf833a0de40cd40cd8772244a065c34d125502ee275848481730b341c240b788d210f2053c55908f5029631785ce813714d42ca8532812712d41d540758a9e1bfa039c21703ed01c627387c480a307340b1404f9c72107c710402d8b3a05140a3836d0172175c074804f005a033c0698071014e01d402885810b0a157c432807310e20c1437a87f3123a0d440a3814b028a202c2fd8609061621b2039c145028e03a403880a70db20dd42d2807280eb0dd42d286c706ae01ce26586fe80a303a401682d9028a051c0748051009e00b4067814901a620cc15d84dd0296202c39b80b90bae16ac09d85af0126026c129830100e614ec29c853710e2218c43385e900ea21b2039c7f70bae051409d81470b261bd403988708137051c0a58145101604ec04d8593089e115443185ed10d9026e0a281470149024e02880e9009e00b406781450292051c06988330576052c4058737017204ec04d82530126029629d853910e217bc431409381d2051c0a2804f005a034c09d80510e6e033c0a5880b029220cc15d809b04a601c405384dd0172175c2ce836d012621c42f5886d05ba17ec36c872c81370c041068a6481270144074804f005a033c0a28149028e034c41982bb09ba052c40587370172175c09d83050dea29943fa8215041a1f244368253089e17b4431407180a203a4027802d019e05140a4814701a620cc15d84dd0296202c39b80b90bae04ec3678561065a01c4438853b060a1bd43fa87f70f9229942278455041a218c43685ed04a501c6016832d009e014407480cf028a05240a380d310660aec0a5880b0e6e02e42eb85ab027616bc03885390a6e218c43385e90bde21b4129830100eb07cc2d985b521722182038c0b901d2013c01680cf01a601cc19685610d9e01440a28149028e20cc15d84dd0e6e0dec09d836d0e86164c86891430e2e19fc341868110ba21a403a80bb012a01c203ac1450292051c41985ab0b3a130c04a80ba80e7051c0a581451016113c22a88630bd221b2038c655054100b60288737009e03a40a581450276051c30184dd057600b43228071019a14f440984cb014e158405b804f028a051c07480b9005a191403880cd0996029c2b0814b102614f432c80510c06137439b85d7027601cc22784cd0f920f143f383a5106901ce02780e900e203340a28147017200b432284cb014e15840a588130a7a014430182bb09ba1cdc47080d5028a052c409813b012623aa038c145028e03a405c802d0c8a132c053804f10be158c0a5880d0cb2014430182bb09ba1cdc2eb813b00e201cc44e807506b6083443c85ed0bd6224c34e891a80eb051c09d8603029620340a2885f0ac601cc44e833901e2113c04d8671112501ce10a845501e101c6074802d0c8a013c27c84f50c8e305a016c05101d2013c30182bb09ba1cdc05c814b0276051c0388563019a2034039889d042a1154016887901e214ec29c891b0bde224a016c0e9009e01c4066814702962034039889d08aa085406880510c060aec26e80a5021a02ec3b1874d00ea00b400140a58296051c4068455042a1d5a039c04f01d201c4066856300a2180c26e8737017204ec07d80730b26450c30182bb09ba4562039c04f01d201c40668147014a21d40a5880d00a2180c15d873701720514227844908a6224c44a88910bda172443c8073041a029c19c80cb0135029605c80e9009e033407d814b028e20342b180510c060aec26e87370b3a051409d836d01ee113c2248893112a17a448d810f0d8e1b24052410f819a051c0a5880d0276180c2b180fb01ee113c44985e9123617b443f82110bae026c37a810f087e1fc207dc1470a7614e448d85e91125) (ReplayFast.packedGroup 6 0x2d9a04bc37506da0bd40a2814701ca1b941c485a506ea025c37f836d05ea00b427884cb17ea2dbc5fd86f7137a2fac2fb872f83660c1a265c4cb15650e261ba836d05ea00b411c8bc9022a0e2204bc37506da0bd40a2814701ca025a373c007000a42545c94097812e1b963728ae509f62dba372c14b028e1b940228b0a8dcb052c0a383850366012c5544389979213ec577409786ea0db417a802d0472025c08a8bc8812f00b427886f7012e2dbc5c283890dc21b521c4c02d0472415c39785f716f5025e37b802d09e20e245fd86e5012e13e436a46e580521b9a1c4c6f700520dd41bf87350dca1bdc01684f10296051c2fb86e10daa1cdc0db83888e6f42545d3473580520dd41bf81d70e5e0c1c0db909517351cbe1f381bf12a9025e160814502922fac0df82371192025c42046f785be0b845c2435f86be11ca0cdc19b01cd0b0608782c115c6043c0a5814709f623c43978b468b8b00140db815c8583043c39a810f0dee2ce416082430b7617145a146f7821e0b0437b82cf0e6e29645a14737821e1bd411c85bb0e6e2cf238ac145028e1c540734735967a001416082430e6a057239bc145028e03941678718802b001400a4735821e06dc59e47338a4a1bd2397c74b0a59036e0878b6f163a036c5a3471f830a055a38cc1b7035d043e006810f0caa043c0a485ab0b3a051438c826f0c9e246238cc71900222ada38cc9e5155d1c5629285290e1905060a3814902820232087c10f157113ee47884fb11451bbe3a585238a5a23c223bc37506da148c01685ad05e5108e23b80b2821f1c540878145028e0524377826f08460b0238bc52d00951bbe37780b28e2b08b41ba836d005a1bd417946d9828e052424b808c853f0fdc1ce410f853e05140a3810f01ca0b3c36c8234853f08b42d5859d028a052414f8918821f08b4325810e853f0dec1b68011053d1c4627880e6867316ac2d283388e1b23dc087c59d021d1c261f283cc8e07079c30346eb831e05f2296cac10a5a05140a380e5059e1bf2296c6eb0b3a169429886510a591bf60d9882c8def05140a380e48dd71bd401686eb06ea0db436446f5828a051c07345318b3a0dd42d2836d0a611bce167882c8de30a0c4a445ad828a051c1ba836d061e16b2298c2f90a6200b2375c6eb06fe0dd445181d08ddf11dc04646eb8d960dfc1ba81d303a2102c55e46e9845e05ca36cc24305811b2e1ee84fb0d9640cc55446cb8d9613ec1c3837506fe075c2f686e703a21b642d5837b0b9e1b0432686ce8dcf0dfc1ba86e583a21f8436cc15f05811b262dd82f289f713ec36c8147029216ec04684790d911b661c386cf8b56051c2d281490582023413584a48d970ec456444fb89f60dd41bf81d307fe2b02364c5ab0b3a05141ba85af06da00b410782f289f706cc1ee84fb078622a40d782cf170e00b227dc1b30296051435e806b03ba13ea35ec41710991aee060849d01191ae624d849f01591ade10f819e84ab063412a81648c03059430081668d6b13ac3fd46ad8c8e1bf2355c22501011a8e17282e11d7d1a8618e86fe8437086c30b4695863e074201ec03d0d291a7610f8ebc820f23c40568111020d0c0615e83008c6718cc2cd45578116023c2ab81088d371a6c7678ec50a063b0a34dd0cb0a12141c7a044d989b23e6476b85091f19136626c85070a063b5226cc4d91dbd1a662f68b9e851b0a3412b82408d2f3e2c3718f848d2b156c0844693831e059222ec04508ba018417d468f8c5e1a0e2fa85f10aab0c842aa86fe8d03006c33bc3e3079919d623285f08ce30cfc17a466f8a061b4232ec2f5067e039a09bc16d07ea04dc1ed4641873e0e7426f86a08c7b09844ce462d859e177a315c5610b1518a603280ec8c4f252c2ad84148c3f03f419a460f800e1ba2306c70d0741182e16780ec8c070b1413645ff80b613c42fcc2cf14c5084604f8211046517be07e808a8bbf14a43c945db884225ea2a0c27f0a8117662328b9e8b8b0b7c11a45b78ac225622c4c27f096211d42c489148423090c10845b5a146167c08445a9883e0ea229ec53d0a85164637c85f68b1b18bc2e645438752150c0b7458b84fe000c11b81a902e5162606980a08b0f1a9c2e94585895e0eac1c584708b0719a42f9458183ca15b652c856b8fda05922b4c16502ce063441145678e661cd436945658ba6089c31e4563886a0bf22b0c4b108e20e2c1ab455f896240e22aec505004a14de23985370799153e0e690948a93089403f425f84be20222a3c2e519c9151631785d08a8705fc73d45418846202229ec61b0c0914ee14089e48a730f8c6bc4537871a000a29ac0191a6514ce2a785f08a17079c0d8450185c240f227cc6e10bed13d63668c1e85ef140c83b410f86da16941ba82f7021d1376010861e89b314147c844d78b36059a268c2e5211d1336121815c8997001c00b44c98036355a081c10305f5131e0f28bdc87ab0444056851507a912fe3ea8170897b09fc5a544b788ce0112259c2df07690d562028354891b14a408e448b86d6074a244c1e3126d121629483d888f70b7c81b44698d5212cc3d44455801216c214bc283052d0f1e258800312f60f1c23a44538b2e04e2228c4b114fd113e2108284827b009c1f083cd177a11b409e41a7834e08d2224c3571d4110fe2438904887b0f8455543c1821a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d56635875518b91d5e132826b0022003c8548c5d18d603f43aac5b718bd1d4e3238c728e9f19543238ce10e9e1d46170873a8e9f1944692474d850608ca3a3c00700221d1c3a68c530762310c049864d18b11d3600386930bba09740d98c4b0e92194462d47498002254a3a3c007188631440ba8c530d2609ac07d8c56851f0634147817c8e8b0f845a64743885243da39dc00115fd1ce64cc83ff039a1d0421a87bf0be91cde01981190e67064c0b147178842008438ac84307411c462d390d482db0c4c0b6470d8ae2115c01a470b8e5215cc2bc847c8def13ac36046f586ce0dcc0fb46ef87ce06fc2f34137892e0f6409b839e8dcf12c449d46e58afa27da09bc397026e11f236cc99907fe117210cc2cf05be0b8464e85df1a1d065e10c819706d207da367c1b703591b360f290448d970b240cf46c9873a0e7c22b81768d73023c15e831a8d5f0ec464f431b8636023a293c0e70a4e03aa342c6e10cc919061b9837904d918861f08fa48c1b0f841dd428b87520a2c1c8460185c2046a2ddc079008916be76e808c89c7138c046445d81fa11722d6c92507f2105c47c45ab8f6e0e822d2c3e510a514b6006852c86970d2c395459d89260e822c8c5f112a217d22b4c5730a55089e11385c90d5d086e114821a8a630ee41cf4301860235540df8ec68a5b0b3427790a28a4f0cfc09c45238aa6117c01a402f88c600ba079c2230bda075c34281d48177172c07980ba8a270c4c19e803289f708d423986610da9132e3178610812f120c4ad8097053d130e247803488ef06fc558844b8d9a06ba21cc459077d10561eb8411812e0f621eac3f901590e0e0f2903c86ff123c276839e86fb001c623437b89d6116401a4375876233521b6ccd50762336a1aac2df1d9d0ce628983d8862f06dc6bc4301836e06e46ad42f381ce0c5c17a42c1804e00646b942a588ae0a861db839c84730dc41618556842f3c0c1708ee283b300840e3c4210cb5005e00b864082ef005c35c4135802e04d20b6c017060104de00b81368297005c3004149802e15a20a3c01706a9051600b83d48223005c0884141802e071a08cc0171045043e00b8824820f005c0b640db802e183206cc0170c41035600b870a815b005c06a403b802e00ea04cc01702ed025e00b811880db005c8914035802e02b2019c01700d900c60108002805f00fc4b0401d82c60e742f685d0802f007411c86f5002e051c0a580310e9600ba018c523005f0074011802e8057107c4a0401d8006005c0a3814b0dde00c400e8aa9002e0b0408785ab0b3a0dec0a58145028e0db40a486d90b7600cc15084c3006a025c04c84390056201a019c5bb002e1b6401940978296051c445802b103900d6160814b028a051c0a4809d089600ac0ec401d802e2aa436c801d158900ce325870c803b0b0408785ab0b3a12c4260801c80632ad40028aa8805b11fc3e5401d829605140a38817005621a200bc02d002e007436585ab0b3a16bc2d28031020e1052018c02d002e0ffc00e8031000e2aa2018c01d002e0f74018402f80322b92016c017003a16942d784fb0821007600b85af0b4a00cc0178003003a13c4016837506da025c57986e50069025e00b83ff1222025c2dd8bc8812f0074278802d06ea0db411680358e2a0bca017c023005e2dba019c523082100be388801d802e007457988f10a5a0ffc5f581b302822f941ee81470292023424c8bf510a62fec23b85bb1221007600e81410ca22f9200ec5a50b5e005c014841102822f9439984cb0a62036a00bc0170e72025c0198485005e0dd41bf836d00520074278802d0d92074200ec017003a2f2400b8035012e00cc2428b6f05be036a00ec017006a2c7404b8033090a2dbc00e8736806b005c0198097006a0b02017c017012e00cc2428b6f058200bc0868b1d006b1f4c3c5837d082e25ec5f240338066005c0a581470a5a012c57986e517be00d410b8b6e805f005c0a58147009600bc5794035812e00cc0a28147225500ce29680170d9e2bcc5e48bdf029605140a3837506da00cc01a8b6f05e60b7c1c182a4806b005c5ef86cf15e600cc00d803517ea1b9c0014035812e196419c8527164200b2019c017012e06fc5f58591006616b419c403380362f241ba836d16de0bcc16f802d09e20f3401a80d8802f005c003803315521b3e0a581470e2d00ce00b80070296051c37b809708ee005c003800911461b3c5734017812e00cc24282c106f60dd41bf836d002e0f641be84f112662dda00bc017012e00cc451848512b22b92019c14b028e14b4025887b000500c60a381490f7a0e52017c031029605140a3803310c600bc40a4033829605140a380350066202a1c4c5030799025e1c480970e73228c57940978712025c00c87378dca000a39ac5030e2500c60a58145028e232c42b803110211b9600286e48a6300640a58145001e2eb40d881dd03ca01ac21a8bf0871310341c48097028a051c39a85b109f62b7c2988737036208e401180e715c91cde0a5814503ba01ac21a800f160207945754531829605142988af710f61bd427881b103ba421c03547358296051c37bc009008a1bda388c145028e1c4237bc5bb15cd1b962dd8b928713025c1678145028e039445185bb0712132c00486e507da2b92372c2e508562c2a265cb6f05ca2fea1c4cba705ca) (ReplayFast.packedGroup 6 0x3efc3718fb88e031ff424b854d0ae24432261c5530985123e2a687f6863b123c3d140a7814e1c0418e816690030c640eb47ff86fe16ba3fec49708f91fee1dc86c88fef154c23e47f58f0e368c0db8f508f0f06fc3c346af843e2512249c03509262c6a355c1b912d90cb6196809084f30fd435740b787f60f5a040c0810d5602dc1bc82788fe70fdc3a889988fe32e744b744f38a0611cc281847f09e51fbe21483a88daf0b9436b47eb800e310a387c00918f51b5e28386d68d3f1a7c38747e9800e31020acc15902dd1f9e24383c08adf15cc2b746ef8dc61bba3d1c5190f450fee1fd83f100691cae395821c86c70d8c17282e11dc11cae1a5872b0c2a0dac5e047e5989a001465747e3803e008c6e647338e6600ca3eed10903ae088c30a418b8316063401947d987c2179a3ebc357173a1f2a0aac15504691f3e0b1874983661d223e4c1b902ad1f1e257893a8f8b125c38b41a78012000c0d390508f8714a4076407d807e01f23e0c2c500751efe1708e048f7b3914210900e8d7b0bf435e829c8f770ffc3e945698dfa010a065c0cb01ca03b42a885688f73252c1ec83fb00691ed621980348f670b941da465f8cbe1a323d8c3f90fa51ebe21880348f5b009c00f8dfe8f57001462547a989e20c9a3d2c08704c642941cf45658aca17323d1c50f00691e8631b85ce8f3f34d40db8de28a270dac28945a38b46059a3cec025127912a601384a88d9f006c36740b981721c322e3c525026d01c62e380708733007c1cc437d80120df2386c54d0e19148e27285228f1f119c2a4476b80360e222bcc76b036e06e469c45778aee15e430c44df8aee15e4308420d89be0832271c4df09c51e366a8827f1b151e2e21a83a48f13388c70a83e31a711e1e0dc8d668f0b19048544783837234423c0c0090b151dfe00d87968efb0cf401d463f844618fa3bdccaf19d60614661470388521c0a3b7c51b00691446288849508f91db607f82e901c91dae69681bf1bcd1d8e1fb9103053d1d761fb848301a21d4234cc4610d311d6e00f81e711991d461d0839d08b205da11fc3b1047e3e923a7c26b01210e0620480350702139c298456f8b3215ba3a3c02f0d561d16233839c8df3147c49246c381fa010a335c01f09510ef622f84eb07790b3637c85f281df00e41ca80ef126102e62cb859f135101c6038866b0c860b32038c0b900e2023a2b7c43104390b3604784ef059a1b0a083cf1307623c6200bc1070ade100c00b473b80360f32357c3ef006916de371874e8ac30e7c22f841287d70da41b8825705e90f0600383ea851f11fc23e40b588ba0f5a04acebd215101ee004807b012a004463d80b5195a090c147874d19790a3e326828e8717194465f428f801201ec65980110ac231ea10cca7302f904ce181826c816b0044004807b016a035e3278cbc816b01ec0048c7b012a098465d80b5018f195465940b5896a1a2a04ac00900f6004463d80950ac232ca04ac65500f6002404a8c93195a00440078c7b18c216dc65980b50c9a32f205ac28307810256004807b195a0df407e808b016a02540088c7b0c9a32f425a8283013d0256004807b06fa267423f8cb300221f2c63d407b812a031c07d807a818f004404a807b090e1d1c0078c5d018e321c34985dd216209740d981c3023231fc39d830718f1031e1d883df19060ec40638472813b42c43ad4095812a035c04e8655021b004463f40d7812a035c00886510ea2324206bc095013b00446424095812a1d1c000810d043204cc1c5800f0ca231dc1708949036209bc14181dd18ea06bc11a828f0dd606cc12190a918da1d740778b7f18be027406b438b801e31aa10cc6550d5d04ce0078c64821b01ec3a382190e8a19543b18243021a04cc66b8651023a339466e86e30cce11fc1c586a18f3211f2099c6a10266336a350c4210e8e00042ee81cd16823372086c7470e8a19543b1809505ae01ec00084f1021a421466b410d8cb21944350810c8267108484c410d99ca013404a85190a4a04cc64b8055021a0b9447783b50dc6337c39c8cdc8ec71d1432a869319b62dfc25a864d19c51d3e08688ee8e8b1d8c3a7869300021dac3b683b101261d143268d008edb00043a28cf88ed719443b58d1912920a0c3268d168ed70ec404983a9082e27dc32680e9194d1d8e3a786930e8e202468883b10126193468e474f8ca21d3c121864d115e34642ef8d268ec30ffc2fb475d81fa0cd43abc18b02c51d3e13187470bba06cc0e181190e921cec183865119511cee13180fd0a261bac397c33b068a0392289c5130692039210cc7470d5e33643978243009a1d1c10c8d07039a01440c5833501fa03a464e421980021d1467b821904691cbe3578cd900022024683874519ee086439d46af84ba193c3498d0d1a0a177e25a8b7e80f71d1c3a7807b212a09ac13285df00223214357864919b11abe04a872f193a03f485445df80f609ac349874704ca004485480fd0c92177c357896f0c86338a357c6af01d231e2357c4b10b6e2dfc64f45df87621abc2db8c8680f701ec3498d150e9e342c0ba8011191901ee3a78d0b0eae01343a3800104c609746708011191a16dc65280fd02ea34542ee807b0366070c022874907ba349404c87930bbe13c41e68cfe8eaf1d3c3ab800f18e51d6e0a4875984d200ca3abc7570e8d)) (q (ReplayFast.packedGroup 6 0x1a2c42e40a18b121a8c2c480a0819f191465240a18b62317a033c067019e0c04242878b0a520bc421783f7001a08ac63d84b104fe0284085860b046d08ae6b08f2f03ca08aa2fcc1bf0d9910be217837d86fa1f92217c067019e0c0424282f1085e0fb46b1862b001a350a217c3dd1ac23c94003864511ba3cc2180c58900ce324a0eac6a70d49033e03380cf1a5a078c3298d610fbe192c6b540cf80ce318406783a5082e14a40ea422b8f9a3cb20eac0190185033e2c480671b9a033c3ae830112d9033e03380cf1a5a358c00f837d0005033e00c8003000e1f92061c1e3036217e4449406782d22044314887b074a12143c5852905e210cc21783f703aa09e40bb853100ce019403080cf0c7603b411582cf0132030c0478243085608d4625489584fe162c0a9c23302a605c2314c87b090a18a42158c4c8c530f7431486452296121c62b46298032061a178c529074a0bc4314487b8b1210ac622485d994e190c6524811885622542428653112e0fdc408864b10ba21ea408cd2f102225b244bc42b112e000c00f8c40912f00243f248958856162469586531ab2192c29d8d5c9127007c0f1805a91130064695458991121d44449858918f5224e00688890ea2256463082df000242321adc49b06b5224600681fd1cbd223619384f1126507f625881fc83ff12bc0ff488b801a398a1acc43506b1222632987511959221e4128f2c910b105c4bd48838ca6336219cc33907ae0f6c28e8110867310cc3da8111067122060dc896d18d51d463a8878d804621f2196c47f08da0cb23a8c8810f1a0fe420e83d90a3a1d42440c95910ff00243298cd490e30fdc4ad848306bf13c420b835e90cb338c3218ce08f1b219443886530c96003443f8d8b0f1a412243fc95920d21eaa43ec2df10ed21ee3f88d3e90cb194c432864b10e234bc8348d3e90e300144ac48658c96194c4058c4b0a76316242ec53b0d5636ba0a8c15120dd214671584191a6913060a8896c841b08342604359890e0d6241fc1b9030a269a208c82b07f2104420e47159f82122470047138e0a230a351c0091931071e01084210d450316170887681371c4c062809b1936009c0078ca9038e317a04dc86501351c4e325809a8d47128c38a469b804e078204dcc9b10e21a8c04d8ecd1dda3c3c262c2e1004e21da04dc83f10e21a8c64d8851018a21ec235809b0d36131443e8055095e1c4c409885c8e270b842818a0e8d3711ac34d87131c9921f672784b51476003c6e7487b90e2326c351883f10a221ec43e8517092e0e841d783dd004e0f3427887990ff921f678186f11ca521ee7718e4f10f312d441a483f80220312409c83f0ce51a8e43880c519361a8c43c8f0f004e196c007881290f3326c2578baf19511a8e35186551e011a8e64d80c50caa004472984b514761a8a438c85110e21fc46534871818a194c3288ec51e023b8c3228eff040a21c243bc00302aa06ba43ac07b000521c60088e5290d7177c7274869882e0ebc41348678486090242ecf0d040a3962351c00f1ba5078620f865a818b3254433846b018a326c43581e10136324c3518c9e83c3192c0f046a3830a01540678ca90a06247c1708c968237102c1d040c58d46219c4358c9b03c221443258643004e217406285030712325c170905b02363c12062cf071dde0314786485d9936009c654885d05c2416c434865b082e23f417e485d804e32a442e8ee907120f74437c68f07411a8e433886b19360784428864b08d61a6c75f864b1d9e1a8c43784fb1d9521be82683dd111d21b620f8ad890d7193c0f0486999360e0c784486783c221963268c9c871b009c1c48003071a1b72431c8c10f2d14f620f853c8e3b1c7431784cb10c30cc420b81dd0a8503161248233018a05ac254485d883e079429e41e1992a0784653458d89622eba286c38916c61b7210ac39f0b1a151424d850c83c321443f8885103c2217443082151936325c65287c5040a317c0068c7890c3191c64e485d8caa327242dc02710b641320f0c85d10a2326c76788610a06009c0f083cc90c33b1464d8851092e145c1d083af07ba0eec0498ba31b99085677f82151dc52176653885d0c8a194c4308215194921867758215192d217e00d800290bb214476686510fe23b12428c8511931216e0dc844b8896179a398c2fd0e620cc242cc4af175d215e170882c90a321446494855882e209a428c1891935213e0bf83af0a89135e08784d69093090c457476584d6425425187648d6b151435a80a4908b214c37183dd1bed210e3918330908311fc45647f18fe222b241fc3af12dd20ce3538832907b0dc4854483b84861d3241cc4b50506125c10848378dd61df42ee483587560ebc28b4833875621440b8458782fe161c346482f831e422a413c58d09961a9c549482583c61f32411c3dd0f2d20861d78092809f013c21484212011207e140827f1d4d207601383889033107c48742f385e603b240bc36b06e60bd2394c31305e918263048728902b06dc36648139bb2108477d4811837206dc6c2480f8a061424771469f8af61a7a406c80d05c20b7c783480d9fae0b94773480b836e25b2403c8af1f4d1ebe682818519650f4e1e9842d885a1eba2fac45b090501d6835895b00ea17d23dac42f0f690c862fa85f100eb0c8403a480387ae0f6421687a28fef) (ReplayFast.packedGroup 6 0x10a40f3897b10c90876214896a820f128c83c40c7917232c4656821d018e1a24083896f0c9e3c82344c64f0a1f1fc4790421d818e0874327850f196a07cc657450f91c63d7a10ec21d00ce143c257896f075a0ebc20b8673053e107463087d3001a07f41ee86891885143e327850e8d1339bc73585871ccd143e6f6800d03fa39b210ec21d0c9e1fc47af421da1262794327821c89873dc41728ecc843b013404b8cbd095e25bc8309089075e105c344839d0e0a0fbc10e40c7818e3c4479484c31e563c941d888a30515130e4738ddd064e1f4c3d885250a1e14641f7827909861ffa473c0671e6a171c2688ebe917322e465848e1801a398245cccab11c232b445c8cb491cb37941ae8e64917322e465c48e3995e0ec44b78cbc9173019c65f864f0c9232f465d84af11712386659865519591ed624b9078816f1ed405b448389061d8c21c829e8bff06cc4b644dd9bde1c1c6f6440980ce094c65f41038812040a0a9c15319e5109e01384dd084e079c2ff83b491bf0314687415382a6000a44ac26b1129236e0f1856c91b3001c22348d7897a370a46ac009000e357a29ccba90a710a1e1d7828691a706e41c24587837e214a143c2870b0e37e2467c2e105be3962465c2fd0696132a464c1bf20dd231e0138023193516462c8858f0be5231601380191b39230e46186071fe243dc7fb48c39fe643dc7fc48c184c600ca45ec007189d22ee03d85b091731aa454648b59e7e001c6b648b38de23d2a458c6f70b9d22ae1128334913f227c66a48a99e2600146b848a79b2a0b746c948a58502330a451ccd5001232b2450cbb719551fa63f48c668fbf1f7c630460b8c1631823f5c7eb1901227e0038c4a913b33d40038c5a913733cc0038c5891333e240038d7c8503001c03d8c4882a70a040a9489785c2417235bc1650d6e059a44ac0910d3b059434e81669127098c0b247d98dc61f62441c75902cd21ee0c9861e8573167c15c47af829a1eba10ac673042901d61fb80748a270da42894239859208e22acc00110f5029e2ac80a68c130fdc2fb459d8af61822165c3f50b3904fe2768a5480af053402b40ef800e03ba05dc2cb017502f609f80bc8703100c1c042b982020ae2182c599060921fe02b8cb290cb43dc733434984ce42920d1c4191f81018e0068c8480af21941a481a3069221940318057001a084464341a3830a00040d14349888e0d2443ec00310f706140ac486590ca018c3298cdb030a37e43258ce290cb015c32987c090bb003474047e5801a3a0a346c00d1d3d0d26031806719f1084613f815280c7194402b806700c60844013800d06923214221c27f08850d261a4827f02a60f1a1a4c68d0c96323a108c00d069100b601682108693225464142a7801a320a031c063110506763b8815180ba1b0a031c0630ca6192c069c7f119c5018e069805700ce067400482a719d2339c00487e501fa00040a8885d10ee33bc1ee82cf15c201143b88a4f0692088403182fd0665217643b8a8b07990a9e43f819d80ae034c03382a703391e060068e94854f0a9c0c48781190604940018019034e313c124877119fe0b3c82e86431a010a9e2238ce6833b111c0ce41238a4204b407340d381a6019c04d86510ca6336409182a6906700246744811801a3a723e0c00d18fd1d460068c8a81a7019c04d80d309821d423c5c00102a11d46033809b00ae194c66b800d08a231fa314c4af09623a62173c00919cd05460a88e7681a7019c4ac809a80af015c173875100021e2c63683530345015e03380d301361d443c587c10fbe03f4634862918de015c3f9c64b18e918a61bb840b0c51068e43b816f02e208bc0d1871e8fbf002463347c18f16182c3a8478b8ea210be0f1842e8ea316c403386b5888e31a2346c4af050220cc346463b86a609d4620462d88160ddc07e8629876e0bea1a4c7930ee2293c278834908e61f04227c47f06a10b9e3298c6500ce034c04d844f0ca6335c3d581e3148a13c4173460b800a31022c4c99d0bde102c4af4543884218bc0f18542889f111c03385b10ca637fa1a1c3430d69034e32880d3089e31aa260c00110f9113e0698959001200040338c6918ce14141accb6d0799034e1ac895900ce33dc52281e30842000402d80d3036110be260816e86b3113c033819d0a76192c680419d80ce194c66b40c3800a310c0648c5680cf194403340a1877220aa033c0671966019c050819d01860d64242800d07f21944674878119090d66061865101421e2c03382f198a22054684419d8142019c061865105e23362061c6510ea2019c64e40a18ca2019c63580670ea2028422a8ef1012e1aac77e40a1874a14a420b801f0185019e03380a1090a0fe40ce83590f160bc4006842f1e4a3cec1288e5e885f32b43158c7a85cf007c17381b086b3019c050819d18c218b4847419d80ce028424283f9074a105c0ce800d06b20d6e4bd8c8086b30034178878b091a0d643158c89191606e40f281a702e608bc0d5435999be31fc15a80fb10c9067624283f9091a067463386ab19d90676329822b08aa31bc0ce83018c8a31ca115c009019f16c463240a18142162464940a180ce02841fc841d082e033c1ad8338819f019c05083f907b214742c487f318be1aac65040a18b12028464c8009001a31e4258822b19460d64067422b856a))) (q (q (ReplayFast.packedGroup 6 0x43466c8497023633740dc865100dd04362ed810c91ef0fe447b905519b101be0378ce491ef004447ac1fd18fd23ce16c88ef92b216c46e7488580223a02351c6830d1e17e62fa83be85b317e416c800500021a8c04d88ef188a22140628ca8910b194420e8885193917e626082d8820f041c2fc8c5491e30fdc82a42d98b620b62477c01118f123b607e852501d60cfe073833f0d11180e1a8860313390d262518673133a0d241a848eba1520da434448e983a6187a473c7850c3e23960e9833310791e161bc878491c70b844f148c989da0efa29ac0270a690cb6418832d12750f4e239849f09e20f4a233c377081603f4022846705f522fe4ce84e90bdd22e61fb84848c4f14a4242862701d508166808cff040a320a458c529074a039c2be852690d700240028d968d3f184c34f86149047049407247e38fc63b82249c0cd09251f8e4358ee48f9b001462747b3800a31423cdc8c7035d1e560dc85e68c7f00cc04c863e8ed706dc6d5465f895e22b432f82328c7f03fc07546098c1218fc83547198816223a1acc02506b11c0e67b802b1a111b5e17086648d7f0f8c3b546b3825a14aa344c2f5062620f2332c0190e31181e45885d08bc709e41eb45ad9f823e947d4453d876233e2058c0ed0162039a0ccc027033114766b281bf1e89143e49c8f1a852f12d414b450b8a4a27dc376894b0882165437285c70d6512ce43f8f168813167c2cb852a83ab07543324031806232e206bc95d197d028616782e50366067464940318062195420480310142194465f864d0966035c38186f11bb912ce73687031b75102601886550062194465f8cad00620284170800f0812193473682511e4110268808c7a81af3ccc3ad8dec8143028432a8030814300c4008800d0ca2193405080d7197d0d7629280fd0972039c37281110dd9035e170875b1bb641746f640a19e6a37743818f32806332e406b80310a1e32ca018c0d7014200341ae807b006231821aec41f1956079484c853d196902860508cae81af035c2598cb119660d740078c93081232aa259c0d7014232c40068cb30966142c64980111956019c65f850720ee192465d450b8fc632b46308c9305be142a259cddf1d8212cc792851d00ce004478940d7996216b406b8cb306bb31ec1ae8c6081af178c0078c7b19560ad406b45e3801e32b4655825118f516b62d68653014200342f1851d002232cc6558c61003e192465d9077151640d228ecf3f1bbe10a40f3864f0a39178e2f18429075a32cc25780d68bc70df41f68d2c8b5b003400888b9197e31843ad8cac8a3b181c79e40a1814232e2287c55f18f511764bd8e6c88b3009404d43b3892e208c1d0433992ba3d32099c647092e26741a882c502650286050821d883e0872050c0a1196108761d9881a833300646b241458fe23d2a050ccb90eba32dc0508107028a1174050864508b1028665b868908ba05140cc821d0c96143c05083390821143e659850f0852079c83087cd1ad5087622c882b075e0edc28e87ef001e0fe410e8def05f60b8c07e8dcc8a3b20ac1d78f5506ae0044735445988b2143e0078c6088b31d6c0f3850e843b3d643ad8de283331a2422e8145033208741fc841d07b213c428e800f088232cc22c8a8308e508760cc800f043a37946b48361837e0e6210ec61d043a15e42f2830707ba12146e641998332178c007836105c226f427885ac8333003c1b082e10eb634b42bc81988bc7003c2f1468988ba0514328800f0d7e1a247b3875b1bcd1afe28b80cd076e1e8c09b46898ca2178c1b082e1137a13c409b43619ec20d846f745e39ede1d6c6f54565803206fc4a944dd8d7e159222ec45d195911ee37185e2828b117426e847b028a19cc32383af1e2e0eac25786431e4117e61fb888e8a1f1f346b6447b88ba11ec26ecf1d0dae3cba23dc45d028a3c4478f868908f63c8c328864b0a1e3c5a23dc2e10dc61d6c3698ddb0e0e00347908e5b0c9a1f5c78b41458eba079403384dd08ba05142fc8f6708f61f3476784331ad917e626e845d028a079412885f90f2a22fc726479585c200343f190348df3145c06683b7059600d43d184bb0ff917e622e84dd028a094421985f91192350a2fcc00d0eb617e20a2cf2d00ce3cd40f282530f9a3afc6b080a110560ebc1db87ef0752377420b814489bb0f0c06384dd1e3a1b5e0338f6b05c224548478e69001a37a226ec4dd19551a263ae8f1a89bb019c65f83c3018e09443ad879488bb193c22e44c384b642a222ec65508ba1924344800f0ca61e6c37c84c310ca37346f784dd0dad1e6e7a98ec51bc61ecc7ac468988ba195434486490f3622e60338caa8f371fc4261cecd1ee23db42618507137a1d747b246899ea63c5c7628f5700ce3d643d982b50f35117632a865308ba003c008868911ca1fc46f6835d1cd91a267a98f5911723d5a22ec6890866194c3ae865511c61174472c7f11ed111763f8845c9193006472d88c91ccd17e66ed8d2d0af21b3222ecf210bf23d92219c3f9014220ac3ff845d076e051621981448bf317e46b548e39ea63c5c7ac8f57056a398c00688b98e06378a344c22d07861a2406346f99d923da43e38f6a886710cc37c46898caa1a22432c42920c11a26007875d00221a247a788e51eb91a26659868919711ffe1fc80fd0e961d1417d468998c2) (ReplayFast.packedGroup 6 0x7664ae8f58819f005c02d80cf06723c8c0ec8f14819f005c02d80d7019e0a246af40cf9e460b8401880cf0a1d0a261fc841d06be0f6206bc0d7002d082e3f680a4802f0f1c02d80170cfe0d0c1bd864f1e223c945c78b8d1e623cd40f1801f02de06c44b682d305b6082c07d89e505560a221a1c01700b60fd41a183fb0822193c6b088871e210fee3278f3503b23c9a1a1c0310c9e0d0a1fac017078e0dee3278f2886870d0c06380751e4d0d0e0ec8f34802f0f1c00b8cb303fe32f215bc4310c5e02942a284eb06f60fec29987b884ef15cc26540f582de213c1454017802e016c1e38343095603d415b827681eb03d40188f171e723d042108543213214ba15bc4af161a1a2c79b42779e723d043068f5081eb00c443482b6802f016c01883c7002e3c8c78b8f1f1e422c342c78f15082201d46af8f1b037e15ba00bc05b00620f1c00b83c3018e104403a80f50fe23d944128d6a836b0fbc1fa81ad82ee14c401a40f59ea21e1c4b64017878e06b41a184ab0a7612bc5868b951e9a3c9c7a2801f03c61b8c0d889e512de25b43e382cf05a60b6c1378277075e14740df81b50136090407a839d073e1e4c07e80170cf622da0d6c3c7035a0d0e7ab8f4b03b23dc20d6c03100b60f1c29d858f068618bc00f81e3035a423c0d982cf0b36090432b44ab89563d222c7cb0d018d14ee0788f408a5f2c347a744ab961a3d5203ac62f00e90ce60788338850f12d41438092878f016c32686510caa32ac0378cac873714ec7a5406f803e078c29d88cd1ee1016e037839b0c9e016a1cdc65500dd0ade586896f1e6e0ec47a1405b80b60e6c6f183c71bc2163c6f7858d056d0f1e02d839b1bc6016c0fe82b687370e6c02d8cb287370e6c02d8cbc8737016c0ff8b0d19610cae71488d31c45047e30e847a80b701bc32a805a8227024c2fa405b8a5e31ac037864f078e01bc22a811f0d6a044c25788ad08fe1a2c02d8186823f002407d87cb030e256423f805b8032317c620863d18e501660f38429003e0e6c30284ab00b2016c3358a7b0656047a2c7c65300dd14be22a83c780de14bc30483c71c22193c351858f1fd91a8e0088e948b1f2c547ef43c78c1214bc2c78e0f0fbe00441e38dbe8d2b25ec6df458f8b1e182429785b105ce2c3467946098a5e182470888330b611826037864f0c11197e0fe8c808c1314bc0ff8cf28a5f14bc3048c6b0cbe03c467b465f8c1210443d9460980de18243f8864f18e91826037864f0c1201bc32987f11a020764693460983fe07f447945e3859e278a297c52f0bc517d60088dc28bc716c463545ab9d623ab40158e9c8b1f193c037456f895e24bc429455187b60f5c2b783ef0e5514be2d8801109871f5c62e445d8b62111c713411f8eea047a09cc57502710f4e2ba852a83a31a540e8837109850d0e1a18730863b0b3c1204205a0d617d4304406f80de32b4037820518c10a1684c8f5e840b01bc10285b100f632ba102c011063a0a14102806f0c9a03c47a688b31cc10c76102806f00620f4c1fc8207083a0f6418e85aa87a708142e38205092e0b2c2d78497026e16ac1bf85190bc50a16328820580de32cc008806f050a11741e985b10002081421085db0cb639ba102c06f1e9a3984373809b01fa0814473445d850a0f4c037803107f2081c20e83d905f610c42a887ff0a5d0a16142806f19650a1600883d300de0a14205864b074206f423f87cb1cd90a16037864507a616c422e864b0b1e10840008285079e026c27880fd0f261e1417588e88b1f3d247a58e610506197a22ec06f083a105c00890610c9611721e9c06f19660f4c2c78cb103b232fa2c7c06f0062163c1fb829f0ec6223c35183a08b1f01bc2c7806f197e159465b43d387a601bc658860b8c962c3465e458f802207f46a143d380de00440fe8c7a819f1d8c067435b87da35fa099ce8f03e63a1a086c17501f63f3a083c0231111033e1fb83a108fe0f4a037c06f019e041c632860b0fbe00441a4820518e6163c0864107819e0004037810711461eac3ff81330022335c66c82050842163c4754107819e0024037810706b60df4008865101fa33d432387850e92187a1adc06f020e033c0998647000a19444424107819e0024083883311ee339c210801106b523de00481fd11ed239e1a488e68b1f01bc00886450b1d081620583770e3203f43c287a70089041e07880cf00de081408387cd1a0600441a4811719fd041e0678005000201bc47d81070ffe238c62d48fb8ffe2212102c64511f6192c008820491f70014242864b07f21ecc0ff8c58910b316c08b8c5690df102c437430b85b6426a067c30b019d20f64bd88848b1f03f447343238c5e0a742f9859b0b1e0c8c41e48eb8cb63392185c30b0c8e16c4185806f18d6191463b86d718820b8411a824301fa293c00888ea91f3004462e4869895e4184434896e91ef004464048f38022323a112c2250d851ad60088dc886170c2c2d886b486170c2c32885b105b115e608b8c90861715e403785b111ee04347188e490dae34f44798243133a11fc18548f798e609240d38e110c9607fc70d48f3915e39222bcc5b100de15e44798249085622bc3ff8d4091e7392436b87ff1a7915e6294848512b60fe42bc8bb907da34f216ccc73021b045c63b406f85b223cc64b8c6511461eac00088f719ae)) (q (ReplayFast.packedGroup 6 0x12fe3eb8ea0889f248c75544499a3e248c64443b99f723f5c2c68e8883ab05a41dc84fb032a112400681d488930ee412e816502ce1044357824104de12fa1dcc16909f60ee40ca825d02ca059c327844f21521a74020811901fa0e741d08431075e0edc2e4847f02ee1374224901b200200ac77e44498dba112226ec1f50e4e184a227c00d077110c680e900f205a2a8c78343b984ba107412e816502fe193c7168e231c8612bc53f8dd5029614ba191c339035d0c16013801f1c450a96170895d206a38ba123c49f18c908e624f8e0480db01bc17e8331086e0a943fd806c828b005c05381450eba3d440068e67111a00c20e8c06f10de193c10a83b707720c8c0e8803503de10dc17e41b5801a005a053c1690bae137428080a7089e06d4123823883bf12f417080e920ba077c72b427183ba07d40f780330fda1a1a123c1690bae029c27d800d048e0c141388415897a018a138c27105c21fc42c084bd03be3ae2138c32709e21ec417089bd126609c2182ccd904f71f5c63f42478a72160a117c22f02c908e62eb81b502d2029c22784fb18ee31941ea8565188106d60ca81690bae029c22781b5001a075411c85830bae065400681d5048e12f428e84330aca352a123cfc707aa360c0df88530d9a0f743e98fc48473175c0ca800d03aa05a40538239048e338417083d5122a09c649c8d4e848f175c0ca800d03aa1f5c18287f103bf2d2c13d82710dc60b844de85670da608d42c0856d09e213f438d824703be0c9c4028b5714c90c1600683d51a8e06fc42986cd07ba1f4c74542398bae06540ea8239097a324211cc7d71d21075612e90a907aa1a720dac1690bae029c22781b51c6a38c420a8e010aca03a469a84331ba506d62eb8169014e113c11c8c77036a3824170893907aa34f20dac1690bae029c227823918ee0c141718b4b036a10c40ea8dd6886310cc2b28d3b03ab0b842c041b582d2175c053844f0cae075427880ad07b610c40da430587aa34bc0df885307ba02b211cc5d7032a05a4053844f04ba0f5429d825d02ce422c1ea869d0d5e022c0548240814f029c182422f84721ada0eac26f0dc626f423a86d1045e129c38281d4889f175c29885430ade163c2c185cb0bae15bc2a1858f0a62160c2c384bd1f8e3ed4371844f1562098c6c181650beb0b242f7458f82d213ea2b7c5310a8615bc2c1858f0b971474287458f8a62150c2b78583032a161c2c784bd1f69163e491844f9f8e1b8c5588d8301fa42a412187a5089e199a2c3ce851d3a3abc17080270dc626f42788ab1035e352c0d980fd0f26059c07383130ce1160e7e484bd1d6115be0ca85d70c9e097484590a902fe1a7407e856f0b063a746fc90048b07161c6fc90230b063c022c3ceaf1ca6160e284831c8adf3ac46fc90248a8714c42a184f30aa31f5c64145438a6214e229dc69d215114e63eb8c908a6b1b741c28c9a8a6314c40068c6a8a67003471a45318a6200342798c688a63003463b414b84ba0bb40a5452f962e090228ec0e9097a394a287cfc71f6a3b8c172880f1379140600b8145001a143c28e8f590c8614047ab451d802e175c28e80310c8610d42a8451d802e003433983af111e190c0da8031064e147c1ab8e4d1cde1f1c736450f802e0514006851d0a1e005a28ec0171eaa3d6401887b10fa6359c1ee85868a1f143c01887b10fa60f740fe8e6b0b0e350a287c1fd1cdd14063248e630de23ca20a2c145002e05a465f85010a3a031a280ccbf1966005c006858d18f50516280850f0a5e05147a0452f802e13cc7ab82871115143e7ac87f11ee1140600b864f0a02143c2798f270a3b0b8448a88e08a1f005c79482e1122a222a280c0171eb21f5c0068e6e860b42543f08305043e1b2a27dc25d02ce059435b821f057e0b241b4837103ae09042f782f8882b09740b381b310a60f7420a839c863b05c44de826f0639137602684ab893e005a053c4a30ce61f84447826b0b96029c33e449f83c62f3c4b6447790f6058a20ec5ff02cd006e00d8708880f169c26e43fb870e14e21fac70120a90f1e3d58cac87371ecc65941038b42040a1bdc86b11690d7e3878c8086872354454419780b6065a0a5c19502950ce600f8534860b09ac88742db85a63c5a0cac19511250b4e007805a82b300040ac42ab803211da05dc4eb0175005e00b8c60850b0bf41b786f500e616420ecc2e10a0613ea0e3c595060906c68258a8b0361035e17084fa80df101c24f83a0802f0f1c02d801700de3c5c43f8f1703b2192479440cf83c61402037c05b00de005c3218f211026033a037c01700de035c21081c705a60eb4257842100623cf484c85431ebd01be00b806f00ce0a14037806701ae0e6a144c5830149035e321801680df005c321806f01ae0a163248f2681af005c32481ff1e6501be00b864300dd005e1e3805b002e12cc06b805b0511035e06b80170556192c169828500610b4e010842105a62c345a08f3c850b150c14242d3961a3d92142c421161a0a1479e42ab802e019c06b8f491e6e121c32588ad1e95035e00b83c700b6035c78b80670a75035e02d80d705130aac79081ff161a3c5206bc01700ce035c07882888557192c00b42898ca63c9a06bc0d70c16005a06bc01700ce192c1cd4017802e016c06b80cf803e22840014017802e0f1c02d80cf1e2e) (q (ReplayFast.packedGroup 6 0x1a0a0f0c6830c620efa0c0c48901e23ffa067c0a70eba06040538145019e0164178419ba00603c471740598fae16cc02c8751102a313c34d8c5a80b31f5c19c819b102a079481a8c5b188221cc02c419b99fa03c46384181814e033c0c08377075e102c0cd800d070206cc570809b0b56024c0e8c64f1a19066e233809b0e06343a0c0c11b08fe0ddc1d7835701b618b40cd82a681b7026c48288311a05033e324816910de033c06d83af05a218bc14240db8c9e0852067c00d03a1029e067814d014e036a067c1450302092c10e8305019e07842519079045e0034688841909f50786217800d03c210641568d1b03fa1ec46a6421d849606040678145043a1ebc440896507361e2c3d88d08843b06e435582a5001a09342518673111e117c1ee83bf0f2a13ac370867d04861c7c10e424b828a033c0c0824b0656344420c8c548657092c6888489055a31bc3d88d1a84970f943558359030a0d4c006821d8fae321a0c0c181028a341c3eb824b0307007c10e41818302033c0a2832b03063364687864305c24174686432b8d5609343398643075e0cac1ab896f06170034647424d8fae09340068c7f05b315e4646424d85b231920c0c0cf028a06046838649030706e43558d0b1a1e31ac1c28853193a0f7421987d305e106060c087d719120034637896d082206dc62a41818372192435583590302060c3eb83b9070a09340068c8d18f2214c21983dd18861f4c40a8c8a849b06e41c286ab0b662ab46398c5f08f6214c4228433089a09346208815061619921dcc4bf18ed0c1680b8fc3053e40720f0d0291f96045c81341559c7a0b8470140cf83c2033c0a281551a0e1ebc4b2800111be33620aac1e1019e051418284a30ce6223c22f83bf0b3e13b42098351118e026c218842f101a00343cd800302aa0ee2218c9e306ca151a182c1e1019e051418281b90d560a94218843919f233fc5118cd68873009c4f1858d05c21f02218cce51a4a288c68c41e1819e05140f08d0707cb1ebc1acc15902e2278c13787c9059e219a0f0c64903c20c1667d80271a3e163432d84210497134463741e18372092c67c85590bc60782125c1b9004e12a44f1906f03ba0b3c0f08d151a32344c23d86e30cb6186c389866e83c3419438f826f10cd033e0a281e1060a190c33983af111e0f74067824b1a0e05140f083050c8619cc1d7888f07ba033c27e824b8496343c42d8cf68497092c4b78ce3118a031469340cf86560ea43de83591c5a3f0c067900086b310c44b7900c86571aac6328c77112e31d2182c1e1028a0c141f28305001a0d641958fc3089e40721acc24b1a16343c08b8cd8860b0d640bd830519f603c42868e4483c319240f0814508720f961f287f51a0e31446858d0f0b4a33da1f2c3e509fb1f5c268c00d19110f961f287d7054d0f963eb84bf10b60f940068c42897f00346484439828a0d6421c864f19f610c41ee839d075e03c44b78e42887305ec0a241e183c20512218c305103a1ef41e541e183c20d641c081b91a0d0e0667b8d0f03360e1404d435982f640040788e2c83c30784195c00d049612fc104c21b0337009c07e8209059e06bc0d98ae10d860f7402e819a849700340dc8551004e06bc167820904372dc404d42098f261dc487e86b283c308240bd8305043a388c71f81e11c8905ee355817b03ca21b463442098bf605ec3278209013610c4283835909a20caa104c64f18de078c4b6908f02de06cc167817f15c2187c361879301960e042b8821a82f716cc0dc86ab18e631dc5568c6908f6214c42284a9089a0824126824b02f510be2178489054910be7e58e3712ba40a2152cc6d18ee319414fc559018908e64b68850845f08bc11c835304ea34e211cc96d09121daa117c6ab0c750876217800283f33a7410e8eac83ab370c6fc8e3281bb09740b2817f02ce0344327814b126a05a411786b70e8e0afc16482410116023c06e847f0936004c0fc856b03ba079403581d51d5a37e480f41f982d21adc1b4816702ca24d43a381c5047207e42b5806b03ca105c21c87cb073a2134751423983aa01ac0ee856a83ab10e421b86c881a301bc14981ad01a2052c0ca80bb04720754146829f1f6a3a741289002853f08747568fc512464082146c28d19ae340c170858119f90a36146829f05c216342c08c8a853f348c2af8c90851b0a342c6869b1d150a36748855f1fb508e60ca893500de09748458167215205fc0e5810f02120bb4297414b829608e405d83f70ec6091614f83a10bf21a0a11cc14b051a003449a833909fa08e424f80bb02d2380417082a5035e06cc0b181670c66091227ec4fd0a3b127c6344501893e37fa27ec93506722eec224c50d18ed0a360a58935001a025c006833905190a861768240851b09740b4816703661adc590828c852710041504239a00e2eec71a414b817606543ae814b03aa08e4006829305c2160446d8c70852724d419c873f05260ea41d7839d07ba1e5c66b42939c0e2eec7dd4239801a31dc5dd8d0283ab18bc32b84d706de1c9443040bb8ce61f8405d876482970654037825d0c92422c0b381b30396043c37f829304820b3c0a5879b053e172483540db81b60754224823889f71f5c6a642399f861f5c74440db83aa003411c84fb05c2236c637408381ca03b4044808301b602ca27dc49f1c89) (ReplayFast.packedGroup 6 0x1b202ac03d002a415424b80590106003404087a5011a296c0b1817f04d2098c32a80550c9a05a4151839f08be124c39b85c9026213743859091069d020e00a905500b2125c1cf845f0156020c24b814b06a1020e00a803d20aa01641fc8497073e0ebc1ee86550106009c05440ab802a00f424b839f20aa117c02c849302d2004c25d87fd0a3613c41fc83dd0caa4134041cc9b01d21402040d05502ce296c82c4059802a125c1cf905508be0f7432a864d0106016404083bf0296138404787fd04860034278904d19ae340c40f80aa8103005482a8497073e193422f8083019a191c04080c3092e0e7c82a845f0caa003415c81ad025a146c17980ed08fa0cf406a806a8187005424b839f20aa020c1d781970f32123a054c3cd09e21a82041c03d002a125c1cf905508be02a41df81690caa052c04784e10ffa167c2d7808d01c209a406f80130106016413784f104860f748268cd71a0602ae1708230815300f400a849720aa0e7c22f805902d202a4209855b0302004c055808c8153065424b839f20aa117c32a864d0c8e01bc06881ad0e1607ec06180a90a3611f425d8012815301542d790a5015204bc1a740c389ae043c113816280b3125c16585c70b5e036c0a586f9214900f600a8655002a191c24b80c30212016400680dd05ae0dc4301803d00da4154201839f09c20efa036c4970a2e4154878840316a100f600a80c3092e191c02c800d01ba0dc4301864d05ae0e8406682af007a145c1db80cd006a0ebc3cc81090ffa0fd42ba806b03ba03240b98cd680b300540618109092e01640a2806f20aa10041cf83dd00da0efc27087fd09e24134658406d833606b202cc0150186191c24b817b028a4154200839f1192023c121800d00da056c0c28058828b00540618109028a060628b905508be06020bdc0150186145c06683b702f601bc01a819b832e04b428d800d05e60da406e4197892e16bc06d800d214905ee00a864d0a2e0edc24b83a1019a030c084877712ce06020b9c81f02e5042624b82cb001a171c06e87b501b70dc42d78109058a0242061c0150c8e125c0619055023610041cf80db02f6052c1df831b0d72023425c84e106e2037c059417b802a125c061811b20aa0fdc0378401035a005c06d84bb0ffa146c46380c90f9a000a06dc1690025030e0bd8015018605a406d8012830341544a387fc82f70054061817b07de41520bdc5c70596191c24b814b0636023c2d7837906660fe46fa414b9192145a0a2c4a71069030e00b8015092e191c0b480130df205ec06140dd8c8e125c18d837f2145036e24b83a1073e117c1df859f0b2e12e406084e108260d4488640d18a2e0edc03781ad092e0e8431784df0ffa1edc13b40c9892e0e841ee8517076e123c3fe81ad09e2146c22c83cc818733ec38b8c6e814f15dc352406d81860f1a02ccd1519b603246434015814e1d74053801500da052c02c81f9097a034202cc015014e052c02c828d00db029c00a814b00da0344031c4bd093e018c46b40d180b23362036c0a7002a052c068805900da24d425e853905c208d41218167036606bc067c019004e3522036c0bb0fae3a0c748881d07ba0e7406d83a080b30054053875d01b9005600a875d014d00560678145014e005402c806d0e320602036c06d032e066c1bb800d075e068c66c82e1046e416c13f8eae8347401c2d49020832f07840c0c181032e13147ff84191b31066e0c08197053e1b5c6d041978346360a0c0d019083236a2036c23908ce231c03680c50e2901b60c08e3480b30054067805900da003466c8d0904a23212036c059002a0514178816900b207ec0678015028a029c233809b118e0154100819b03ca01b47da80c5200d01b620f8941130e0b7c7e44059819e029c149806f035a00540a281690c5e065c036843709ba18440ee87230afe15cc32b871900b20bcc439809a80b3401c3678da8802b033c0a280a700b2005410e8209042a092c4a4827f0dae0a1210ec3770236102c38c800d075e11fc24d821d051220c464d80fd096e0efa144d0131f7e0324754421d8dba003410e424b9b3e1064805420989e610ac62d41e186ee046c205871901b7126c0f04015819e01640a280db0672082400a80c5042b3edc20c8d80841314340788e3d0832350206dc0a7028a016406d811b08fe119c64d88311c52122480540db88ce086a02cc0a7028a036c10a805906ee00341d7820906ae320a10ec3571921085606d80cf014e0a4c03781ad0c5e10dc30887230cae085444783af07ba0872117c3ed1b3d087610e896f1a010876013838912de349a06dc0cf028a029c0b4819701b6016200ace29002a367a06dc11b08ce11fc06d4197852601bc0d6862f043a1c64117857b06621bd40cb80a50cd225342f9422f8c5e0dbc17e8073032e0a2210ec62f10de195c42186f5129a1642067c0a70eba08740678145045e092c20c8c50849736843d78274847308e40db879f09123682117c21d019e0514117864f0fae092c20c82a5075e25bc62c42a5873a0f74126881d050b00346a4424d801a354a125c24b075e25bc0068eb284970e741ee824b103a1a32125c00d1d6908be3278183045e0f741ce83af12de34fc20c8e3a845f0ce411784191a660e246a0422f9c420e2471e421d819e029c08d849b08160ddc32483bf08ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3f242a08bbb0a663ac2127c027007a12f40748bbb20963ac478182891c6908c602381330462093c028817f007a09447ee85411d76424c0068e4884a300f4243843f19ca2024121803d08e608d42788239859e08e2127c133008e08c401e824f1fba2eec25e8284849f009c01e824f035e06cc0b38243046a04f47eb424f859e10fc243803d08e613c411cc793195108c601e9013007a3efc01e80e9093e12f483b8c9b1c520a24754417b85c611cc64d817189e204c607e865d0f25042613481c902cd011e0bd8015007a04cc0b48231026205c40e6880900a21ac4121825d008e3ea417081091fd2067e319819e808f1ac40138169115e127c1c48dfd07ba37cc0234171804e00540a682391fd62f8c5f38fe51fce1b8c1468fa904ba193c0b281671fda05fc0d985bf17de05c40d78625049d08e600a803d093e009c0b48503071208e412e816502ce06cc0d782cf04820afc35b423987ba09c406b82511f56098c4de81650bea0d8a098c231002a04cc09882931fce202412e8fa905c2150484782391d290a4e00a8feb093e38441468fa904ba059c0d981f9070a3bc2146c015093e384417084bd01d226f474a8ef1051313c48944131846205ec013801502660a240e6880904ba0e241ee829d15c204c2144c17b0462140c00a813305120974845816702fe06cc36e838508fe267477b831d1de50a260bd82310a0606540138015007a04cc24f838907ba0944138cfaf0c023fd2128c0d71f5637f44de82cf06c61dc4570812b023108c600a803d093e3874118803d002a097432781651ffa05fc6fc82268463127c70e8fb3097a089a0bdc133002a00f47f18169093e383c0bd816502ce06cc1c28c9b0bde07e40e186ca83f326742f780fd032a046409590a9018212942a580e682f7090c12e8806826704cc0fc817b046209c4628417b83f204cc12e816502fe193c01e823104a205ec14482f71b661cd46a742899aa637e46db417b84a208c40fc813304ba00f462d82f7083a05ea138c25d02ce06cc1f1802704ba03ba118c13304ba05940bf864f04a236746fc841d0461094620681f9826609740b2817f0c9e00540fc8fed04a237e474a4251802a07e4099825d083a08e60068e1083f304cc0fc84470c9e00f400a8cf510b2226a099c239026609447de88d91b11094601e8015093e09447da8fc91b063804086800707c61cec7e285ad10360aac0ca84171f8609c417e4251890e1f2c128802705ee04546c642518fca37fa11cc133047209442068da484a300f411c813304a210341c68db4850b392413bc00d1d7509462068d9a847304cc11c849f097a103469a800d1a95092e25e8811035908e601e84870472009c36e8bbb097a04541268d40847300f42068d9f12ba12f4118c2851a6504ce01e801502663fec7d78feb1fc2140c170893311b63a5c0068e18826700f400a81331f663e9c7d481e1001a163474041d9802a3e9c7d4800d1d02157c4bd82311f5904ce01e80150266363c6c881d91b2d04ce01e8015093e08e4099803d002a3fbc49187808267005401e849f0472006409981d9002a00f444e80028267005401e8fe3124604ca11cce1d1c1e07647084231882e036c17e4227801a3a6a0c0c5b521510256862809480c306044cc80610e8107ee24c874e83f30054673403d8ca200f2099c00d1d2504c646384c71f5a03a477a403d8ca600f2084c3831fbd00f6084803d19b1043601384c681bb227c001403d8ca600f40fd81f90212009c5dd855d022a131c06e81310c8a0434325800d026504c670181f30c96382a06ec195026203747748d8701fa20240e6848104d206c6019809902e704ac3b841319b9e34bc0e68476807b07ec0fc8109026204240fc803d027a3f2c0ba84ac807b07e4084855d032a009c08a84c7027a3b9c6c281731fa242543f081c3023205fc04c812b0e4200f20b9c13d0c963f4c0f48fd4826304c401381b1084238140b98e02836342645a08fca826306542ae80271776131c08a8e051b9e381c697904b168206c4278841703ba04c210ec5450dee029210acfb7041305d43f241fb83f60424104800d11e908260848cd6840303ec3f241fb8212091a0fcc653021207d600a8cd483c3127c6fe41ad893e387a0d1c01f003234a20cdc01f003234c20cbc11902c505ce1d8862116fe00040b941818e7226643a08791023905ee0068d3c82e7211c236904a8297098c05f85ee828b049441187710d3904c630a86190c6e1c8431f412f96be323a084c1090c962d7c25e830a8213192c5af849f18e903760ca80dd0e42043c0b1816703261d6206ec33101b706540fa81ef021e220a054cb5f1c35020e0ca811908ed00b624f8e24802b005432880150ca600b40548cd880c70064263402d802a018c041800d005a21fa06ac11b08160734414880881a3003407e8123019205dc03640c9880616ea016c01500ae31ec13f84b10059018e041800d00c602a6041800d0fe202a43eb8c8e8187009c00c8d988157070c08c8099024e1dc2044c0850165020e0548083011231aa054c64b002902263f88c74809702243c7804a8107005402b84aa80b3127c0748c5e80ab043c399403d82e205bc13781dd069d005600a8497007a0164041800d00aa01b61a887a51339015602c8015092e2c6c82a83f9073e117c02a83bf09c2) (ReplayFast.packedGroup 6 0x25b471489bd1c450226023803d02d2022419c8015093e04f206dc26b0d3a07ea044c525002612e404487b90a160f6c401842d015314442ad80af01cd022629284bb0dca11f417980ed01ce0cec044408b8302155a023c08b0152011c327801504ba33cc3ea8df91901022e054800d008e097400a841d18cd011e04580a901b6011c3278d0d1a0a177c64240478152022c06d825d008e422c327817f083a075473b80d71a11036e054825d0116003420e8c6a811702a4099800d0116121c32787cb115a323a045c047015204cc006864904ba00f40b480db02ca1adc1b4837105920afc045824105f215ac07081e5064e07f475c40db808e02a4099800d0c9200f4845864f02fe036c64681711bf240ba06dc06101b6103473b8db082e302a412e81670366011c099800d032a42a43278649002a1a740fc80410fa632341c28f09056a3c2a09ec7e9000504ce054864f0266121c09e4145872631b209ec25d083a22b463a413384ba10743248c7281af00340ca816721520c7c3e9843501b601043ee40a9815233640548415015200f406b8c6a81df0fb469a40d792ba343a04ac62f0b36057c04a810e8153035c07787e102fe09ac00a80a9083a37f40068e810c8637e47d840a98fc205fc1358015083a02a400686431bf6133c74c40a98c8602a2077c0d701de1f840bf81330c8631fc6fc8ce2826709ac006841d18c903be31580d70fc205fc07786431bf6323a077c0d704d60034321841d16be31d206bc13d002a035c0778e81007a005409981091f661b9c2588ee102e211d2099c89f06b503be00a813d01ae00340f040d781de04f401e8015028a33d401e801505c2252411a827f04863a5c06b8507026639420a2cc8104fe162c4a4889c81df005401e813d008e00340a2817500c2127c70e8e1505c20b8c11a80ef1ba105d60cd8003113a25743f441459ff6257470c413d827a0514670816181f631fa0a2c00d048d04f6023813d028a0424023862b007a005424f80e902c241dc278811d0262396472a81df1b71058675d8e5705c229640994145827a0424006803d093e03a4639907709e204c462f413d8c5600f400a813d001a18ac0a2848720ee13c40b0895d0fd2106a0b0c89d0b620ee20a2cc7312ba349209ec7eb00060064621411586e60dc413481c902c103be121813281b7036c2b14095856e0dba023c0470c9203bc01e8047212a02540e681b3002a04547da8fa91f923f0c01383e10896412a08ac0ef007a011c84a8095021206cc1358115004e03a40d782cf028a085a08ac20101df00f40239095012a073408481b304d60054077896d022a04f401381af059e05141b1880d07c2076c40e8eee828b2674098877109420f4a09ec015035a3e9a08ac03d212a07340d9826b002a0454013814510ae03a40d782cf149e04f47834145804e42540d9826b10ae03a477c81af059e293a08ac03d021203a464d899d148e04c2077c03d008e425404a81cd0366190c4b680ef19ae009c08a8ce50a06412c7028fd50e6a12b208ad095036625b401e80151f663ec40a28dfc81df00f402390950c8606cc077885716be349a077c095008e42540ca803d039a09ac3218109002a03bc0bd80fd133a04c485484a10a5600340e340ef96be405204ac09519b2011c84a81b30342009c4a98114812b068402390950366025428180ef10ae1a0462540ef812a011c0d09095036625b400a885701de37f20a2c73510b903be0d08503002a00344998e80812b06840138047212a06cc135803d002a02546c680ef1f65025602381a1212a06cc4b68095007a05140ec8dad1a8205d412641d9a12a06cc013826b01df0f8c0774145808e1f840bf9095036625b42678208812b06840239095036625b408a850310ae025435f8d2f126600346a34095808e09ac00a90950366068408a88570fc225b40ca821f1bfa0e1477081d90d5e051404a41158342009c01e8015042a363408a8fb2842b00f40238015113a42540d9896d0b160ee2104c03d002a089c70e41ad9f6e08246ff41a1808e1f8484a81a119ae05fc0d982e1064606bc00c800d099e35220bdc2e102f5068600a803d212a06cc0d088bd045d06866c78fa703423f8a0bdc8c7065a326a099c99d0bde13a4252854b0aa604c40e48ae0808f04cc023817b04ba193c0b28215035a009c12e8167036605940bf81af059e14ba0d6c17f200a06b46fc8810842b08541188027007a0974404816502fe193c20e82390a06412c8158e410e6a003475b4239a05e39246fc82768463009c12e81670366059401e9077049613c42828239035d085612e816502fe193c11890111bf20854016423184ba059c0b2864f007a121c118824b890e06cc12e90770a6a13c42f7879305920bb408c4231915a40520bdc285008e092c013817b046204cc084803d05123f0c0e683090dfe0a341278ee2851b1e741ee85f68513412c0b8850e850b092c1188271804e09461708afe849f04c429f8ae0849705ec100c24b1f6905ee0238231071a011c118813302f620241218201115e3ef2100c809048622bc24f82011bfd05ee0bd802d1f7a12f410ac00d1d4905ee0238231026600f400a84871062326c0bd87f70a02307c121821503f2059a0bdc49f021200f425e817b1d42003471142318266011c01e8231200e3f24127901d007a)) (q (ReplayFast.packedGroup 6 0x4432b87250c32105c0878e2b1c2603ec6e2410fa1321a54708406f80b642c408980bb011e07c4090806f031e05e41ce839f0802125c0bb849b0aee1c9c36286a50c26195c2f69040811f42c408781d480df016c08980bb00ea012c19c806f00220d9c37f8121011e100433a412183e202ec0b2816302fa08ec14c869f0cae17b482a408f83e2016c85890a5075e31cc0bf818f077e126c38883a10b5e023c30c83dd04ba0d04392834d0cae03b427881210b860f3471341219b8a380c41c8e3a8227194463586510ca63194077864518e6016c0db86c7027a31b423488f881df192c09080ef042a31d2077ce3301de38ac1d8811281df016c0c7807b00a203ba090cc6b18ea085c02d84af0242063c3298c6702ca00441218097043a1d3481c8dc0843b40e46ff412198ce085c18084af10820e841cf83f7075e08740908e20843b1aa41d3909f0bfa16f210bce2f1c8e08543f88e16842b12bc3458300841303f44ce85ef09d212942ca85a10a2a083c0518526840b082413882048417415424b82b90ac1082632a8c64840b194463b411b845a00b2025c80900a20ddc20581cd0096046a100c01904a107ee2ef8c6c83f3042409841f58036015c00b41ef81160a4415041d583aa058a0f4c0c1011d078e6fe83df1f4d03fe37d81cb04d203fc19241e1858a0b240b241db8036019a01ec64d064e146401e40a5831e02920dbc64b036d07560c5810f165d0746858810f02cd06de0c78645014b029439e821c835b003c19c401d831e059400e80a50e7a19b437b41a180ae002400a8cf4833f005474d4193846a3de20bac00d18f905a63f88cd082c30fb46ba41158b0a000a07bc559018a00b207ac95d005902d63eb8c7c81430f643bc83d6812b121c07b408d9aee42646b84063886a07bc30a402d82ea018c046802d0456025400688f519b100b6323802c809b3ba41728fda805b05d4046800900ae018c050802d009a060c632404d801a31fc67080fb12b233644768c96805b00b400480b4805b00b466c8ce1001a0582016c04d0012312c00c81b70326256401640b58b62067a050c175011a018c04ac18919ad023600d8cad00c705d40d680630c92023405a80f50caa193c004823f0036019c08a81e312da1aac0d081b3012a413c6528ca1183e1b843b040958036019c04a80a11a0904566358c7718be1f1c63a40b5811a002400d8067009a075400686550c9e045405a83b918f21f1c64740b581f62564652408d801205a40e881db01fa004c05a83dd072a11fc046899d014608f43b841db83a2002432a823f05160ebc0ed81e1036e09d440a896d02fe31c46368c730a8a1f9c63741e1830631020edcc6b101631420e8c0090caa075400680b5022a0f740fe8395090e323208ac01b00ce321408a8d09056a074208ac7d30f760f7468381b90229075600486550c9e08fc0ea81fd03b6078440a875083c3315c0f48c5883b70c9c00684f1191e32342578f9e83ab00340ed40f5820e061a050c0f51a0d018e00d81ad00ce0f0c0ba8169002e00c40638327086a1f4c32484f107ba018c4cc8cbb197e32dc42980a11379018e00d8031002e019c65d8cbf188e018c3778cb6835b05d40d681d503c2061c2ac864f0c9233e4680828700ae340c6418d0119fe00342578c691f3e068427a908e83c3195467b41df80ba01e43b780e683b734346828287190907560ba8189035b19240ba865503aa006c0d68f4083ab05d432981d483b3006c43f41d58caa006c32781d503b23db417b8f7083b307a442c8f6e83ab006c65941ad802e3d2407d88e08343078c4b6814f02dd067e2158d2e82eb05d400a8c670036060c00b4175833e00540ba81a119d2003432f41a199ce00346748057190224cc2818cf482eb00540ba419f8caa07d20c9d06f19bd060602b817482f701740224175803632ba0b8ce031c0e1794702402d992e00b4632413d8fe631da099c02715fd041e00f8106825f064c3d086370dee174208acd0b1a0e214c68740f7872a03dc239410d87ee08141d085550b45035e8738240812b343c68482531939020e87e852a809f0eac1d6804f0762319c2108ce680eb0fdc3b180750489018e21a83270ac6132c0ee857306961a44105404787c61e5a01ec4351195006e02386550106005400d8cd4805b1494193401b805a011c3238083007a006c031805110120734131817f02d205bc0ee8e7719ae337c35e819e80c7011c00d8109005a191c041803d19c2339466e8cd70fb2009c1f081b30f3a093c64b401b802a00f40418047005a006c44f8cd71896009c08683e30c1e19347d283cb075e0e8c671885519b5006e66b8ce519ba312c155801a805b011c3238083005a00f4031810900c202546708ce519ba325c1728253137a1ea466f40958a4a04c2031c015007a011c0418647005a045444f828b18960dd40318cdb19be065404a80d6822b33846728cdd0dde312a086c10d19bd022601380191b1d020e023802d001a193425e812e80b312ec09480b2805b0054016849f18cd00b61238059005a0224023803d02d2045409885250a3a009c01e8169005a022408a813109e2412c0138047007a04c429284f1093e093c1e781b3039a1ef43df81ae805b011c01e81690c8e022423b8083021204c40d981cd09e2149400981270ee20b3c416803d005a) (q (ReplayFast.packedGroup 6 0x2be02480fd01ca125424880af03be010c0a38793062a194409842199f063e1c2f28f8483c3228c48a835e828f03f40728495092202bc0ef804503c204b40a383dd0086003c006849909e2012407e82170036044a10bc78511c9078607e80e5092a124405781df008a00340248771061e039c386806b067a1a220bec793062604c2057c17d01ca124424a849701fa004c0f081c7006a05140d980af0036070c0e480e102a62c843b841538146049c46085ee815f03942488495092e03f40be81e1038e00d40a281b30026194424c8049042e17bc121864121760af41b48219015e0b1c10e8a7302a60aec31a80450f4e17520a9c0170e5a1a94828815d00022edc0a988a2843b07842488495006a05143288013042e17bc1218497002e06cc0ab42198846039a10bc04901461dc418a848b05e907860098651092201240f081cf08f204c2104c5d502af41443bd815683c319440248ae10c3e051c1b5851b02520bca0bec05b02fa023c0e681ad86d6187a0bec01101ca125c07e81c708f2149a0a2c6c308c62b8209fc05b009203f40e480d706d21cbc0f88219215103964ce8351058a194402480fd01ca2b8411583dd0ee2039c394831309e2191c1b58603066a006c09ec00f0227413466240e5933a0d44162804903660394007813d0036331408c812b0de61dc2072c99d06a20b1407e80e500b6057c08c872f020b144c0be40e58092267418c81b306a2004c05187710c8e0b3c301801b042d035e17a80de8093195402486d9044d031e00a81128093051402481ad06ce0dc412d876d05d2041405180d6809301240a2822d044208b401680c70ee2078407e80e70a2a194c072864901c503963b882ed01fa039c3b6825700660754240807701721df403540e3933a257c2f740c781fa031c4ce85ef09d2192410484a500ba0ff402240c78ca60514072824304c2333c071835108fe031c3618ae100ba0f7400b914b0d2e199a063c0e306a20514130825b04860124072822d0366074c10e81d5043e088c28a8575094a148c27380c681c70514072825b04ae090c024822d01fa028c09f822b0366074c10e836b043e088c07180df0a5a031e45085d502ba031a115c0a301fa1b0c02e833521460dac22942278092051408d8cc4844300b4662421d8f260ba407281d306f206cc0d680fd01ce051410e8125064e228485484cd006108763c981b3059e051410bcc63042b007c0d741e18c9208f410441ad8092051407280fd002a33141fc81e08093039407e83c30ca6085432a81ad03460ba410b804909e2039c02e846711d1012607282150786195432981a305d201240e9905315c101261e186550ca6068c16781ad01fa102c37e8048842f010c8608044842b0de410a80fd042e00348544217842a051408d85ef06f203f4631801f042e13c407380a32151085e23781d48197185c065421587861954329823d0345083e631801f0197032c1e5420d98c6007c1e641fb881e07520f0c04903a6075607e804504422b820d6c0fd0ca619240d1823d05da26742f784e9094a16542d0854b0aa6083c2128044834703f43c987710aea14ac2cf854b06a2028c157414581ca0b4a09ec99d06a20b143238603217604e6189819c81c300340704025804a1322090c1e12145044e3ae8cc481df03c4077410f81e2318a083c009001a03aa080c3bb18c503e60dc831681df003463140eb8b62318a072c0fd04ba05942f7816705920464176872f0481038600f8c6281bf03ac09c80e4816302c47c640cb885210847c740b187c23e4a04bc07b0289022e63588f90c9212c463984710d1611fc1d583af073e319a038c5a70d821782037c08b0097012c6398643009631cc02d854f00b6012c639806f000602ec3f4406f809631cc02d806f00e2192400c8d2e80e3018412f87ac80df01bc077804b18e6016c038818f0a9e000419c80b1012e08fc0cd407180b601440b28243002201c40d140b1803234da025c04b0117194432a806f18e231dc632801118ba0a5c3268c7480e31d3472582011a7d012e02d80710cb201bc07780b1021a31a402d807100de03bc32c80b1021a012c04540b180b620bc03780ef00b601c40588011012e31a40658e0d1c0216346de40cb80b617740d9806f01de032c42b8e34819700440378c710abe13cc6e540b18cb204340258c6901171124635407198ce31ac07d88f88097012c19c406f80b6023c037805b2162044c1b581f100e201440b1817d0fc21fa414c8291068e0d1419d86190c26116c2f686570116039405886ed0e2203e2045c107000501c60f8836700de016c8588011022605fc0c7810f039a057c03886470c9a42a40458c730202048437f861b0be2184c30a87b70682029e1a680ec80e301bc02d810f039a07c400880710c2a105c3f48003034600644bd8d3480e3016c0c7806f03e201c41a38619082e0ea41888c6680e3043c2f6805b216200440af8071039a0d9c089808b014e0d042ce83d70195029e02d81f106ce043c0af90b10022073404590a90bda01bc3f480a707b206b400140a786ce037c070834e80e307c414c87250c2601c4053820d0d49043e02d818f02fe01bc008811302ce42542cd8c730c360484326810e824304842df85c10622386a090ce131b8a07ec71d410f80b6044c84a8167031e01bc12e8c7303e2) (ReplayFast.packedGroup 6 0xec57083f9003e119c03483dd028a01240bb84a3072e15fc2be864104da07dc16182c700d6174c5e0406b81963312034c03b028a2b84361899d0bde22fc2a98035025a04a403f83792145011607e80e70076010c022805d86a20146162822a808b1e4c17782eb01fa039c01d814515c21b0c01780490aa60114019826d045212741668035081e15f41d2404580760de430f404381fa039c01d8150807f1e4c16780fd01ce00ec0a28ae103ea048c0928147006a017445f403b809200ec1b3803f0f260bbc098403f808a00bc0d982d300a215d43b882cf0086017401781b3008a01442ba8771059e01a41ee803b067a15c401f806b06ce0dac0e9840b133a11fc00b882d05ce452c2d88e0e80d300ec02885750ee20b3c2cb8599008a00bc07e836900d217bc89f82fa80d306cc12182d3105a018e662823500590146028859f0b42152c2a680fd055e003417d405d94b200b2028c045005e00ec1b3836b03a6017417787710256119c322836906ce00bc057804904da038a022c02f00760d9c1b586d903a500ee02480fd0076014406f831505ea22c402880fd0076012401782d30366037c1678315008a0bd2028c03b00a201a4181806280d300bc01d8017036602bc16980fd00d2090c53b806d06f202fc163826703a60d442338337094a169c27282fb0bda0822036c02f05a601a4028803b00e6012407e826d00661aec0ea82230252044407e806d006a0cdc051835080db0f7401782d30b42115c02e81f50c2a083c662405d815e012402e406980a2018e05185ee80bb14ac0984051805e0b4c01d81b3009203f43b880e7059e0c5417a8529008b07d4021403b801a014418c802f009203f401d87710d12048c02280c9069205dc301404581fa00ec02487710d1200bc1698051048606cc0228057176e0572022c0fd0076039c02487710d1213c4057802f00a20c64322860308fe01da01dc0fd0076051c0bd403b825a02bc01782d300a229dc0d980fd00ba018c157803508fe032403c84a5008a099c33c83dd080a115c53c84610076175430a803100ae452c10c406380ba02ac01782d30092014453b8319048603f42d3806302821914163860308fe126c272817b036602bc01785ed0baa01b403e84f10f2601a436d861280d302bc017807d09e21e4c167806880fb039403bc2d308e612ca036c02f00cb0b4c0364063805e012407e821706660d240fd405d825a02bc01782d30092014418c8243036603f4098852b00ba01943a580451332044410b8333093a099c1118351214a13bc2e6806300db055c0184051805e012407e899d117e0144250800d21520de41b881d30c8a0bd43b881df025a02da028c00d005e02bc02480fd042e073c02881470b1101464ce804901fa011403c805102ee017409182f50ee1014607e8045133a02bc45f84a50a960174073402f809203f4028802f0f26039c09581250d1201b40e1811904fa098c2f790ad02c901b6017879301fa0144073812b0092049434482eb01a202bc5708481212a051c019826301c500be0418051003613c40178ae107ba04f2017c02f0aea1dc4167808300a2006c0d9800f008720b4662402f80a203f4017859f0a960034157402f805e2b84028804300ee01f404180af0a5600d445f8263013205cc08c402f80a2010c03b8083015e1534017852b02121ac40d8404380fa020c07e8043008a07342a6806d081d01f602880af01fa16842d380c900f201140068457055e01f425285ef215a1f82041c05101fa02cc28f808307e616ea041c0830167014402480fd01ce07e4055c0650749020e028800f0092018400d80fd09e214a428a8035117e090c1358ccf0156020c02240ab80a2003c00d88bf04d6333c2948049015e090c2788061017201f4041c05d0ee20b3c06a407d81fa010c0288263023204ac289806a80a302bc02480fd00a201f40218045039204c4041854d0b320fcc295408381fa01f4022804900a2010c0e481310a9a070c0e68083081e147c08884e3015603040a985ef0ee205b405940ab81fa01f4021804900a2072400980d706d21cbc854815f020901f6055807d08c604fa055c051003602bc0248ae103aa06cc0e4813109e201fc2d085990b4e14ac0818011040e054c6318771059e0484135899d08fe02aa090c04900a2072409884f1039a020c00d80af01c6333c12180d5846a0872055c39908e63e52028c08301fa0354090859f0b4e0bec05585270a52103c0e6805111561b0a055c1210b4e052c05586c3027f15240b1412181aa03f4081814b01562b840a280350aa615341a8822b01cd040e04180af01fa0abc293854b094a09ac3f085ef059242a206ac083015e03f42ca85970a42039c094857d055e0e94252854f038d020e07e81090106040c03685970a421e4c07382ef025204842f78263023200cc112819680db03f406a8177006a0d44060806c81ab100c3a2804481071ffc0248109015e068c17a836b0262020c2cc82cf003603f403f80d500da004410f40d58092042405781a305ea0dac30f81b301fa04c4041859905f60f7403f833d0e5e0da416780d50036128c10f8011027e1bac8548243046a08540b8421f8ad2331210ecf79137a3e020efc0af0f261dc42a586b2828f167c2a982ae81cb05742398832815f012407e80af0ca214941ae833f0f25)))) (q (q (ReplayFast.packedGroup 6 0x6c13f89490715018e66280270006018c2fd864700be031466788a1198a03c406a809b195610ac05740d585be1304183903b046e08d45c58b8904060cbc0f5827307a103160628cc480c7331402f8ccd14ce1934668405f80be320c0318c5d01aa22ec06b40d581aa035e031801281ab320416980858b8e0206165849701021ed43d285ae80c7003c031801b0c8e1944042843513ee035446780d71d2e416c72f40d7802a018e3288085086a27dc06a8e7311e21ec403140d598fa006c387895918f10216328864718fa006c16c803080bf009c001805f00f6021402fc05f01a3006c062c2710183194466940859902017c099865107860214467405f80be062463d405f85a6030402f86470ca2333c08b8e7e8183009c0608057018a067a054c0f30c0d0216007802f041603c40374059a1323e94310842100de1e2201ac6510a4a12e4376894b015204d401a847d0dca03b40738817016e021402c40a98a4a02a2066d055092e033452d82ae819700bc1bd40c9805e0df2061c6551bf9030600a8e5e817f27dc3768525082e0f741d68395094e0a3a05cc00903820f9c1e0815d0cc2179a05bc16d01b101c667e8c6919f21d0c67d403f807e063c30385d900e22e7a01fc03f0e7a17642f040b3805e35ea057c02f1891008621080211682191c21080210ca20f2c5228a3b2132334c1ee83e309e2129c284847d01561a3c76d802f07f502ae6bb802f1db1029e1f886390642252a051c7070da500fe0c6803e812b025466781ff0c863dfa04cc04f000502360448ed68117194c6604089805e35d2043c2cb026e125c2e385190b5e0dfc13c90548107162c016407f86f204ba03ec01b013501e600d8cc480db1954045406b804e3312033c02f1db5019621683da80c739fc73c85651a89017e1698e5a80ab00bc6b8404f805e0d0a025cf8503720d947b983850ca63e2a024c7f1191d00961c38047004a0d0c0038d570ca603a46b74025808e00943228cce804b025400180251989011e02780490c8a333c03c83a5082e192c246804700be012c8308f88809702540038c488093011c02a804900be0b4c017864b031e012c44d801102ca20ec3f5404b88d616c4007804a80ab011c024805f0ca60154169802f00ca06dc322806300ce01ac62583e319ad01ae7d68fa7083e20f2033c89f11ba3eb47d3877f1afd018e7ec8d891f7a20647d74055808e013c02f86531ee600bc6b7800700aa12141ee88dd0c8a3df202ac65300be013c7b9802f1ade001c42f8cc4808f194402a8063009e012402f86531eea3ea40db802f00ca030c7e28d83008e3ed202ac0630092017c02a818f0ca206dc325802f0c8a019434990b1011e090c008800f0bba181c19c85eb00da13c4033874d1fda401433b8da680cf3a5474e8ead008e352a032c049031e017c24287f900e5015602780790092192c3288f9700c6065403287c301fe042c02a83c9024e39d2031c04f00be0b4c03c8651091a0d0c0b0404f8036015c02786511965013e02780570036012465e871d0061013e027802f00ae006c03381990229013e02b801b00be32ba024c6510092017c0278cc3009e012403c848d00be018c2068d7680c712141ee83a5082e40c4046404f80be07640c0801b00ae019c02783b121322dfc65880270a6e11b41e2838e809f006c02b80671e8623640178d688093012429483a5090a0fc4169807d2162023c00780990f8615f41a684410dbe17a46f840498c8a018c16990b105a601240e5807d0066003c035804e80c70b4c03e8062809f0b4c03e804f00c60122027c64b005e01bc02f804f067206cc008865100be21d431483991fd10126328864b00fe21d432582d300fe00bc02f8003113633c46758167011e1aa41218685009101fe017805f118a030c04480270a7a25ba03ec1c50ead01e6017805f058201de452800280e7063c49383bd0b9d01b617780a70dbd01ae1778721216a37c42f586310dbe1484007843a80930dac2fb85f30092135439086de80bf005402f82d30ca222e466280f100d2318a02fc651003622e402f8cc50036043c00d8069998e1f5c0ba406585d60bbc02a4063a162026202fc8b90c96014402e80f10fe233da02ec0f11a010146007806e809317dc2f984610c45011625a82dc808703c4662403f8e7a173a01dc0ef1ce2125c326839f10423dfa017c04900761b0c0a2803f008600bc2f780690ee2205c03f804506d244fa022c02f00761b0c07e8069028a012401f8771102e01fc0068688805f00ec0218ae1008a05142a680350aea1dc4017851f059e13c412183dd05a641340314043807600bc02488bf008601441a8849d0c82187a028c05d0ee200ec02888be80bb010c01f803b117e01240d68728808700fc01d88bf008a00bc0248043033a0d441f58313093a09b2022c03f009205f2021c4ed117e021c057802f0092003401d8243007e2b8436180b908120ffc1fc819d00be0b3c18987290c060d0430c840700ca010c0f0803102b606143c1404385a600c40dc8192807f00bc057803b15c200fc29484f107ba010c23f82d300ee015c0894043805e012401d814515c200fc2a68521006a191402188bf0272180a021c03b15c20f7401782d3007e14a40fa8cc509e2083201fc0fd01ce01a43c982ef05d600ec01f8043008a017401782d318c6) (ReplayFast.packedGroup 6 0x6cc1cc8c6480631ed4043402b805203140164029807a0144026802b0c8e19343288031005200ac02d864d0caa00ec008800b810a002a01dc0f1040900c601880c318e6385470e80611c3500c60f38429118500ae007802980a2028c6618031005600a40518655007633142e3800d010100c60518051009a318c21481e7007a18141d48399075e00c428b8f84806339f40df861d198a3e0c4158d768057028c026807300ed00a60518051009a010c039803d014600c401481b9199500a6051803d199601340518029198a01c406085a5005611ec30e80aa8053013401e8071014600c4060802901f202bc08f8cca815f19547bb402980a2028c0608031005202bc46980a8815f00f43da8f84815302bc64a40438062318c0f3803d073219ac07c8f850f6a010a051c071009a006c08d802d03ca00c4039816f0f16015c82d81850b620552038c0710062006c06c407181b20134028803d005a0794039801500e21d6c46685591c2501c602b8ff90d563872026c071009a0054666404d8caa028c038803d00c63f4449c800f1c0e03c47dd86510b8e0132051c0710caa028c0318d868147003c0318e0701e21ed47dd407199de0146038805f002201c402880a3006202a40c1807318d9028e038805f00a2006c0068f9d00ef036c631407180a200b4664807100a2003c32a8e031f9a10a40f380111d0e00bc3b38ee480e301442068c5280c31b8c17080a280b300b47bd405180a201640188009087a0b4c41f823f1989016603b801100a2018402f80710c1a016432a8e0680e301dc030803d00f602fc0658c6903ce01c2065c07b047d02fe11f8cfc80ef018400d83b118c61fbc66640618036003c006805f1982003c006801b076231f4049864f19a101661f0886280a3195402c801b007a01447e580631f35014602c8051007a018c7e8800f10963812028c01b007a3de402880c080b300f401880090caa0b4c02c83b110fa3de47d087ef01ad016601e8fcb00e616c471b4051803600f47d080730eb6318a01ec655007a018c02c403d80b2017c01e805100c201dc0da40a5998a2284223407781a201e2030c073002e006c030807318c6007c03b4059805a330402c80cb00f6256202cc059005e325a02cc2d301be0144323864d00b23ba477680a500221f8a02cc0df19be193432382d3014a003c32680cb00f6014405f80590022002a02cc07b00b2336a06fc65119ca037c66b841f1282325c007842700dd037e065807b05a601841f68c4a8197014466a403d81be00b4070805f01be00f407180cb030e069c0d486e881970534028865106c6032c2d8800d1c39038e82e905b007a19443268647205d00f632882e101ea416c326875301c600f4323905d10ee009c80840e385c203dc82e8d1681c3037c02880e101ee037c02880e10ca201cc0d281831c39038606280730ca203847f984551c79038603982e120b603d43a940df829a0b4c06f814d05a63302054c10700bd0146326865101c20b4c32380e500a2194407082d3126a191c0c785dd02ca098c054905480a3038c00587c500a1039600880e081c701d408640e1802a23c4662803b002a23c466280f101ad002e0058cd6818b017c00680e1003600c40628009034e09242d8875281c3018c02f80e100e6000c062828100c6318c116802f199a27541da40d780e6318a062c05f001a035c062801518cd031606280310306035e031805f01ae1be46318f8701b71d6c06040d780c6318c0628031198a03c45db8446818b1944031801b19a601cc63182e1076a333204fc01b198501ce006805e80c7004402fc64d0015017634c8072807f062c0cb400b8ca2017c031800b01de0a0c007805d0c8e31cc02289491c79002e328806305a6002c0c781650486003c02e88af1c95002e031803f0016003c04f87b508b9027e031800b001e017471d8e1b088e0ec41458e2680bb16c4005c06300f60b4c01f8029029a017c02e84b5050603941d5809f0566136c005875f22b10176031807b007e003c6798c750f6a017201fc06305a6017c06b803f0c9a036c06280e318b1031606280d7007e018c169864d01b6194402f807b01ce125c1cf83af0126349c2b28d1c81cf33c444d804519d500fe06b80c5045a018c169818f007e1f3c328889c81af193403180c500be191c03d80d7096a03bc07380ed0a2e229a071cc53008a315a06bc0c500c60b4c06b86510c8e226c03a8d2704e2340206bc0c500c6017c07180d701df0b4c0c7883b02c9038e03180c500be038c25a80e700f603b428b8647114d03b6410805e81cf017c43c80c5000e017c67580450c8e33c2072c74d00bd038e06280d78002226c69083b311e2340201fc01d007d03160018019018900760c7864d0bba059400e81911001035637585dd03ba42aa062c00300c6007c0078c40807f191c326803f0bb9018e02f8063018a035c06a81db0036110c49183551229035600d85250886035206bc0c500be000404140d5802e0c9c01840c580c6017c06280d701c623c4060864d01a9038e06f8d5f1e36159406040df8182045c06cc647199d035e062805f01ae080406040d781820b84880864d1af903564a482831afa22641f640c5805e018c64a80e9018a32543da88a112b1031601480ae80c7017c0318647018a09fc52980571292404c1088446818b)) (q (ReplayFast.packedGroup 6 0x320c074801d090631e43258c89005e32442b28c428043002c16980170022003c00c801f0012035407887d719b234146858cf701d201142418c9d1a1a341c017864b18a2159468740198016130c635401785a6097400b800f0065005e00482d302ca005c0b340098032002414a829b01a60082004c019001209ec010c00b19b1002616990b104ba0a44004803b0a7500763eb804880330b4c87c824302f2059200bc1b302be2c841204007800e005c0118019001e22ec0374009811e0d9c858825d002220240044019806a00440058019005e01ec00785b10ea9006600c801d0042003c03d85b1012e31ca010c26b04ca14ea00cc011001e01ec00c401d801e01ec008801d0033000c0058019003e00a40178d34803b00440c787e1001e1a1c03d85dd0d2606544ac801d192e00bc0128020803b090c03d8003046616c4014826f18e600bc07d801d019d008e0038011004600c401384511901009e01380030056176c01b402b80561faa01bc00f18cd00c60088ce71902002c0fe8ce8805700bc728402583ae0d5c11183af124d008e0058ce8800f001c04f8016800f005c003802501d2008c00d803e804b006c669801b0115001e00b80070016006c012840d01110096005801b1dae0e140d980e920823dd2003c0170036001c4188c95002e00bc011c01b114a00940014007802e001c03c801b090e333c3248023005e229404a8251004b006462440238036121c667909503660e143248b6916d63b44011803f1aad008e00c82e1115e252446681af0552080c19781bb2199001e005801b071a2ecc5d880270046022400383e30d02183c1ca83cb09ee13fc26984450b261dcc01282e10ed23dd48218038804b002c00d8027035e06cc0b3825d04e23dd2011c00b071a0f0c363801b1dae13643ce82e5070a0f7405886d5036613e200bc02305a60294005801705b607f43e840238046002c6594023804a008c79b8891002d0096016862b0fa2005a011c3c3195e008c2ae807c8047032422340219a8e3a243f38e8c801307bc0e840058086053402a8009198a0014010803101350086010814d000a0262010c00900d500160048cc5021e00246628055029a086c0028009198a01540238cd30b1a05d2002c00519950026011802500120474278805520ee0082011c0090eba330a004c009000a009401180668013002400140258c9e00140128d79003200dc7c28055022a3e8a012c0370012193c1f68055045a35c46be8025095e25bc0f98cd300560eb449d83af1aee318c20b8d57104e219405940378012001401b83ed1af100de43880548013002466180050eba332a002c14d000a175c01e804b009e0142002c05b000a003463180f108223312002c00b008606e432786490ca6333c669885307ba00146ba81bd1af900160dc80430ca6334c3248ccf08f6234c429909700b6001400c814304ea411433285c507d20ac4109832905fe02f453280370fb60034631839900a629a41d4405b816a01560058cc6807b010c01e865319a500f60dc814d070e22844b28043007a0154010838502fe121c371847b11a2198c30d85b9075e1a9c2ea80aa807b002c02a805b1eea002c01e405b801601543298cd30112234c76b4055808602e4010404b80963b4a028c00300320152021ccc1008610ac62440438f1a00fe0178c94807b0d94046403b84aa052412c803e806b003c03d85b100d900ce00f806c80631574661402b806200b40154031806200b401984af001e3304324868b199d00ce005800f198d00c60168031001e330a018c00b001e01a2015c00f19a100863248cce803b0b4c37588370042442400e805d014e0282010c2d300421baa014c00b003e1d52010c1f10065007602386268027128c05d88948017002c0098183001600840098051003a07d463b4021803a00f400581f50026008432a8e051c8a1efc82d87528043004c0c1800b8042002c01540218026008400280010016194466989e305ca02a2010c00b003a03aa009c01d002e006c0058013004200c466240218016007400b801b021e004e00d800b00b6004c6628021005e2ea4005801d00360402010c6550036002c0098cc5006a00840748ed28043006c00580290026331400e802118c500d6005801d18c600a40108f728027002c00e80130caa00d4005801b0ca2334c32a80430486018402f88af0075017e1ec83fd00bd0186005801b0caa01843238ccf1252016a030c2e105ca3b42021c0290086081c16a805f0f4611e40f4405f805212e403240438036195402180e90075016e005801b005501460dc802d05c2238c4a48159009b05ac0d540438016355c2068ed28077002c7b9800b081a35ba00ec655001a017c0168cc10017193432a82d30c8e00a40058651031e003c03f803d003a00442ee86870086017c35686eb013a00bc06680b7068a00ec03d88ee8077017c01e8e811dc20d8c0618fb31f5616dc7d7401d8caa003c01d801d00c6066c06e401d8016195416980290022007201dc65500c61034625400b8022003c32a82d300be00ec671800b00be336a005c05f18fe017c049800b06e900ee01e8655078600ec1b681e307be01ec09d8390808700a40f681f105a600f40b18687013a4422019c00f00b6062c1868032805700f466540298caa00ac01480c519be330416985dd001e) (q (ReplayFast.packedGroup 3 0x1c0048cc6801b001c009801b0022002400a800f199e0034325864f00ea334c00c80ad07ba214c0d981bf02ce21246b7400d800e00241e180c70026006c00380090022193c00a800d18c6005c6698019003a01641b08d6e803b004c00d8007001215943ad8d7a8033004c00d80070012332a00bc64b0021003e009800f000d00561ea8006801b001c0048013001a006c63e800b000e004c00d80090fae331a009c013000d004600380110027005400380091955004600580090036331c00d816900130024169800f911e128c84a826b00260104048400980160b4c00b8011001e006400f800901e203540108c7f190a) (ReplayFast.packedGroup 2 0xa001c0058183000600040048083077100260048007000a000c1708159115e25240a7804c80070024003800510ee000c17081a08017001402b8006801300b4002c009000a001a004c2d3029a001e0058013000e002400680790036004432584f319a5002e00580130036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35261 : (runProg 6 (evenMask 217) (s35261,get4 s35261 0) p35261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s35261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,Z7798,(R u1 Z4 1)⟩,⟨(R Z1200 u85 85),Z5721,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1962,Z6608,Z1962,Z1962⟩,⟨Z2797,Z7121,Z2797,Z2797⟩⟩,⟨⟨(R Z405 u68 68),Z5104,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1375,Z5860,Z1375,Z1375⟩,⟨Z2138,(R (R Z6769 u4 4) u68 68),Z2138,Z2138⟩,⟨Z3005,Z7343,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z704 74),Z5293,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1521 32),Z6086,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,(R (R Z6861 u4 4) u68 68),Z2311,Z2311⟩,⟨Z3208,Z7472,Z3208,Z3208⟩⟩,⟨⟨Z990,Z5526,Z990,Z990⟩,⟨(R u96 Z1656 96),Z6340,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6984,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3515,Z7587,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4854,Z7829,(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z5748,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1990 35),Z6668,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2844,Z7146,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5146,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z5938,Z1409,Z1409⟩,⟨(R u74 Z2181 74),(R (R Z6788 u4 4) u68 68),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u121 Z3041 121),Z7372,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z748,Z5371,Z748,Z748⟩,⟨(R u96 Z1560 96),Z6140,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,(R (R Z6879 u4 4) u68 68),Z2337,Z2337⟩,⟨Z3252,Z7499,Z3252,Z3252⟩⟩,⟨⟨(R Z1041 u68 68),Z5563,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6388,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2478 112),Z7016,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3617,Z7623,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z293,Z4955,Z293,Z293⟩,⟨(R (R Z1301 u73 73) u81 81),Z5785,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2028 u99 99),(R (R Z6713 u4 4) u68 68),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2892,Z7164,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z595 74),Z5189,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1446 96),(R (R Z5998 u4 4) u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u99 99),(R (R Z6807 u4 4) u68 68),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3101,Z7401,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5417,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z6244,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6900,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7539,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1114,Z5607,Z1114,Z1114⟩,⟨(R Z1870 u68 68),Z6433,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7060,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3758,Z7712,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5063,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u74 Z1343 74),Z5833,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2070 112),(R (R Z6734 u4 4) u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7312,Z2965,Z2965⟩⟩,⟨⟨Z654,Z5259,Z654,Z654⟩,⟨(R u21 Z1484 21),Z6032,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2273 112),(R (R Z6836 u4 4) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7434,Z3158,Z3158⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5473,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1638 32),Z6286,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),Z6948,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7556,Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1159 21),Z5671,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1930,Z6540,Z1930,Z1930⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7087,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3860,Z7745,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4745,Z7804,(R u1 Z45 1)⟩,⟨(R u32 Z1210 32),Z5731,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z6624,Z1968,Z1968⟩,⟨Z2821,Z7125,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z504 74),Z5127,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1383,Z5864,Z1383,Z1383⟩,⟨(R Z2158 u10 10),(R (R Z6774 u4 4) u68 68),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7348,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z721,Z5304,Z721,Z721⟩,⟨(R u32 Z1531 32),Z6096,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R (R Z6865 u4 4) u68 68),Z2315,Z2315⟩,⟨Z3223,Z7483,Z3223,Z3223⟩⟩,⟨⟨(R Z1015 u4 4),Z5537,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1723,Z6349,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6989,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3563,Z7595,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z247,Z4875,Z7836,Z247⟩,⟨(R u96 Z1247 96),Z5757,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1996 35),Z6680,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2864,Z7151,Z2864,Z2864⟩⟩,⟨⟨(R u67 Z546 67),Z5156,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1414 32),(R (R Z5954 u4 4) u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,(R (R Z6792 u4 4) u68 68),Z2192,Z2192⟩,⟨Z3054,Z7376,Z3054,Z3054⟩⟩,⟨⟨Z763,Z5380,Z763,Z763⟩,⟨(R u32 Z1574 32),Z6152,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2341,Z6885,Z2341,Z2341⟩,⟨Z3258,Z7515,Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1056 21),Z5570,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6405,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),Z7021,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3656,Z7690,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5028,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1316,Z5801,Z1316,Z1316⟩,⟨(R u48 Z2039 48),(R (R Z6718 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7171,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z620,Z5211,Z620,Z620⟩,⟨(R u96 Z1456 96),(R (R Z6006 u4 4) u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u99 99),(R (R Z6812 u4 4) u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3108,Z7407,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z6262,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6924,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,Z7543,Z3335,Z3335⟩⟩,⟨⟨Z1138,Z5624,Z1138,Z1138⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6494,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2673,Z7066,Z2673,Z2673⟩,⟨Z3762,Z7717,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z346,Z5067,Z346,Z346⟩,⟨(R u74 Z1350 74),Z5842,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2076 112),(R (R Z6740 u4 4) u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2973 121),Z7316,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z668 u69 69),Z5263,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1498,Z6048,Z1498,Z1498⟩,⟨(R u112 Z2281 112),(R (R Z6841 u4 4) u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,Z7440,Z3167,Z3167⟩⟩,⟨⟨Z936,Z5482,Z936,Z936⟩,⟨(R u96 Z1644 96),Z6297,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6953,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z7562,Z3451,Z3451⟩⟩,⟨⟨Z1167,Z5692,Z1167,Z1167⟩,⟨Z1944,Z6548,Z1944,Z1944⟩,⟨Z2774,Z7091,Z2774,Z2774⟩,⟨Z3864,Z7750,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4769,Z7815,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1218 32),Z5739,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6640,Z1972,Z1972⟩,⟨(R (R Z2834 u115 115) u117 117),Z7130,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5138,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1397,Z5869,Z1397,Z1397⟩,⟨(R u74 Z2166 74),(R (R Z6778 u4 4) u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z3026 121),Z7352,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z737,Z5310,Z737,Z737⟩,⟨(R u32 Z1535 32),Z6110,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R (R Z6869 u4 4) u68 68),Z2328,Z2328⟩,⟨Z3228,Z7490,Z3228,Z3228⟩⟩,⟨⟨Z1022,Z5541,Z1022,Z1022⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6360,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2468 48),Z6994,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3578,Z7611,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z262,Z4903,Z262,Z262⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5765,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2017,Z6688,Z2017,Z2017⟩,⟨Z2869,Z7155,Z2869,Z2869⟩⟩,⟨⟨Z557,Z5167,Z557,Z557⟩,⟨(R u32 Z1424 32),(R (R Z5960 u4 4) u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u35 Z2204 35),(R (R Z6798 u4 4) u68 68),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3061,Z7382,Z3061,Z3061⟩⟩,⟨⟨Z770,Z5393,Z770,Z770⟩,⟨(R u32 Z1578 32),Z6162,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2345,Z6891,Z2345,Z2345⟩,⟨Z3264,Z7519,Z3264,Z3264⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5579,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 Z1821 35),Z6421,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2487 112),Z7031,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3675,Z7695,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z309,Z5055,Z309,Z309⟩,⟨(R Z1330 u10 10),Z5814,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2047 48),(R (R Z6724 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7297,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨Z633,Z5227,Z633,Z633⟩,⟨(R u21 Z1471 21),(R (R Z6016 u4 4) u68 68),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2249 48),(R (R Z6816 u4 4) u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7412,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z895,Z5452,Z895,Z895⟩,⟨(R u32 Z1627 32),Z6272,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6930,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,Z7547,Z3392,Z3392⟩⟩,⟨⟨(R Z1142 u85 85),Z5647,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z6508,Z1899,Z1899⟩,⟨(R (R Z2677 u114 114) u115 115),Z7072,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3827,Z7723,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z377,Z5071,Z377,Z377⟩,⟨Z1362,Z5849,Z1362,Z1362⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6744 u4 4) u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u121 Z2979 121),Z7321,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z5267,Z679,Z679⟩,⟨Z1511,Z6060,Z1511,Z1511⟩,⟨Z2295,(R (R Z6845 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3180,Z7446,Z3180,Z3180⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5502,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1648 96),Z6312,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6961,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z7566,Z3456,Z3456⟩⟩,⟨⟨Z1192,Z5704,Z1192,Z1192⟩,⟨Z1953,Z6554,Z1953,Z1953⟩,⟨(R (R Z2781 u114 114) u117 117),Z7096,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3876,Z7757,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4779,Z7822,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1232 96),Z5744,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u35 Z1978 35),Z6652,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7134,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z519,Z5142,Z519,Z519⟩,⟨Z1404,Z5879,Z1404,Z1404⟩,⟨(R u74 Z2172 74),(R (R Z6783 u4 4) u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3032,Z7360,Z3032,Z3032⟩⟩,⟨⟨Z741,Z5336,Z741,Z741⟩,⟨(R u96 Z1556 96),Z6120,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R (R Z6873 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3235,Z7495,Z3235,Z3235⟩⟩,⟨⟨Z1037,Z5550,Z1037,Z1037⟩,⟨(R (R Z1759 u97 97) u114 114),Z6380,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z7009,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3596,Z7617,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4915,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨Z1281,Z5773,Z1281,Z1281⟩,⟨(R Z2024 u99 99),Z6704,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2878,Z7159,Z2878,Z2878⟩⟩,⟨⟨(R Z588 u10 10),Z5183,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1431 32),(R (R Z5986 u4 4) u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R (R Z6802 u4 4) u68 68),Z2219,Z2219⟩,⟨Z3077,Z7392,Z3077,Z3077⟩⟩,⟨⟨Z775,Z5413,Z775,Z775⟩,⟨(R u32 Z1582 32),Z6234,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6896,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7524,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1102 21),Z5585,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1858,Z6427,Z1858,Z1858⟩,⟨Z2647,Z7053,Z2647,Z2647⟩,⟨Z3719,Z7707,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z5059,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1338,Z5825,Z1338,Z1338⟩,⟨(R u112 Z2061 112),(R (R Z6729 u4 4) u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z7306,Z2946,Z2946⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5247,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u21 Z1480 21),(R (R Z6024 u4 4) u68 68),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),(R (R Z6832 u4 4) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3132 121),Z7417,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5462,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1632 32),Z6278,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6935,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7551,Z3397,Z3397⟩⟩,⟨⟨(R Z1146 u85 85),Z5651,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6524,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2748,Z7080,Z2748,Z2748⟩,⟨Z3831,Z7727,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z383,Z5091,Z383,Z383⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨(R u121 Z2115 121),(R (R Z6764 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2988,Z7327,Z2988,Z2988⟩⟩,⟨⟨Z695,Z5284,Z695,Z695⟩,⟨(R Z1516 u85 85),Z6074,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2305,(R (R Z6857 u4 4) u68 68),Z2305,Z2305⟩,⟨Z3189,Z7452,Z3189,Z3189⟩⟩,⟨⟨(R u67 Z970 67),Z5507,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1652 96),Z6328,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z6966,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩,⟨⟨(R Z1196 u85 85),Z5712,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1957,Z6564,Z1957,Z1957⟩,⟨(R Z2786 u114 114),Z7103,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3880,Z7762,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3885,Z7799,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u32 Z1203 32),Z5727,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z6612,Z1963,Z1963⟩,⟨Z2807,Z7122,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z497 74),Z5110,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1376,Z5861,Z1376,Z1376⟩,⟨Z2139,(R (R Z6771 u4 4) u68 68),Z2139,Z2139⟩,⟨Z3006,Z7345,Z3006,Z3006⟩⟩,⟨⟨Z706,Z5298,Z706,Z706⟩,⟨(R u32 Z1522 32),Z6088,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R (R Z6862 u4 4) u68 68),Z2312,Z2312⟩,⟨Z3210,Z7473,Z3210,Z3210⟩⟩,⟨⟨Z991,Z5529,Z991,Z991⟩,⟨(R u96 Z1657 96),Z6344,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6985,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4858,Z7830,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1991,Z6670,Z1991,Z1991⟩,⟨Z2852,Z7147,Z2852,Z2852⟩⟩,⟨⟨(R u67 Z543 67),Z5147,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1410,Z5942,Z1410,Z1410⟩,⟨(R u74 Z2182 74),(R (R Z6789 u4 4) u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3044,Z7373,Z3044,Z3044⟩⟩,⟨⟨Z749,Z5372,Z749,Z749⟩,⟨(R u96 Z1561 96),Z6142,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R (R Z6880 u4 4) u68 68),Z2338,Z2338⟩,⟨Z3254,Z7500,Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1044 21),Z5564,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 Z1770 35),Z6389,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2479 112),Z7017,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,Z7625,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5001,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1307,Z5786,Z1307,Z1307⟩,⟨(R Z2029 u99 99),(R (R Z6715 u4 4) u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7165,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u74 Z607 74),Z5191,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1450 96),(R (R Z6000 u4 4) u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,(R (R Z6808 u4 4) u68 68),Z2238,Z2238⟩,⟨Z3103,Z7403,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5423,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z6250,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6918,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3330,Z7540,Z3330,Z3330⟩⟩,⟨⟨Z1133,Z5608,Z1133,Z1133⟩,⟨Z1871,Z6436,Z1871,Z1871⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7061,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3759,Z7713,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z335,Z5064,Z335,Z335⟩,⟨(R u74 Z1347 74),Z5834,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),(R (R Z6735 u4 4) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7313,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5260,Z660,Z660⟩,⟨Z1485,Z6038,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R (R Z6837 u4 4) u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,Z7437,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5478,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z6288,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),Z6949,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7558,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1160 21),Z5679,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1931,Z6541,Z1931,Z1931⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7088,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3861,Z7747,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z4751,Z7807,(R (R Z61 u4 4) u10 10)⟩,⟨(R u32 Z1212 32),Z5733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1969,Z6628,Z1969,Z1969⟩,⟨Z2822,Z7126,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5132,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1385,Z5865,Z1385,Z1385⟩,⟨(R Z2159 u10 10),(R (R Z6775 u4 4) u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7349,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z724,Z5305,Z724,Z724⟩,⟨(R u32 Z1532 32),Z6098,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2317,(R (R Z6866 u4 4) u68 68),Z2317,Z2317⟩,⟨Z3224,Z7486,Z3224,Z3224⟩⟩,⟨⟨Z1016,Z5538,Z1016,Z1016⟩,⟨Z1727,Z6351,Z1727,Z1727⟩,⟨(R u48 Z2465 48),Z6990,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3564,Z7596,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z258,Z4888,Z7846,Z258⟩,⟨Z1250,Z5758,Z1250,Z1250⟩,⟨Z2001,Z6682,Z2001,Z2001⟩,⟨Z2865,Z7152,Z2865,Z2865⟩⟩,⟨⟨(R u67 Z547 67),Z5160,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1418 32),(R (R Z5956 u4 4) u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u35 Z2200 35),(R (R Z6793 u4 4) u68 68),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3055,Z7378,Z3055,Z3055⟩⟩,⟨⟨Z764,Z5381,Z764,Z764⟩,⟨(R u32 Z1575 32),Z6156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,Z6886,Z2342,Z2342⟩,⟨Z3260,Z7516,Z3260,Z3260⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5571,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6408,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),Z7022,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3658,Z7692,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5047,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1322,Z5807,Z1322,Z1322⟩,⟨(R u48 Z2041 48),(R (R Z6720 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7172,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z621,Z5213,Z621,Z621⟩,⟨(R u96 Z1457 96),(R (R Z6008 u4 4) u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R (R Z6813 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z7408,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5439,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z6264,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6925,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,Z7544,Z3337,Z3337⟩⟩,⟨⟨Z1139,Z5628,Z1139,Z1139⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6496,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2674,Z7067,Z2674,Z2674⟩,⟨Z3763,Z7718,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5068,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),Z5846,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2083,(R (R Z6741 u4 4) u68 68),Z2083,Z2083⟩,⟨(R u121 Z2975 121),Z7317,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5264,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1502,Z6050,Z1502,Z1502⟩,⟨(R u112 Z2285 112),(R (R Z6842 u4 4) u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,Z7441,Z3175,Z3175⟩⟩,⟨⟨Z941,Z5484,Z941,Z941⟩,⟨(R u96 Z1645 96),Z6299,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6957,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7563,Z3452,Z3452⟩⟩,⟨⟨Z1173,Z5694,Z1173,Z1173⟩,⟨Z1946,Z6550,Z1946,Z1946⟩,⟨Z2775,Z7092,Z2775,Z2775⟩,⟨Z3873,Z7751,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z4773,Z7816,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1219 32),Z5741,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,Z6644,Z1974,Z1974⟩,⟨(R (R Z2835 u115 115) u117 117),Z7131,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5139,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1398,Z5870,Z1398,Z1398⟩,⟨Z2167,(R (R Z6779 u4 4) u68 68),Z2167,Z2167⟩,⟨(R u121 Z3028 121),Z7354,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z738,Z5311,Z738,Z738⟩,⟨(R u96 Z1546 96),Z6116,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R (R Z6870 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3232,Z7491,Z3232,Z3232⟩⟩,⟨⟨Z1028,Z5543,Z1028,Z1028⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6362,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),Z6995,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,Z7613,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z263,Z4904,Z263,Z263⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5767,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2018,Z6692,Z2018,Z2018⟩,⟨Z2870,Z7156,Z2870,Z2870⟩⟩,⟨⟨(R Z561 u73 73),Z5173,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1425 32),(R (R Z5970 u4 4) u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,(R (R Z6799 u4 4) u68 68),Z2205,Z2205⟩,⟨Z3066,Z7386,Z3066,Z3066⟩⟩,⟨⟨Z772,Z5394,Z772,Z772⟩,⟨(R u32 Z1579 32),Z6164,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2346,Z6893,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7520,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1095,Z5581,Z1095,Z1095⟩,⟨(R u35 Z1824 35),Z6423,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2628,Z7034,Z2628,Z2628⟩,⟨Z3688,Z7696,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z310,Z5056,Z310,Z310⟩,⟨(R Z1333 u10 10),Z5815,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2048 48),(R (R Z6725 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7300,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z634,Z5230,Z634,Z634⟩,⟨(R u21 Z1475 21),(R (R Z6018 u4 4) u68 68),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2253 48),(R (R Z6817 u4 4) u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7413,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z897,Z5453,Z897,Z897⟩,⟨(R u32 Z1628 32),Z6274,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6931,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7548,Z3393,Z3393⟩⟩,⟨⟨(R Z1143 u85 85),Z5648,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6512,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7075,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3828,Z7724,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5072,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1363,Z5851,Z1363,Z1363⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6745 u4 4) u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u121 Z2982 121),Z7322,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨(R Z1513 u85 85),Z6062,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2300,(R (R Z6846 u4 4) u68 68),Z2300,Z2300⟩,⟨Z3181,Z7448,Z3181,Z3181⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5503,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z6320,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6963,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩,⟨⟨Z1193,Z5705,Z1193,Z1193⟩,⟨Z1954,Z6556,Z1954,Z1954⟩,⟨(R (R Z2782 u114 114) u117 117),Z7100,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3877,Z7758,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z4802,Z7823,(R u1 Z201 1)⟩,⟨(R u96 Z1235 96),Z5745,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1980,Z6656,Z1980,Z1980⟩,⟨Z2840,Z7135,Z2840,Z2840⟩⟩,⟨⟨Z522,Z5143,Z522,Z522⟩,⟨Z1406,Z5883,Z1406,Z1406⟩,⟨(R u74 Z2177 74),(R (R Z6785 u4 4) u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3035,Z7361,Z3035,Z3035⟩⟩,⟨⟨Z743,Z5337,Z743,Z743⟩,⟨(R u96 Z1557 96),Z6128,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R (R Z6874 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3236,Z7496,Z3236,Z3236⟩⟩,⟨⟨(R Z1038 u68 68),Z5557,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6382,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z7013,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,Z7618,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z287,Z4916,Z287,Z287⟩,⟨(R u121 Z1284 121),Z5778,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R Z2025 u99 99),Z6708,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2887,Z7161,Z2887,Z2887⟩⟩,⟨⟨(R Z590 u4 4),Z5184,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1432 32),(R (R Z5988 u4 4) u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,(R (R Z6803 u4 4) u68 68),Z2228,Z2228⟩,⟨Z3078,Z7396,Z3078,Z3078⟩⟩,⟨⟨Z777,Z5414,Z777,Z777⟩,⟨(R u96 Z1599 96),Z6236,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6897,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7527,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1103 21),Z5586,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1865 u99 99),Z6428,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2648,Z7054,Z2648,Z2648⟩,⟨Z3724,Z7708,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z5060,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u74 Z1339 74),Z5826,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2064 112),(R (R Z6730 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7307,Z2958,Z2958⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5253,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u21 Z1481 21),(R (R Z6026 u4 4) u68 68),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2260 48),(R (R Z6833 u4 4) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u121 Z3144 121),Z7418,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5463,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1633 32),Z6280,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z6941,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7552,Z3399,Z3399⟩⟩,⟨⟨Z1147,Z5658,Z1147,Z1147⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6528,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2749,Z7082,Z2749,Z2749⟩,⟨Z3832,Z7729,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z401 u68 68),Z5093,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1371,Z5857,Z1371,Z1371⟩,⟨(R u121 Z2121 121),(R (R Z6765 u4 4) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2991,Z7328,Z2991,Z2991⟩⟩,⟨⟨(R Z697 u10 10),Z5287,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1517 u85 85),Z6076,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2306,(R (R Z6858 u4 4) u68 68),Z2306,Z2306⟩,⟨Z3193,Z7466,Z3193,Z3193⟩⟩,⟨⟨(R u67 Z979 67),Z5508,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1653 96),Z6330,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6967,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,Z7584,Z3510,Z3510⟩⟩,⟨⟨(R Z1197 u85 85),Z5714,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1958,Z6566,Z1958,Z1958⟩,⟨Z2787,Z7104,Z2787,Z2787⟩,⟨Z3881,Z7767,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3886,Z7801,(R u1 Z41 1)⟩,⟨(R u32 Z1206 32),Z5728,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1966,Z6616,Z1966,Z1966⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7123,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z498 74),Z5116,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1378,Z5862,Z1378,Z1378⟩,⟨Z2142,(R (R Z6772 u4 4) u68 68),Z2142,Z2142⟩,⟨Z3009,Z7346,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z714 74),Z5302,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1523 32),Z6090,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R (R Z6863 u4 4) u68 68),Z2313,Z2313⟩,⟨Z3211,Z7480,Z3211,Z3211⟩⟩,⟨⟨Z993,Z5531,Z993,Z993⟩,⟨(R u96 Z1658 96),Z6346,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6987,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3540,Z7592,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4865,Z7832,(R u1 Z212 1)⟩,⟨(R u96 Z1244 96),Z5750,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1992,Z6672,Z1992,Z1992⟩,⟨Z2853,Z7149,Z2853,Z2853⟩⟩,⟨⟨Z544,Z5152,Z544,Z544⟩,⟨Z1411,Z5946,Z1411,Z1411⟩,⟨Z2183,(R (R Z6790 u4 4) u68 68),Z2183,Z2183⟩,⟨(R Z3050 u115 115),Z7374,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z761,Z5373,Z761,Z761⟩,⟨Z1570,Z6148,Z1570,Z1570⟩,⟨Z2339,(R (R Z6882 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3255,Z7512,Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1045 21),Z5565,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6396,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5007,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1311,Z5787,Z1311,Z1311⟩,⟨(R u48 Z2035 48),(R (R Z6716 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7166,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R Z616 u68 68),Z5197,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1451 96),(R (R Z6002 u4 4) u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u99 99),(R (R Z6810 u4 4) u68 68),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3104,Z7404,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5427,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z6252,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6919,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,Z7541,Z3331,Z3331⟩⟩,⟨⟨Z1134,Z5616,Z1134,Z1134⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨Z2671,Z7062,Z2671,Z2671⟩,⟨Z3760,Z7714,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5065,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1348,Z5836,Z1348,Z1348⟩,⟨(R u112 Z2073 112),(R (R Z6737 u4 4) u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7314,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5261,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 Z1486 21),Z6042,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2279 112),(R (R Z6838 u4 4) u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7438,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5479,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z6290,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6951,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7559,Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1161 21),Z5681,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1934,Z6542,Z1934,Z1934⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7089,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3862,Z7748,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4757,Z7810,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1215 32),Z5737,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z6632,Z1970,Z1970⟩,⟨Z2823,Z7127,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5133,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1389,Z5866,Z1389,Z1389⟩,⟨(R Z2162 u10 10),(R (R Z6776 u4 4) u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7350,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z735,Z5306,Z735,Z735⟩,⟨(R u32 Z1533 32),Z6100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,(R (R Z6867 u4 4) u68 68),Z2319,Z2319⟩,⟨Z3225,Z7487,Z3225,Z3225⟩⟩,⟨⟨Z1017,Z5539,Z1017,Z1017⟩,⟨Z1730,Z6357,Z1730,Z1730⟩,⟨(R u48 Z2466 48),Z6991,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z259,Z4900,Z7848,Z259⟩,⟨Z1254,Z5759,Z1254,Z1254⟩,⟨Z2006,Z6684,Z2006,Z2006⟩,⟨Z2866,Z7153,Z2866,Z2866⟩⟩,⟨⟨Z548,Z5161,Z548,Z548⟩,⟨(R u32 Z1419 32),(R (R Z5957 u4 4) u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,(R (R Z6795 u4 4) u68 68),Z2201,Z2201⟩,⟨Z3056,Z7379,Z3056,Z3056⟩⟩,⟨⟨Z765,Z5389,Z765,Z765⟩,⟨(R u32 Z1576 32),Z6158,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2343,Z6887,Z2343,Z2343⟩,⟨Z3261,Z7517,Z3261,Z3261⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5574,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6410,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),Z7026,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3660,Z7693,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z300,Z5053,Z300,Z300⟩,⟨Z1325,Z5811,Z1325,Z1325⟩,⟨(R u48 Z2044 48),(R (R Z6721 u4 4) u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7293,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨Z622,Z5217,Z622,Z622⟩,⟨(R u96 Z1458 96),(R (R Z6012 u4 4) u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R Z6814 u4 4) u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,Z7409,Z3115,Z3115⟩⟩,⟨⟨Z883,Z5440,Z883,Z883⟩,⟨(R u96 Z1608 96),Z6268,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6927,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,Z7545,Z3339,Z3339⟩⟩,⟨⟨Z1140,Z5637,Z1140,Z1140⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6504,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7068,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3764,Z7719,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z356,Z5069,Z356,Z356⟩,⟨Z1355,Z5847,Z1355,Z1355⟩,⟨Z2084,(R (R Z6742 u4 4) u68 68),Z2084,Z2084⟩,⟨(R u121 Z2976 121),Z7318,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5265,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1504,Z6052,Z1504,Z1504⟩,⟨(R u112 Z2286 112),(R (R Z6843 u4 4) u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,Z7442,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5487,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1646 96),Z6308,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6958,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z7564,Z3454,Z3454⟩⟩,⟨⟨Z1181,Z5697,Z1181,Z1181⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨Z2776,Z7093,Z2776,Z2776⟩,⟨Z3874,Z7752,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4775,Z7817,(R u1 Z195 1)⟩,⟨(R u32 Z1221 32),Z5742,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,Z6648,Z1976,Z1976⟩,⟨(R (R Z2836 u115 115) u117 117),Z7132,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z512,Z5140,Z512,Z512⟩,⟨Z1400,Z5871,Z1400,Z1400⟩,⟨(R u74 Z2169 74),(R (R Z6780 u4 4) u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z3029 121),Z7355,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z739,Z5312,Z739,Z739⟩,⟨(R u96 Z1547 96),Z6117,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,(R (R Z6871 u4 4) u68 68),Z2330,Z2330⟩,⟨Z3233,Z7493,Z3233,Z3233⟩⟩,⟨⟨Z1030,Z5547,Z1030,Z1030⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6371,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),Z6998,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z4909,Z267,Z267⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5771,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2019,Z6696,Z2019,Z2019⟩,⟨Z2872,Z7157,Z2872,Z2872⟩⟩,⟨⟨Z565,Z5178,Z565,Z565⟩,⟨(R u32 Z1426 32),(R (R Z5974 u4 4) u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2209 35),(R (R Z6800 u4 4) u68 68),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3074,Z7387,Z3074,Z3074⟩⟩,⟨⟨Z773,Z5410,Z773,Z773⟩,⟨(R u32 Z1580 32),Z6166,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2347,Z6894,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7521,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1099 21),Z5582,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1844 u4 4),Z6424,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,⟨Z3708,Z7705,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z320,Z5057,Z320,Z320⟩,⟨Z1335,Z5816,Z1335,Z1335⟩,⟨(R u48 Z2050 48),(R (R Z6726 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 (R u113 Z2939 113) 121),Z7302,(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨Z638,Z5236,Z638,Z638⟩,⟨Z1476,(R (R Z6020 u4 4) u68 68),Z1476,Z1476⟩,⟨(R u48 Z2254 48),(R (R Z6829 u4 4) u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7415,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z900,Z5455,Z900,Z900⟩,⟨(R u32 Z1629 32),Z6276,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6932,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7549,Z3394,Z3394⟩⟩,⟨⟨(R Z1144 u85 85),Z5649,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6516,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2680 u114 114),Z7077,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3829,Z7725,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5077,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1364,Z5853,Z1364,Z1364⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6746 u4 4) u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2984,Z7325,Z2984,Z2984⟩⟩,⟨⟨(R Z692 u10 10),Z5280,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1514 u85 85),Z6064,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2302,(R (R Z6847 u4 4) u68 68),Z2302,Z2302⟩,⟨Z3182,Z7449,Z3182,Z3182⟩⟩,⟨⟨Z967,Z5504,Z967,Z967⟩,⟨(R u96 Z1650 96),Z6322,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6964,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7581,Z3460,Z3460⟩⟩,⟨⟨Z1194,Z5706,Z1194,Z1194⟩,⟨Z1955,Z6558,Z1955,Z1955⟩,⟨(R (R Z2783 u114 114) u117 117),Z7101,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3878,Z7760,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4843,Z7826,(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z5746,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 Z1988 35),Z6660,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2841,Z7136,Z2841,Z2841⟩⟩,⟨⟨Z531,Z5144,Z531,Z531⟩,⟨Z1407,Z5914,Z1407,Z1407⟩,⟨(R u74 Z2178 74),(R (R Z6786 u4 4) u68 68),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u121 Z3037 121),Z7370,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z746,Z5362,Z746,Z746⟩,⟨(R u96 Z1558 96),Z6130,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R (R Z6876 u4 4) u68 68),Z2335,Z2335⟩,⟨Z3248,Z7497,Z3248,Z3248⟩⟩,⟨⟨(R Z1039 u68 68),Z5561,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6384,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z7014,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,Z7619,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z288,Z4926,Z288,Z288⟩,⟨(R u121 Z1287 121),Z5783,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R Z2026 u99 99),Z6710,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2890,Z7162,Z2890,Z2890⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5185,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1440 96),(R (R Z5990 u4 4) u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,(R (R Z6804 u4 4) u68 68),Z2231,Z2231⟩,⟨Z3080,Z7398,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5415,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z6238,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6898,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7529,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1104 21),Z5597,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1866 u68 68) u99 99),Z6429,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7057,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3733,Z7709,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5061,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u74 Z1341 74),Z5827,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2065 112),(R (R Z6732 u4 4) u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7309,Z2959,Z2959⟩⟩,⟨⟨Z647,Z5257,Z647,Z647⟩,⟨Z1482,(R (R Z6028 u4 4) u68 68),Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R (R Z6834 u4 4) u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z3150 121),Z7420,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5464,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1634 32),Z6282,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),Z6944,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7553,Z3432,Z3432⟩⟩,⟨⟨Z1148,Z5661,Z1148,Z1148⟩,⟨Z1924,Z6532,Z1924,Z1924⟩,⟨Z2750,Z7084,Z2750,Z2750⟩,⟨Z3858,Z7731,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z403,Z5097,Z403,Z403⟩,⟨Z1373,Z5858,Z1373,Z1373⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6766 u4 4) u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2998 u114 114),Z7329,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z702 74),Z5288,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1518 u85 85),Z6080,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2307,(R (R Z6859 u4 4) u68 68),Z2307,Z2307⟩,⟨Z3206,Z7469,Z3206,Z3206⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5514,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z6332,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6969,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3512,Z7585,Z3512,Z3512⟩⟩,⟨⟨(R Z1198 u85 85),Z5716,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1959,Z6568,Z1959,Z1959⟩,⟨Z2795,Z7118,Z2795,Z2795⟩,⟨Z3882,Z7768,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4739,Z7802,(R u1 Z42 1)⟩,⟨(R u32 Z1209 32),Z5730,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,Z6620,Z1967,Z1967⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7124,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z501 74),Z5122,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1380,Z5863,Z1380,Z1380⟩,⟨Z2144,(R (R Z6773 u4 4) u68 68),Z2144,Z2144⟩,⟨Z3018,Z7347,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z715 74),Z5303,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1530 32),Z6092,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R (R Z6864 u4 4) u68 68),Z2314,Z2314⟩,⟨Z3222,Z7482,Z3222,Z3222⟩⟩,⟨⟨(R Z1014 u4 4),Z5534,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1712,Z6348,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6988,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3542,Z7593,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4867,Z7834,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1245 96),Z5751,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1993,Z6676,Z1993,Z1993⟩,⟨Z2856,Z7150,Z2856,Z2856⟩⟩,⟨⟨Z545,Z5154,Z545,Z545⟩,⟨Z1412,Z5951,Z1412,Z1412⟩,⟨Z2189,(R (R Z6791 u4 4) u68 68),Z2189,Z2189⟩,⟨Z3052,Z7375,Z3052,Z3052⟩⟩,⟨⟨Z762,Z5374,Z762,Z762⟩,⟨(R u32 Z1573 32),Z6150,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,(R (R Z6883 u4 4) u68 68),Z2340,Z2340⟩,⟨Z3257,Z7514,Z3257,Z3257⟩⟩,⟨⟨(R u21 Z1050 21),Z5569,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6398,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,Z7689,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5020,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1314,Z5788,Z1314,Z1314⟩,⟨(R u48 Z2038 48),(R (R Z6717 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7168,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨(R u96 Z1452 96),(R (R Z6004 u4 4) u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u99 99),(R (R Z6811 u4 4) u68 68),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3105,Z7406,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5429,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z6254,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6921,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,Z7542,Z3333,Z3333⟩⟩,⟨⟨Z1137,Z5623,Z1137,Z1137⟩,⟨Z1886,Z6444,Z1886,Z1886⟩,⟨Z2672,Z7065,Z2672,Z2672⟩,⟨Z3761,Z7715,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5066,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u74 Z1349 74),Z5837,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2074 112),(R (R Z6738 u4 4) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7315,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5262,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1489,Z6046,Z1489,Z1489⟩,⟨(R u112 Z2280 112),(R (R Z6840 u4 4) u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,Z7439,Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5480,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z6294,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6952,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7560,Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1164 21),Z5684,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1943,Z6543,Z1943,Z1943⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7090,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3863,Z7749,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4763,Z7811,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1216 32),Z5738,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z6636,Z1971,Z1971⟩,⟨Z2833,Z7129,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5137,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1395,Z5867,Z1395,Z1395⟩,⟨Z2164,(R (R Z6777 u4 4) u68 68),Z2164,Z2164⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7351,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z736,Z5309,Z736,Z736⟩,⟨(R u32 Z1534 32),Z6108,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R (R Z6868 u4 4) u68 68),Z2326,Z2326⟩,⟨Z3226,Z7488,Z3226,Z3226⟩⟩,⟨⟨Z1019,Z5540,Z1019,Z1019⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6359,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2467 48),Z6993,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3572,Z7608,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z4902,Z7852,Z261⟩,⟨Z1255,Z5764,Z1255,Z1255⟩,⟨Z2007,Z6686,Z2007,Z2007⟩,⟨Z2867,Z7154,Z2867,Z2867⟩⟩,⟨⟨(R u67 Z556 67),Z5164,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1420 32),(R (R Z5958 u4 4) u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u35 Z2203 35),(R (R Z6796 u4 4) u68 68),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3060,Z7380,Z3060,Z3060⟩⟩,⟨⟨Z769,Z5391,Z769,Z769⟩,⟨(R u32 Z1577 32),Z6160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2344,Z6890,Z2344,Z2344⟩,⟨Z3262,Z7518,Z3262,Z3262⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5576,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1818,Z6420,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7029,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3672,Z7694,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z308,Z5054,Z308,Z308⟩,⟨(R Z1328 u10 10),Z5813,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2045 48),(R (R Z6723 u4 4) u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7296,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z628,Z5224,Z628,Z628⟩,⟨Z1466,(R (R Z6014 u4 4) u68 68),Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R (R Z6815 u4 4) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,Z7410,Z3121,Z3121⟩⟩,⟨⟨Z894,Z5441,Z894,Z894⟩,⟨Z1624,Z6270,Z1624,Z1624⟩,⟨(R u112 Z2377 112),Z6929,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,Z7546,Z3341,Z3341⟩⟩,⟨⟨Z1141,Z5643,Z1141,Z1141⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6506,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7071,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3826,Z7720,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z357,Z5070,Z357,Z357⟩,⟨Z1360,Z5848,Z1360,Z1360⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6743 u4 4) u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u121 Z2978 121),Z7319,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨Z1508,Z6058,Z1508,Z1508⟩,⟨(R u112 Z2287 112),(R (R Z6844 u4 4) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,Z7443,Z3179,Z3179⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5501,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1647 96),Z6310,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6960,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7565,Z3455,Z3455⟩⟩,⟨⟨Z1184,Z5701,Z1184,Z1184⟩,⟨Z1951,Z6553,Z1951,Z1951⟩,⟨Z2780,Z7094,Z2780,Z2780⟩,⟨Z3875,Z7753,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z4778,Z7818,(R u1 Z199 1)⟩,⟨(R u96 Z1229 96),Z5743,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6650,Z1977,Z1977⟩,⟨(R Z2838 u115 115),Z7133,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z518,Z5141,Z518,Z518⟩,⟨Z1401,Z5872,Z1401,Z1401⟩,⟨(R u74 Z2171 74),(R (R Z6782 u4 4) u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3031,Z7359,Z3031,Z3031⟩⟩,⟨⟨Z740,Z5330,Z740,Z740⟩,⟨(R u96 Z1548 96),Z6119,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,(R (R Z6872 u4 4) u68 68),Z2331,Z2331⟩,⟨Z3234,Z7494,Z3234,Z3234⟩⟩,⟨⟨(R Z1036 u68 68),Z5548,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1749,Z6372,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z7000,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3595,Z7616,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z268 u134 134),Z4910,(R Z268 u134 134),(R Z268 u134 134)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5772,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2023,Z6700,Z2023,Z2023⟩,⟨Z2873,Z7158,Z2873,Z2873⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5181,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u32 Z1430 32),(R (R Z5978 u4 4) u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,(R (R Z6801 u4 4) u68 68),Z2212,Z2212⟩,⟨Z3075,Z7389,Z3075,Z3075⟩⟩,⟨⟨Z774,Z5411,Z774,Z774⟩,⟨(R u32 Z1581 32),Z6168,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6895,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7523,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1101 21),Z5584,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1856,Z6425,Z1856,Z1856⟩,⟨Z2646,Z7036,Z2646,Z2646⟩,⟨Z3710,Z7706,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z5058,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R u74 Z1336 74),Z5824,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2058 112),(R (R Z6728 u4 4) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2942 121),Z7304,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5242,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u21 Z1477 21),(R (R Z6022 u4 4) u68 68),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2255 48),(R (R Z6831 u4 4) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7416,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5459,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1631 32),Z6277,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6933,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7550,Z3395,Z3395⟩⟩,⟨⟨(R Z1145 u85 85),Z5650,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6520,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2734,Z7078,Z2734,Z2734⟩,⟨Z3830,Z7726,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z382,Z5083,Z382,Z382⟩,⟨Z1369,Z5855,Z1369,Z1369⟩,⟨Z2110,(R (R Z6747 u4 4) u68 68),Z2110,Z2110⟩,⟨Z2985,Z7326,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u10 10),Z5281,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1515,Z6070,Z1515,Z1515⟩,⟨Z2303,(R (R Z6856 u4 4) u68 68),Z2303,Z2303⟩,⟨Z3184,Z7450,Z3184,Z3184⟩⟩,⟨⟨(R u67 Z968 67),Z5505,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1651 96),Z6324,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6965,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7582,Z3462,Z3462⟩⟩,⟨⟨(R Z1195 u85 85),Z5707,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1956,Z6560,Z1956,Z1956⟩,⟨(R (R Z2785 u114 114) u117 117),Z7102,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3879,Z7761,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4848,Z7828,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1238 96),Z5747,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1989 35),Z6664,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2843,Z7145,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5145,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1408,Z5922,Z1408,Z1408⟩,⟨(R u74 Z2180 74),(R (R Z6787 u4 4) u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z3038 121),Z7371,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z747,Z5368,Z747,Z747⟩,⟨(R u96 Z1559 96),Z6138,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,(R (R Z6877 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3251,Z7498,Z3251,Z3251⟩⟩,⟨⟨(R Z1040 u68 68),Z5562,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6385,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7015,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3616,Z7620,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z289,Z4932,Z289,Z289⟩,⟨(R u121 Z1293 121),Z5784,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2027,Z6712,Z2027,Z2027⟩,⟨Z2891,Z7163,Z2891,Z2891⟩⟩,⟨⟨(R u74 Z594 74),Z5186,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1444 96),(R (R Z5992 u4 4) u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u99 99),(R (R Z6805 u4 4) u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3092,Z7400,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5416,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z6241,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6899,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7530,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1105 21),Z5603,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1869 u68 68) u99 99),Z6432,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7058,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3741,Z7711,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5062,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1342,Z5832,Z1342,Z1342⟩,⟨(R u112 Z2067 112),(R (R Z6733 u4 4) u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7310,Z2962,Z2962⟩⟩,⟨⟨Z648,Z5258,Z648,Z648⟩,⟨(R u21 Z1483 21),Z6030,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2269 112),(R (R Z6835 u4 4) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),Z7422,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z920,Z5470,Z920,Z920⟩,⟨(R u32 Z1636 32),Z6284,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6946,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7555,Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1149 21),Z5662,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1927,Z6538,Z1927,Z1927⟩,⟨Z2754,Z7085,Z2754,Z2754⟩,⟨Z3859,Z7741,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5100,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1374,Z5859,Z1374,Z1374⟩,⟨Z2136,(R (R Z6768 u4 4) u68 68),Z2136,Z2136⟩,⟨Z2999,Z7331,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z703 74),Z5291,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1520 32),Z6084,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2309,(R (R Z6860 u4 4) u68 68),Z2309,Z2309⟩,⟨Z3207,Z7471,Z3207,Z3207⟩⟩,⟨⟨Z989,Z5519,Z989,Z989⟩,⟨(R u96 Z1655 96),Z6336,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6982,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3514,Z7586,Z3514,Z3514⟩⟩,⟨⟨Z1199,Z5720,Z1199,Z1199⟩,⟨Z1960,Z6604,Z1960,Z1960⟩,⟨Z2796,Z7120,Z2796,Z2796⟩,⟨Z3883,Z7797,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35261 ok35261)
