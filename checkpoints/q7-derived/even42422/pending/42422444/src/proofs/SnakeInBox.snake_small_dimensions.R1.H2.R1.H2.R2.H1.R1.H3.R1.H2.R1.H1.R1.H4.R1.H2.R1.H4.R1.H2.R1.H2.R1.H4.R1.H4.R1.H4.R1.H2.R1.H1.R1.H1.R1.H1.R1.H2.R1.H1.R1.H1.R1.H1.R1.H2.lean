import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26879 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 963862685005930536) (lf 548875) (lf 548875)) (node (lf 12819226767) (lf 9002902897670079692812) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 8560036932408750424090) (lf 5436465169) (lf 5436465169)) (lf 1121531562716496056)) (node (node (lf 112711552966797) (lf 1080983764853276739) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 91268994875406) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 9224263839749136498724) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 1261056277933662230) (lf 7748308125674411048968) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1548465) (lf 134150754304026) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 8560199085085080240196) (lf 14832853197) (lf 14832853197)) (lf 3293509)) (node (node (lf 95119098552453) (lf 78074720927756) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 6125012669280108625942) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 135254024044626) (lf 68727060930667) (lf 68727060930667)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 819750794189783086) (lf 13355786375) (lf 13355786375)) (node (lf 11879686289) (lf 134149814779916) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 8707755000186771390490) (lf 1728595) (lf 1728595)) (lf 1144052860663316666)) (node (node (lf 9961593097067841052682) (lf 8043591150937750011934) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124059) (lf 9002902898769591320590) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 9003074047650059616292) (lf 5973401625) (lf 5973401625)) (lf 3522841)) (node (node (lf 50031738707979) (lf 8560027915313891016712) (lf 50031738707979) (lf 50031738707979)) (node (lf 14295867589) (lf 115459861659686) (lf 14295867589) (lf 14295867589)) (node (lf 14967070935) (lf 135253084520516) (lf 14967070935) (lf 14967070935)) (lf 3342667)) (node (node (lf 1384489) (lf 135249326424076) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 9002749780780306956310) (lf 119860593524939) (lf 119860593524939)) (lf 1974385) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 900819985864613942) (lf 110511187370117) (lf 110511187370117)) (node (lf 103366442524836) (lf 5682272792713718054926) (lf 103366442524836) (lf 103366442524836)) (node (lf 51132995625029) (lf 9076843004048964386842) (lf 51132995625029) (lf 51132995625029)) (lf 1139544861982818492)) (node (node (lf 10035389090457605750796) (lf 8855392028460266979400) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4094074909) (lf 9076842997451894620174) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 8560181054193896308774) (lf 52232909905947) (lf 52232909905947)) (lf 3309861)) (node (node (lf 51129237069837) (lf 9224254817156718952456) (lf 51129237069837) (lf 51129237069837)) (node (lf 113263121064070) (lf 115462009143366) (lf 113263121064070) (lf 113263121064070)) (node (lf 122060556402896) (lf 9003056051943247773766) (lf 122060556402896) (lf 122060556402896)) (lf 3490135)) (node (node (lf 128104447402121) (lf 7305604284502109274124) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 7748542320551616135190) (lf 130305886871749) (lf 130305886871749)) (lf 1675405039931916340) (lf 837753098071392280))) (node (node (node (lf 1155085) (lf 1117002666804314179) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8707556835206096961550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 9002758795676143108132) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 1252030385236410391) (lf 78074452492296) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341871) (lf 115458787917846) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 127554489745446) (lf 138003407855819) (lf 138003407855819)) (lf 3522871)) (node (node (lf 10551960982613777399822) (lf 9003074032256896827400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119310502125765) (lf 1720402) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 9076843030437243453514) (lf 66528037642281) (lf 66528037642281)) (lf 3178857)) (node (node (lf 11879686309) (lf 7453232280287582666764) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 135249997512726) (lf 114912858300559) (lf 114912858300559)) (lf 136356019486902) (lf 900806791725080606)))) (node (node (node (node (lf 1204359) (lf 1144006672785104936) (lf 1204359) (lf 1204359)) (node (lf 3288719401) (lf 8707773006888699510796) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 9224119719063502241818) (lf 5436416017) (lf 5436416017)) (lf 69827377979451)) (node (node (lf 918828892453732493) (lf 1144046255204073539) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 7748515294555805351950) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 111061680865316) (lf 135804116164807) (lf 135804116164807)) (lf 3244303)) (node (node (lf 119309428007063) (lf 6051225685288554807304) (lf 119309428007063) (lf 119309428007063)) (node (lf 581699) (lf 107763145932836) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 9076707919149887209540) (lf 16980353237) (lf 16980353237)) (lf 3260743)) (node (node (lf 1368103) (lf 82472767504396) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 8559982887014198624278) (lf 50032947060747) (lf 50032947060747)) (node (lf 68726792478765) (lf 134155988795496) (lf 68726792478765) (lf 68726792478765)) (lf 3277175))) (node (node (node (lf 11208417415) (lf 963865983540813870) (lf 11208417415) (lf 11208417415)) (node (lf 16174686353) (lf 84671925010446) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157712302146) (lf 9224263834251578359834) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 68727732084845)) (node (node (lf 113809185431687) (lf 9297978760649094119464) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107355) (lf 111060204470286) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 135250937036836) (lf 8120901657) (lf 8120901657)) (lf 3293467)) (node (node (lf 10404369013426501148682) (lf 7305658325498614562824) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 134151559610406) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 8707773038774536716358) (lf 14967038159) (lf 14967038159)) (lf 3359055)) (node (node (lf 57727112241189) (lf 6124994649384040972300) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9002758787979561713686) (lf 1679437) (lf 1679437)) (lf 132506990739664) (lf 711647910458277904))) (node (node (node (lf 7379382255801213173892) (lf 963870381587324982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134153036538020) (lf 8559964868217642598414) (lf 134153036538020) (lf 134153036538020)) (node (lf 12544308438262711230546) (lf 9076861018447473901594) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1720444884563509310)) (node (node (lf 936828446616682632) (lf 7305541231908302716936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685107357) (lf 9076861011850404134926) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 7748542329347709157414) (lf 67626072629275) (lf 67626072629275)) (lf 3260711)) (node (node (lf 103914386186381) (lf 9002902895471056437256) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 134153707094086) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007273) (lf 135253218738246) (lf 2007273) (lf 2007273)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 8707556834106585333772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 9002920917566147346454) (lf 130305886871693) (lf 130305886871693)) (lf 1135043461982617780) (lf 756690503801831452))) (node (node (node (lf 42334217707533) (lf 1117004865827602499) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642742935) (lf 7231862345302922264590) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 7453367401470543560740) (lf 52232641470535) (lf 52232641470535)) (lf 3326211)) (node (node (lf 87421443301523) (lf 84671522357256) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325087) (lf 134150485868566) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 9076861025044543668262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935)) (node (node (lf 105014031999119) (lf 137448081276936) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614601) (lf 1900648) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598065704) (lf 134153975529546) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506539)) (node (node (lf 11611185293) (lf 91268860657676) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 7305649328194964455450) (lf 122609439694991) (lf 122609439694991)) (lf 66528440295513) (lf 963857187447791646)))) (node (node (node (node (lf 13221568645) (lf 900814488306475052) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 8560235083095773691916) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 8560172040397571784730) (lf 16174948559) (lf 16174948559)) (lf 13946306041455445885018)) (node (node (lf 25840603766799) (lf 7527091316375616405520) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622839) (lf 9002893891570336563214) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 8560235096289913225252) (lf 122609976533143) (lf 122609976533143)) (lf 3211543)) (node (node (lf 118759605084296) (lf 8559982879317617229832) (lf 118759605084296) (lf 118759605084296)) (node (lf 46734412161093) (lf 127554355527716) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 9002956971651933814852) (lf 16980353181) (lf 16980353181)) (lf 3424585)) (node (node (lf 161631833538599) (lf 107761535320076) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829174300683) (lf 9224065673668950442006) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722466349) (lf 135255768875116) (lf 62129722466349) (lf 62129722466349)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 1135002771931029550) (lf 22541666230281) (lf 22541666230281)) (node (lf 20535787572) (lf 108861181181966) (lf 20535787572) (lf 20535787572)) (node (lf 120410819158163) (lf 8707809043382299934746) (lf 120410819158163) (lf 120410819158163)) (lf 139105067245805)) (node (node (lf 783713206245908614) (lf 7822320301741961707564) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16845856923) (lf 8560235084195285319694) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 8560172046994641551398) (lf 14564384921) (lf 14564384921)) (lf 3522845)) (node (node (lf 120407194820755) (lf 8707610875103090622472) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762355195970) (lf 111063828348996) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14966972575) (lf 9224281872839343685702) (lf 14966972575) (lf 14966972575)) (lf 3277139)) (node (node (lf 57727112224777) (lf 8559964867118130970636) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 107762206408726) (lf 59928551710733) (lf 59928551710733)) (lf 1085497268139327664) (lf 918813493921603600))) (node (node (node (lf 7379454317793767399556) (lf 954865381221621818) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825655831) (lf 9076473702282449567758) (lf 3825655831) (lf 3825655831)) (node (lf 121510330785989) (lf 137449289236506) (lf 121510330785989) (lf 121510330785989)) (lf 140204511576254)) (node (node (lf 10403111059) (lf 5534662808028219293704) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 137448483930126) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 9002920926362240368678) (lf 121510733439131) (lf 121510733439131)) (lf 3391789)) (node (node (lf 990895282651873420) (lf 9002920909869565952008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259986953) (lf 127556905664586) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941701) (lf 8560235117180634153034) (lf 1941701) (lf 1941701)) (lf 3514795)) (node (node (lf 12550791341) (lf 9224065668171392303116) (lf 12550791341) (lf 12550791341)) (node (lf 8707800064226900869260) (lf 8707809041183276679190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1684415537923154006) (lf 954848888547205148))) (node (node (node (lf 9887797121271134814221) (lf 1135020364117164099) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 855785096552431766) (lf 8560027918612425900046) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003799) (lf 9224254832549881741348) (lf 65426781003799) (lf 65426781003799)) (lf 3514795)) (node (node (lf 118208171532423) (lf 111059801817096) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 91269800181786) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 9076897053841562697766) (lf 6241869901) (lf 6241869901)) (lf 3473729)) (node (node (lf 999903581552427150) (lf 5534662810227242549260) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 119310502109321) (lf 1933420) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 9224480033421971603530) (lf 132506789159081) (lf 132506789159081)) (lf 3285391)) (node (node (lf 15906218125) (lf 7453367388276404027404) (lf 15906218125) (lf 15906218125)) (node (lf 936862535504150670) (lf 8707601877799440515098) (lf 936862535504150670) (lf 936862535504150670)) (lf 13872496542763149099064) (lf 1144001175226966046)))) (node (node (node (node (lf 882795696314450053) (lf 1080958476085649452) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702697) (lf 127552744914956) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 9076680874462378754074) (lf 14027432081) (lf 14027432081)) (lf 139105067032763)) (node (node (lf 43432789794827) (lf 6862999529118679597084) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524441) (lf 7748524301755060109326) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 8707908128071660404772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 50031738724379) (lf 6125057697579801018376) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857246274) (lf 137449960325156) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6376054863) (lf 9076843027138708570180) (lf 6376054863) (lf 6376054863)) (lf 3162443)) (node (node (lf 100067236446375) (lf 127552744914956) (lf 100067236446375) (lf 100067236446375)) (node (lf 99740291179273090748661770) (lf 7748371183765775745046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845393964) (lf 135256305746036) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3244411))) (node (node (node (lf 1188989886728896521) (lf 918833285130903604) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7852204085) (lf 129751902421006) (lf 7852204085) (lf 7852204085)) (node (lf 119860996235410) (lf 9224317877447106904090) (lf 119860996235410) (lf 119860996235410)) (lf 1139548161054703836)) (node (node (lf 1187857) (lf 8043618184630142189620) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 9224317870850037137422) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 9076680881059448520742) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 981886983952629915) (lf 7305793433487435923464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 118210990497927) (lf 1605700) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 9002956972751445442630) (lf 1827025) (lf 1827025)) (lf 3473749)) (node (node (lf 92919941079177) (lf 9224047653772882788364) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 7453376400973216923670) (lf 114912724082885) (lf 114912724082885)) (lf 66528305913909) (lf 1143993478645571600))) (node (node (node (lf 1812062219) (lf 1135009369000796218) (lf 1812062219) (lf 1812062219)) (node (lf 3691307031) (lf 7231817309306648477710) (lf 3691307031) (lf 3691307031)) (node (lf 1098999269854716114) (lf 7453232293481722200100) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3195139)) (node (node (lf 1237015) (lf 7305550239107557474312) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 90170020102166) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 115459861659686) (lf 138003676356819) (lf 138003676356819)) (lf 3195187)) (node (node (lf 52228882915343) (lf 127552476479496) (lf 52228882915343) (lf 52228882915343)) (node (lf 99135754491495030974873608) (lf 135253487173706) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1613989) (lf 9076743951245441122378) (lf 1613989) (lf 1613989)) (lf 3228003)) (node (node (lf 1523886) (lf 8707601870102859120652) (lf 1523886) (lf 1523886)) (node (lf 1695823) (lf 9003056025554968707094) (lf 1695823) (lf 1695823)) (lf 136905775308983) (lf 756691603313459230))) (node (node (node (lf 112711552868493) (lf 1144030862041055299) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220062870) (lf 9076536752677232869390) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215052822) (lf 8707755005684329529380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293449)) (node (node (lf 7896026205551489900690) (lf 1114120) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 115459056353306) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 108864805060676) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 160531650773029) (lf 7231763265011608305676) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262138234951729288) (lf 2048122) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 9224416987425234813010) (lf 7315742795) (lf 7315742795)) (lf 3482023)) (node (node (lf 11879702695) (lf 7453376395475658784780) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 9224110711864247484442) (lf 1712209) (lf 1712209)) (lf 136905775456473) (lf 900812289283219496))))) (node (node (node (node (node (lf 17314627594) (lf 1080956277062393896) (lf 17314627594) (lf 17314627594)) (node (lf 105015105872015) (lf 9076689873965052117004) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 8707610884998695272474) (lf 5436448841) (lf 5436448841)) (lf 1121530463204868280)) (node (node (lf 774704907479523460) (lf 1144034160575987779) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825639449) (lf 9002758783581515202574) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 7748542328248197529636) (lf 135804250415255) (lf 135804250415255)) (lf 3293453)) (node (node (lf 10330573028832560988168) (lf 8559964864919107715080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515697) (lf 135250265948186) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 8707773037675025088580) (lf 16980353243) (lf 16980353243)) (lf 3342661)) (node (node (lf 11611218085) (lf 9002650696090946486284) (lf 11611218085) (lf 11611218085)) (node (lf 58829174317131) (lf 7231817313704694988822) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722712141) (lf 137453047332946) (lf 62129722712141) (lf 62129722712141)) (lf 3342709))) (node (node (node (lf 10134610055) (lf 837765192699297838) (lf 10134610055) (lf 10134610055)) (node (lf 16174686381) (lf 135249326424076) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 108861986488346) (lf 50033618231379) (lf 50033618231379)) (lf 138555311210682)) (node (node (lf 9961593105863934074890) (lf 7896026205547059920926) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228341787) (lf 7748542316153569624078) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 9076861023945032040484) (lf 5973385289) (lf 5973385289)) (lf 3195163)) (node (node (lf 10404224882845128286218) (lf 90169080578056) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 13758931077) (lf 127554489745446) (lf 13758931077) (lf 13758931077)) (node (lf 14967070927) (lf 137452107808836) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 26940786663461) (lf 137448349712396) (lf 26940786663461) (lf 26940786663461)) (node (lf 13826097355) (lf 9224110709665224228886) (lf 13826097355) (lf 13826097355)) (lf 1657386792527724592) (lf 3506557))) (node (node (node (lf 110512261111941) (lf 918834384642531382) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098981675520925860) (lf 6051207674188580175886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9224416956638909235226) (lf 64327135158341) (lf 64327135158341)) (lf 2089087)) (node (node (lf 10035389090457605734408) (lf 9298113886230101524552) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8389107741) (lf 9224416950041839468558) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 8707755006783841157158) (lf 67626072694859) (lf 67626072694859)) (lf 3326245)) (node (node (lf 1279072875734867994) (lf 7748524298456525225992) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 117661167575174) (lf 127556637229126) (lf 117661167575174) (lf 117661167575174)) (node (lf 876611) (lf 129755660517446) (lf 876611) (lf 876611)) (lf 3359067)) (node (node (lf 97318121808009) (lf 7453178237092054122508) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 8560199059796312801302) (lf 112713566560397) (lf 112713566560397)) (lf 1675407238955171892) (lf 900803493190197272))) (node (node (node (lf 42334217674763) (lf 1135017065582231619) (lf 42334217674763) (lf 42334217674763)) (node (lf 101717107859607) (lf 84671925010446) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 9076545771971115532324) (lf 48934106587207) (lf 48934106587207)) (lf 3285391)) (node (node (lf 1252047977422454807) (lf 9002650693891923230728) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341855) (lf 127553416003606) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 9003056034351061729318) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 10551960982613777367054) (lf 9224434961141814099976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147973) (lf 134154512400466) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 129755928952906) (lf 62129453998121) (lf 62129453998121)) (lf 3211625)) (node (node (lf 11879686285) (lf 7748380185467472363532) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 137449020801046) (lf 114912858267791) (lf 114912858267791)) (lf 139654554370230) (lf 918821190502998046)))) (node (node (node (node (lf 9798992004) (lf 810742495423397932) (lf 9798992004) (lf 9798992004)) (node (lf 3288703017) (lf 111060070252556) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 7305793443383040573466) (lf 7583965201) (lf 7583965201)) (lf 68727732002875)) (node (node (lf 918828892453707908) (lf 1135043453861691459) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 8560172033800502018062) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 9002920925262728740900) (lf 118211661586583) (lf 118211661586583)) (lf 3293455)) (node (node (lf 119309428007049) (lf 6125012661583527231496) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 108862657576996) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 9224281871739832057924) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 1324087980348211239) (lf 84671790792716) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 58829040082955) (lf 8707556839604143472662) (lf 58829040082955) (lf 58829040082955)) (node (lf 59930564993069) (lf 135255500439656) (lf 59930564993069) (lf 59930564993069)) (lf 3342711))) (node (node (node (lf 13355901063) (lf 981880382318731310) (lf 13355901063) (lf 13355901063)) (node (lf 3959873589) (lf 90169483231246) (lf 3959873589) (lf 3959873589)) (node (lf 1522266157846519874) (lf 111061009776666) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 14020088513050675216444)) (node (node (lf 113811198713999) (lf 7822230229749414133804) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845873339) (lf 9002920913168100835342) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 137449960325156) (lf 14564384981) (lf 14564384981)) (lf 3391773)) (node (node (lf 102814874558611) (lf 7453232278088559411208) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 135251071254566) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 111063962566726) (lf 17114587351) (lf 17114587351)) (lf 3162451)) (node (node (lf 57727112241161) (lf 7305586270103599759372) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 7305793441184017317910) (lf 44535388921925) (lf 44535388921925)) (lf 132506990739632) (lf 756683906732064784))) (node (node (node (lf 7379454313395251101828) (lf 1116992771199623222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1098981675520925860) (lf 8707538820807587446798) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230532) (lf 9224434971037418749978) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204578889919)) (node (node (lf 936845489248256140) (lf 7748263089678137262088) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16980091067) (lf 9224434964440348983310) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 8560199068592405823526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863)) (node (node (lf 121506572230797) (lf 7748542312855034740744) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 135253218738246) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908933) (lf 137452242026566) (lf 1908933) (lf 1908933)) (lf 3440993)) (node (node (lf 8560118005452542083208) (lf 84671790792716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724033677) (lf 9076707893861119770646) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511255) (lf 783712101566103580))) (node (node (node (lf 9887652997286160605194) (lf 1135019264605519939) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135802505322663) (lf 7305649321597894688782) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 8560172045895129923620) (lf 52232641470487) (lf 52232641470487)) (lf 3350935)) (node (node (lf 118207768879251) (lf 90169080578056) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325179) (lf 135249997512726) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 134151559610406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375425)) (node (node (lf 999886538786652302) (lf 9076897037348888281096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668906183) (lf 134155988795496) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016073) (lf 135253487173706) (lf 16712016073) (lf 16712016073)) (lf 3178861)) (node (node (lf 15906218149) (lf 9076545758776975998988) (lf 15906218149) (lf 15906218149)) (node (lf 122609439662223) (lf 7453223280784909303834) (lf 122609439662223) (lf 122609439662223)) (lf 13872496543863466164312) (lf 1080950779504255006)))) (node (node (node (node (lf 11074117765) (lf 918828887084392492) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 115458116829196) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 8707745992987516633114) (lf 14027448465) (lf 14027448465)) (lf 13946297033705294348346)) (node (node (lf 43432789811215) (lf 8855256889685120040976) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622761) (lf 9076680867865308987406) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 115459727441956) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 1269787) (lf 8707556831907562078216) (lf 1269787) (lf 1269787)) (node (lf 11953868503918762827842) (lf 129753378816036) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376087639) (lf 9224317900536851087428) (lf 6376087639) (lf 6376087639)) (lf 3457353)) (node (node (lf 100617059377319) (lf 108861046964236) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979607051) (lf 7231862349700968775702) (lf 58829979607051) (lf 58829979607051)) (node (lf 68726792233005) (lf 137454792163436) (lf 68726792233005) (lf 68726792233005)) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 1144009971319988270) (lf 40133852274697) (lf 40133852274697)) (node (lf 20535787574) (lf 111060204470286) (lf 20535787574) (lf 20535787574)) (node (lf 119861130461395) (lf 115459056353306) (lf 119861130461395) (lf 119861130461395)) (lf 139105067245789)) (node (node (lf 927828394321764486) (lf 9150539918246993887276) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1126004373065261210) (lf 8707809036785230168078) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 8707745999584586399782) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 120409073901723) (lf 91268592222216) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762757849154) (lf 115461874925636) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1585318752055656528) (lf 8560235114981610897478) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3293523)) (node (node (lf 89464347826477860678582280) (lf 82472767504396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551661581) (lf 9002893895968383074326) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 927820693310562320))) (node (node (node (lf 1006739467) (lf 963872580610580538) (lf 1006739467) (lf 1006739467)) (node (lf 4228309031) (lf 9224047654872394416142) (lf 4228309031) (lf 4228309031)) (node (lf 134705007206611) (lf 9076897047244492931098) (lf 134705007206611) (lf 134705007206611)) (lf 140204243140798)) (node (node (lf 14161207443) (lf 5682236760618164142088) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 9076897040647423164430) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 9076707902657212792870) (lf 138003542139083) (lf 138003542139083)) (lf 3457325)) (node (node (lf 120958896808076) (lf 8560235080896750436360) (lf 120958896808076) (lf 120958896808076)) (node (lf 57729796874309) (lf 129755928952906) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941669) (lf 8707809069770579001418) (lf 1941669) (lf 1941669)) (lf 3539297)) (node (node (lf 12483674284) (lf 7231862344203410636812) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132620) (lf 115458787917846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1684412239320891446) (lf 963856087936163868))) (node (node (node (lf 95117487743109) (lf 1144027563506122819) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974287311014) (lf 8707601871202370748430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 7453376408669798318116) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 118209782210711) (lf 115457848393736) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 107762474844186) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 7453376426261984362564) (lf 8389369947) (lf 8389369947)) (lf 3506497)) (node (node (lf 1351717) (lf 5682236762817187397644) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 134156257230956) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 8707908153360427843666) (lf 136904835670185) (lf 136904835670185)) (lf 3375473)) (node (node (lf 8707709976289488437388) (lf 7748515293456293724172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480378728590) (lf 90170288537626) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905775554793) (lf 774711499381112872)))) (node (node (node (node (lf 9597689991) (lf 1116987273641484332) (lf 9597689991) (lf 9597689991)) (node (lf 11879702673) (lf 9003056020057410568204) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 9224254827052323602458) (lf 16174948553) (lf 16174948553)) (lf 140204578660539)) (node (node (lf 43433863536651) (lf 8043591149838238384156) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622825) (lf 8560181040999756775438) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 127554355527716) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 32437673615371) (lf 7231862342004387381256) (lf 32437673615371) (lf 32437673615371)) (node (lf 117111747322053) (lf 107763280150566) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 9224416979728653418564) (lf 8523604055) (lf 8523604055)) (lf 3195211)) (node (node (lf 95668787273862) (lf 129751768203276) (lf 95668787273862) (lf 95668787273862)) (node (lf 99740291233316286277107722) (lf 8560027923010472411158) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507057627309) (lf 137455329034356) (lf 132507057627309) (lf 132507057627309)) (lf 3277179))) (node (node (node (lf 1188989886728962057) (lf 1080962874132160564) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094074917) (lf 1163278) (lf 4094074917) (lf 4094074917)) (node (lf 119861130453138) (lf 8707908122574102265882) (lf 119861130453138) (lf 119861130453138)) (lf 1139548161054703804)) (node (node (lf 9346855575561) (lf 7896161325630509187124) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124061) (lf 8707908115977032499214) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 9224254833649393369126) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 981886983818403986) (lf 8560172030501967134728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 118211393151111) (lf 134153572876356) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 9224317901636362715206) (lf 1810649) (lf 1810649)) (lf 3490133)) (node (node (lf 128104984289447) (lf 6051225687487578062860) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 8560181045397803286550) (lf 130306155323595) (lf 130306155323595)) (lf 68727329169461) (lf 756688304778575896))) (node (node (node (lf 5033287691) (lf 1144016568389754938) (lf 5033287691) (lf 5033287691)) (node (lf 7986405415) (lf 7305604285601620901902) (lf 7986405415) (lf 7986405415)) (node (lf 1098997070630109380) (lf 7748380198661611896868) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3219847)) (node (node (lf 30238650343447) (lf 7453124191697502322696) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 107762206408726) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 9002956955159259398182) (lf 122610245066907) (lf 122610245066907)) (lf 3277107)) (node (node (lf 34636696838159) (lf 9003056017858387312648) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877768) (lf 137452510462026) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1099008067021340836) (lf 8707908148962381332554) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3260771)) (node (node (lf 1417261) (lf 90169349013516) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 129752439291926) (lf 43435743043599) (lf 43435743043599)) (lf 140204310192311) (lf 783713201077731358))) (node (node (node (lf 95118293049477) (lf 1080981565829988419) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515577) (lf 9224110705267177717774) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 108862657576996) (lf 119311441748167) (lf 119311441748167)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 134149546344456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564857) (lf 127553684439066) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 9002902928456405270596) (lf 8389369933) (lf 8389369933)) (lf 3195205)) (node (node (lf 160532187643941) (lf 7305550241306580729868) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262142083443769480) (lf 135256305746036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255266891) (lf 129756465823826) (lf 8255266891) (lf 8255266891)) (lf 3506545)) (node (node (lf 11879702671) (lf 7748524300655548481548) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 7231871359099246788634) (lf 5436465229) (lf 5436465229)) (lf 136905641107641) (lf 918826688061136936))))) (node (node (node (node (node (lf 1106053) (lf 1116985074618228776) (lf 1106053) (lf 1106053)) (node (lf 855780697969049742) (lf 7748542315054057996300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 91269800181786) (lf 7583965261) (lf 7583965261)) (lf 2056315)) (node (node (lf 918820095555379332) (lf 1117024657037197379) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639541) (lf 7305793436785970806798) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 8560199067492894195748) (lf 122609976631495) (lf 122609976631495)) (lf 3326221)) (node (node (lf 1261056277933662216) (lf 82472499068936) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 104466222612656) (lf 137449289236506) (lf 104466222612656) (lf 104466222612656)) (node (lf 14832853149) (lf 111063828348996) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 11611185285) (lf 9076437672385918910476) (lf 11611185285) (lf 11611185285)) (node (lf 43435877294091) (lf 7305604289999667413014) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722712109) (lf 129757942218856) (lf 62129722712109) (lf 62129722712109)) (lf 3211639))) (node (node (node (lf 11208351879) (lf 900815587818102830) (lf 11208351879) (lf 11208351879)) (node (lf 11879653521) (lf 137448349712396) (lf 11879653521) (lf 11879653521)) (node (lf 12470404365078758056002) (lf 9002902905366661087258) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 139654822838458)) (node (node (lf 9961593105864873598986) (lf 9297978755151535980574) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8254873627) (lf 8560199055398266290190) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 9224434976534976888868) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 10404368998033204142090) (lf 9002749773083725561864) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14295801989) (lf 129753513033766) (lf 14295801989) (lf 14295801989)) (node (lf 17114587355) (lf 7748542346939895201862) (lf 17114587355) (lf 17114587355)) (lf 3490125)) (node (node (lf 31338833174565) (lf 5682272791614206427148) (lf 31338833174565) (lf 31338833174565)) (node (lf 14631403723) (lf 8560036930209727168534) (lf 14631403723) (lf 14631403723)) (lf 1657386792259289136) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 927841584031490102) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 7231799294908138962958) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400632900) (lf 129752707727386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 69827243728991)) (node (node (lf 79724190736521) (lf 5239505895649074839560) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 129751902421006) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 108862791794726) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 10478164998020038606860) (lf 8560181037701221892104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117661570228358) (lf 129755660517446) (lf 117661570228358) (lf 117661570228358)) (node (lf 23757406274) (lf 9003074066341757288518) (lf 23757406274) (lf 23757406274)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 7748326142271943819276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629963) (lf 8707773012386257649686) (lf 130306960629963) (lf 130306960629963)) (lf 16712114389) (lf 1080947480969371672))) (node (node (node (lf 24740957921293) (lf 1144024264971190339) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 9002704740385986658318) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 9224119724561060380708) (lf 48934106587159) (lf 48934106587159)) (lf 3293443)) (node (node (lf 1252047979033067543) (lf 9076437670186895654920) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325111) (lf 129752439291926) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 129753513033766) (lf 138003407855771) (lf 138003407855771)) (lf 3391803)) (node (node (lf 87421577519247) (lf 134149546344456) (lf 87421577519247) (lf 87421577519247)) (node (lf 110514274869385) (lf 137453047332946) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 9003074068540780544074) (lf 66527500509225) (lf 66527500509225)) (lf 3309929)) (node (node (lf 15906250925) (lf 8560036924712169029644) (lf 15906250925) (lf 15906250925)) (node (lf 122609439695047) (lf 6125057707475405668378) (lf 122609439695047) (lf 122609439695047)) (lf 2039929) (lf 927828389891956766)))) (node (node (node (node (lf 9463472261) (lf 819749694678155308) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 9002920912068589207564) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 7453367395972985421850) (lf 14027448525) (lf 14027448525)) (lf 69827243630651)) (node (node (lf 1171471) (lf 1144050653250650179) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 8707745986390446866446) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 9076707901557701165092) (lf 135804116164759) (lf 135804116164759)) (lf 3440913)) (node (node (lf 118759605084310) (lf 7305604282303086018568) (lf 118759605084310) (lf 118759605084310)) (node (lf 680003) (lf 111061680865316) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 8560235113882099269700) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 161631296618535) (lf 90169349013516) (lf 161631296618535) (lf 161631296618535)) (node (lf 58829979639883) (lf 84672461881366) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930637) (lf 137454523727976) (lf 68727060930637) (lf 68727060930637)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1080959575597277230) (lf 13356032135) (lf 13356032135)) (node (lf 168229171806260) (lf 91268994875406) (lf 168229171806260) (lf 168229171806260)) (node (lf 120410953392339) (lf 9002920919765170602010) (lf 120410953392339) (lf 120410953392339)) (lf 14020088513050138345532)) (node (node (lf 96217938911367) (lf 9150395803058917769260) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819325083) (lf 9076707889463073259534) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 7305793449980110340134) (lf 14564384969) (lf 14564384969)) (lf 3473693)) (node (node (lf 120407060603027) (lf 7748380183268449107976) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027664488512367419458) (lf 137450094542886) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038111) (lf 9002920943954426413126) (lf 14967038111) (lf 14967038111)) (lf 3195219)) (node (node (lf 26940786647049) (lf 7453160222693544607756) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 7453367393773962166294) (lf 59928551710789) (lf 59928551710789)) (lf 132506990543024) (lf 774698305241579536))) (node (node (node (lf 7379454317793297612932) (lf 1135007169977540662) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1499191) (lf 82472901722126) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 134150754304026) (lf 119311307530437) (lf 119311307530437)) (lf 140204511772894)) (node (node (lf 936845489248256136) (lf 76974940848136) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12685058221) (lf 134149948997646) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 8707773021182350671910) (lf 121510733439179) (lf 121510733439179)) (lf 3326247)) (node (node (lf 103364630364300) (lf 8560199052099731406856) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259987013) (lf 137452242026566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908901) (lf 9076897071433748742214) (lf 1908901) (lf 1908901)) (lf 3473761)) (node (node (lf 8560118009301034123400) (lf 9002704739286475030540) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793800333) (lf 9224281846451064619030) (lf 121509793800333) (lf 121509793800333)) (lf 69827109511223) (lf 900805692213452828))) (node (node (node (lf 9887797121270329483274) (lf 963883575726948419) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135802505322647) (lf 7453223274187839537166) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 107763145932836) (lf 65426781003847) (lf 65426781003847)) (lf 3449251)) (node (node (lf 118208171548823) (lf 107761266884616) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 137449020801046) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 135251071254566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408193)) (node (node (lf 999903581552459926) (lf 9224470989938833129480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502125705) (lf 135255500439656) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016041) (lf 137452510462026) (lf 16712016041) (lf 16712016041)) (lf 3244397)) (node (node (lf 12684992653) (lf 9224119711366920847372) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728646) (lf 7748371185964799000602) (lf 999913480378728646) (lf 999913480378728646)) (lf 13872496543863466033208) (lf 1116979577060089886)))) (node (node (node (node (lf 13221601413) (lf 927836086473351212) (lf 13221601413) (lf 13221601413)) (node (lf 7583703057) (lf 9002956940865608237068) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 107762474844186) (lf 14027432137) (lf 14027432137)) (lf 13946306040904549089338)) (node (node (lf 43433863553039) (lf 9371765728147973521432) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622745) (lf 9224254820455253835790) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 9002956954059747770404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463)) (node (node (lf 32437673631771) (lf 84671522357256) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459208065542299714) (lf 1343524) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6376087631) (lf 127556503011396) (lf 6376087631) (lf 6376087631)) (lf 3490121)) (node (node (lf 96218610196615) (lf 111060070252556) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385855918146) (lf 7305649325995941199894) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314407980) (lf 9076897092324469669996) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 819754092724666420) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 115458251046926) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 9002956948562189631514) (lf 981902380739747986) (lf 981902380739747986)) (lf 139105067245757)) (node (node (lf 927837190414786694) (lf 9298113870836938735660) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548349) (lf 115458251046926) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 107763280150566) (lf 16711885013) (lf 16711885013)) (lf 3440927)) (node (node (lf 837756402579759250) (lf 9002758780282980319240) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 118211393167559) (lf 127556503011396) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 8707809067571555745862) (lf 1827037) (lf 1827037)) (lf 3342675)) (node (node (lf 97318121824421) (lf 9002686724887965515788) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625468941) (lf 9076680872263355498518) (lf 59929625468941) (lf 59929625468941)) (lf 68727597867093) (lf 1080943082922860560))) (node (node (node (lf 1812045835) (lf 1080966172667043898) (lf 1812045835) (lf 1812045835)) (node (lf 4228309015) (lf 6051225688587089690638) (lf 4228309015) (lf 4228309015)) (node (lf 134704470319301) (lf 9224470999834437779482) (lf 134704470319301) (lf 134704470319301)) (lf 3162371)) (node (node (lf 14161240211) (lf 6051171642093026263048) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 9224470993237368012814) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 8560235097389424853030) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 1302559) (lf 115457848393736) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 1654858) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007237) (lf 115462277578826) (lf 2007237) (lf 2007237)) (lf 3162467)) (node (node (lf 1425580) (lf 7453223273088327909388) (lf 1425580) (lf 1425580)) (node (lf 8707854107422429315212) (lf 9002956946363166375958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1684415537855774774) (lf 1080949679992627228))) (node (node (node (lf 95118293082253) (lf 1080980466318344259) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 90169483231246) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151174) (lf 7748524313849688014884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 127552476479496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325167) (lf 108861986488346) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 8560181070686570725444) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 29140078370853) (lf 6051171644292049518604) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1998964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 127557442535506) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408241)) (node (node (lf 1433647) (lf 8707745985290935238668) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 9002749782979330211866) (lf 999913480378695822) (lf 999913480378695822)) (lf 136905775554777) (lf 783718698635870248)))) (node (node (node (node (lf 10134560903) (lf 1135001672419401772) (lf 10134560903) (lf 10134560903)) (node (lf 16174686383) (lf 9076842996352382992396) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 7748524308352129875994) (lf 14027399313) (lf 14027399313)) (lf 139654890217690)) (node (node (lf 43433863667727) (lf 7527091322972686172188) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 8707754993589701623822) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 9003056033251550101540) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 50029859659787) (lf 7453223270889304653832) (lf 50029859659787) (lf 50029859659787)) (node (lf 13758963909) (lf 108862791794726) (lf 13758963909) (lf 13758963909)) (node (lf 8523604047) (lf 129755526299716) (lf 8523604047) (lf 8523604047)) (lf 3244363)) (node (node (lf 100066833784966) (lf 1146892) (lf 100066833784966) (lf 100066833784966)) (node (lf 99740291233317385788735498) (lf 8707601875600417259542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127393965) (lf 137455463252086) (lf 139104127393965) (lf 139104127393965)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 1116991671687995444) (lf 92918464454791) (lf 92918464454791)) (node (lf 7852236853) (lf 134149948997646) (lf 7852236853) (lf 7852236853)) (node (lf 1744981) (lf 127553684439066) (lf 1744981) (lf 1744981)) (lf 1139548161054572732)) (node (node (lf 26939175854093) (lf 9372062982216054931510) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107771) (lf 127552879132686) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 7453376409769309945894) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 981886983952621714) (lf 107761266884616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117661570236615) (lf 137452107808836) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 8707908146763358076998) (lf 1810641) (lf 1810641)) (lf 3539285)) (node (node (lf 101716168335497) (lf 6125012663782550487052) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 8707754997987748134934) (lf 114912724082829) (lf 114912724082829)) (lf 1675407239156768852) (lf 774702703288090648))) (node (node (node (lf 5033385995) (lf 954873077803057219) (lf 5033385995) (lf 5033385995)) (node (lf 7986405399) (lf 7748326143371455447054) (lf 7986405399) (lf 7986405399)) (node (lf 1098999269653364932) (lf 8707610890496253411364) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227907)) (node (node (lf 47830836387863) (lf 7748272096877392019464) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 108861718052886) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 9224317884044176670758) (lf 138003676356811) (lf 138003676356811)) (lf 3309875)) (node (node (lf 52228882882575) (lf 9224416946743304585224) (lf 52228882882575) (lf 52228882882575)) (node (lf 99135754527527676485861384) (lf 127557442535506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 127556905664586) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 59926403915789) (lf 9076536751577721241612) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720623686) (lf 9224434968838395494422) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 139654621749462) (lf 819741998096760862))) (node (node (node (lf 112710479093893) (lf 1117010363385823299) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655833) (lf 7453232281387094294542) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9002902910864219226148) (lf 135804250415315) (lf 135804250415315)) (lf 3358987)) (node (node (lf 7896026205551489900678) (lf 137448081276936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564849) (lf 129752707727386) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 9224263857341322543172) (lf 8389369885) (lf 8389369885)) (lf 3227973)) (node (node (lf 160532187676709) (lf 7453124193896525578252) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443753096) (lf 137455329034356) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1630370142566047818) (lf 9003074072938827055186) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3178869)) (node (node (lf 12819226791) (lf 8560181039900245147660) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 7305658335394219212826) (lf 5436465225) (lf 5436465225)) (lf 1121531563521933528) (lf 927833887450095656))))) (node (node (node (node (node (lf 1204357) (lf 1134999473396146216) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 8560199054298754662412) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 9002758790178584969242) (lf 7583965257) (lf 7583965257)) (lf 69827377979483)) (node (node (lf 918828891648401540) (lf 1135039055815114819) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639529) (lf 7453367389375915655182) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 8707773020082839044132) (lf 135804653068499) (lf 135804653068499)) (lf 3211535)) (node (node (lf 119307280507017) (lf 9002686722688942260232) (lf 119307280507017) (lf 119307280507017)) (node (lf 565315) (lf 91270471270436) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 9002920942854914785348) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 810742502202318980) (lf 9224011624975863758860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 7748326147769501958166) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792478797) (lf 9003074085033454960744) (lf 68726792478797) (lf 68726792478797)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 927837185984978990) (lf 13355835527) (lf 13355835527)) (node (lf 16174686377) (lf 82472901722126) (lf 16174686377) (lf 16174686377)) (node (lf 1522263958689046594) (lf 9076689881661633511450) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2072701)) (node (node (lf 96216999387271) (lf 9371765731446508404766) (lf 96216999387271) (lf 96216999387271)) (node (lf 11585104751533025091610) (lf 8707773007988211138574) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 134151425392676) (lf 5973286937) (lf 5973286937)) (lf 3277083)) (node (node (lf 10404369013426366930954) (lf 7231871349203642138632) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 954875284611965060) (lf 1359910) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070879) (lf 8560199086184591867974) (lf 14967070879) (lf 14967070879)) (lf 3539277)) (node (node (lf 22542605918217) (lf 6051207673089068548108) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420107) (lf 91269531746326) (lf 14631420107) (lf 14631420107)) (lf 13577312604388730732592) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 954863182198366262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134152768102564) (lf 7453160223793056235534) (lf 134152768102564) (lf 134152768102564)) (node (lf 12544200349672429731908) (lf 9003074042152501477402) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1720444884831944766)) (node (node (lf 792713258540826760) (lf 76974940848136) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685107373) (lf 9003074035555431710734) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 9002902911963730853926) (lf 67626072694811) (lf 67626072694811)) (lf 3211559)) (node (node (lf 1279072875734867980) (lf 108860778528776) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1646665) (lf 1622086) (lf 1646665) (lf 1646665)) (node (lf 1941737) (lf 134153707094086) (lf 1941737) (lf 1941737)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 8559982881516640485388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 111060741341206) (lf 121509793849485) (lf 121509793849485)) (lf 16980549845) (lf 711654507528044572))) (node (node (node (lf 42333143965709) (lf 1080976068271767619) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669463) (lf 6125057700878335901710) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 7305793448880598712356) (lf 65426915254343) (lf 65426915254343)) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 82472499068936) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 1228822) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 9003074048749571244070) (lf 138003407790235) (lf 138003407790235)) (lf 3473723)) (node (node (lf 122606218076311) (lf 135249057988616) (lf 122606218076311) (lf 122606218076311)) (node (lf 128107132035271) (lf 129757942218856) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551554600) (lf 9076861044835752968266) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342697)) (node (node (lf 12684992677) (lf 8707610877302113878028) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 7231862351899992031258) (lf 113813078204559) (lf 113813078204559)) (lf 66528440393833) (lf 954849988058832926)))) (node (node (node (node (lf 11074084997) (lf 837764093187670060) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 9076707888363561631756) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 7748515301152875118618) (lf 14027448521) (lf 14027448521)) (lf 67627146502203)) (node (node (lf 43431850270731) (lf 1144052852273938499) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639129) (lf 107761669537806) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 9224281854147646013476) (lf 135804653068487) (lf 135804653068487)) (lf 3457297)) (node (node (lf 972878684850667656) (lf 7748326140072920563720) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 115459727441956) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 115461874925636) (lf 14832738461) (lf 14832738461)) (lf 3408201)) (node (node (lf 161631833489447) (lf 91268860657676) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081278475) (lf 9002704744784033169430) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 134156257230956) (lf 68727060930605) (lf 68727060930605)) (lf 3449251))) (node (node (node (lf 1122313) (lf 1116988373153112110) (lf 1122313) (lf 1122313)) (node (lf 20535754804) (lf 107761669537806) (lf 20535754804) (lf 20535754804)) (node (lf 118211795902611) (lf 8560235090792355086362) (lf 118211795902611) (lf 118211795902611)) (lf 14020088509751603462204)) (node (node (lf 113811198828687) (lf 9297969755648862617644) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845889723) (lf 9224281842053018107918) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 7453367402570055188518) (lf 16711885015) (lf 16711885015)) (lf 3490077)) (node (node (lf 120409073885339) (lf 8560036922513145774088) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364308684866) (lf 108864805060676) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587343) (lf 9076707920249398837318) (lf 17114587343) (lf 17114587343)) (lf 3227987)) (node (node (lf 57727649128485) (lf 7748308127873434304524) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 8560172038198548529174) (lf 42336231399437) (lf 42336231399437)) (lf 132506722107568) (lf 783705504496336912))) (node (node (node (lf 7379454317793767399558) (lf 1144014369366499382) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825655847) (lf 9002686725987477143566) (lf 3825655847) (lf 3825655847)) (node (lf 134704738771155) (lf 135250265948186) (lf 134704738771155) (lf 134704738771155)) (lf 1148555360443547838)) (node (node (lf 936845489248239752) (lf 78074452492296) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16980091061) (lf 135249460641806) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 111061815083046) (lf 138003542139091) (lf 138003542139091)) (lf 3424553)) (node (node (lf 120958896808090) (lf 111059801817096) (lf 120958896808090) (lf 120958896808090)) (node (lf 40136939708425) (lf 115462277578826) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007277) (lf 9224471024023693590598) (lf 2007277) (lf 2007277)) (lf 3490145)) (node (node (lf 8560118009301034107016) (lf 9076491715581447454732) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132676) (lf 8560235088593331830806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975031351) (lf 918820090991370268))) (node (node (node (lf 9887797121271134789642) (lf 1080977167783411779) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135801968320663) (lf 7748371179367729233934) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 9076680879959936892964) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 118209782161559) (lf 108860778528776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 90170288537626) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 137450094542886) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440961)) (node (node (lf 999903581552459918) (lf 78074720927756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147913) (lf 137454523727976) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 9076897073632771997770) (lf 15638012073) (lf 15638012073)) (lf 3309933)) (node (node (lf 15906349229) (lf 7305793435686459179020) (lf 15906349229) (lf 15906349229)) (node (lf 8191291231262545068174) (lf 8560027925209495666714) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872496543862660726840) (lf 1134993975838007326)))) (node (node (node (node (lf 13221798021) (lf 954857684640227372) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 9076743917160580661260) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 9002893898167406329882) (lf 16174948557) (lf 16174948557)) (lf 140204713140443)) (node (node (lf 25840603750411) (lf 6641539521041959993372) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622837) (lf 7453376396575170412558) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 9224317882944665042980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 50029859676187) (lf 9002704737087451774984) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463588810818) (lf 134151425392676) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6376087583) (lf 9003056050843736145988) (lf 6376087583) (lf 6376087583)) (lf 3539273)) (node (node (lf 819750800968704134) (lf 115458116829196) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99739700883462732043010058) (lf 7453223278585886048278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749316948012) (lf 9224471044914414518380) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 837768491234181172) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639461) (lf 127552879132686) (lf 3825639461) (lf 3825639461)) (node (lf 117661972979858) (lf 9076743924857162055706) (lf 117661972979858) (lf 117661972979858)) (lf 139104127525053)) (node (node (lf 927837191354310790) (lf 9298276000423524368428) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094124085) (lf 9002956941965119864846) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 9002893904764476096550) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 981871590655615122) (lf 9076545756577952743432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 113812943986823) (lf 129755526299716) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 115462009143366) (lf 1827033) (lf 1827033)) (lf 3391829)) (node (node (lf 101716168335525) (lf 9076473701182937939980) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 9224254824853300346902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867061) (lf 1134986279256612880))) (node (node (node (lf 5033271307) (lf 1116994970222878778) (lf 5033271307) (lf 5033271307)) (node (lf 7986470967) (lf 6125012664882062114830) (lf 7986470967) (lf 7986470967)) (node (lf 990910679573217476) (lf 7231871364596804927524) (lf 990910679573217476) (lf 990910679573217476)) (lf 3187075)) (node (node (lf 115459056910483) (lf 7231763262812585050120) (lf 115459056910483) (lf 115459056910483)) (node (lf 1564735) (lf 84672461881366) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 8707809049979369701414) (lf 122610245066955) (lf 122610245066955)) (lf 3162419)) (node (node (lf 17044242358287) (lf 9002956938666584981512) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135754527527676485877828) (lf 134153975529546) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007205) (lf 9002956974950468698186) (lf 2007205) (lf 2007205)) (lf 3195235)) (node (node (lf 1523884) (lf 7748371178268217606156) (lf 1523884) (lf 1523884)) (node (lf 8707854109071898083468) (lf 127553416003606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204444672215) (lf 1116978477548462108))) (node (node (node (lf 112710479126669) (lf 1117009263874179139) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107986675685179542) (lf 9002749776382260445198) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103367511432038939215151126) (lf 8560181053094384680996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 129751499767816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441185969646010416) (lf 111061009776666) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8389369941) (lf 8707755023276515573828) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 6124958620587021942796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560226109437932765320) (lf 2015350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255283307) (lf 9003056058540317540434) (lf 8255283307) (lf 8255283307)) (lf 3441009)) (node (node (lf 34637770711055) (lf 107761535320076) (lf 34637770711055) (lf 34637770711055)) (node (lf 999912930287337614) (lf 9076536759274302636058) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905775554745) (lf 810740296400142376)))) (node (node (node (node (lf 11208302727) (lf 1144008871808360492) (lf 11208302727) (lf 11208302727)) (node (lf 11879686313) (lf 129751768203276) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 8560181047596826542106) (lf 16174948497) (lf 16174948497)) (lf 139654890217658)) (node (node (lf 9961448981879765196810) (lf 6862999530218191224862) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1531963) (lf 108861181181966) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 129753378816036) (lf 5973401673) (lf 5973401673)) (lf 3490073)) (node (node (lf 50031738740763) (lf 7748371176069194350600) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490495621) (lf 111061815083046) (lf 13490495621) (lf 13490495621)) (node (lf 8523603999) (lf 134153572876356) (lf 8523603999) (lf 8523603999)) (lf 3293515)) (node (node (lf 100067236438150) (lf 134149814779916) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416455883) (lf 90170020102166) (lf 120410416455883) (lf 120410416455883)) (lf 1135039063399170220) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 1135006070465912884) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852171301) (lf 137448483930126) (lf 7852171301) (lf 7852171301)) (node (lf 48933972369477) (lf 9003056027753991962650) (lf 48933972369477) (lf 48933972369477)) (lf 1139548160517701820)) (node (node (lf 44531361898509) (lf 7822338331533634011208) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074925) (lf 9003056021156922195982) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 7748524314949199642662) (lf 1794139) (lf 1794139)) (lf 3260709)) (node (node (lf 33537051025421) (lf 9002893888271801679880) (lf 33537051025421) (lf 33537051025421)) (node (lf 963883583378350214) (lf 111063962566726) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777873) (lf 127556637229126) (lf 1777873) (lf 1777873)) (lf 3359063)) (node (node (lf 128105521160359) (lf 7231817308207136849932) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793849541) (lf 9002902903167637831702) (lf 121509793849541) (lf 121509793849541)) (lf 1675407239156768820) (lf 783709902542848024))) (node (node (node (lf 9814001127880497659915) (lf 1080973869248479299) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 65424633159703) (lf 8559982882616152113166) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 91270471270436) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3252619)) (node (node (lf 47832447049751) (lf 8559928836122088685576) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 111060741341206) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 8707908129171172032550) (lf 122610245001371) (lf 122610245001371)) (lf 3326259)) (node (node (lf 10551960982613777399830) (lf 129751499767816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614661) (lf 129756465823826) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 9003056054142271029322) (lf 66528037642313) (lf 66528037642313)) (lf 3342691)) (node (node (lf 11068532865974057410572) (lf 7305658327697637818380) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300615) (lf 134150485868566) (lf 114912858300615) (lf 114912858300615)) (lf 139654621749430) (lf 837756396606275614))) (node (node (node (lf 112711552835717) (lf 1144031961552699459) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639543) (lf 8707610878401625505806) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 9076689887159191650340) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 5682272789415183171592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548473) (lf 1261594) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 7748542345840383574084) (lf 14832853205) (lf 14832853205)) (lf 3260741)) (node (node (lf 99517413531813) (lf 7748272099076415275020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 6051225692985136201750) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 134154512400466) (lf 1941613) (lf 1941613)) (lf 3277173)) (node (node (lf 11745419407) (lf 108861046964236) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 7748380193164053757978) (lf 7583965263) (lf 7583965263)) (lf 1121531563521802424) (lf 954855485616971816))))))
set_option maxRecDepth 524288 in
private def p26879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa343c64319860e0c62189c30706250c5e1838316862b0c1c18a432d86120cb2198c30906610e66185839887370c2c1cd439786160e5a1cac30b07290e76185839c8dab1bdc36a46b18dee1ac238ac7510e811ba63a887148d6f1d4435b40038dd2000a36fc6e90dbd1a5e37486968d0b1ba4342467b8dd219ea354c7450d511a563a286948d071d1434146798e8a19e2391c7790e451b4e3bc86d28e231e3c38846e58f3e1b9202fc7a700bd1d0e3d387428ebb1dc43bf46a78ee21a9a3a9c7870ed91a063c386808e9b1e5c3b146778f2e19da3a4c7950ef91d1e3ca87608afb1da42be45458eba1512299c7530a651bce3a685328de31d24299467d8e8e14ca17bc6f305ed19a637882f680bf19f402f40038cd2000a213c30d084d10ae186842a86670c241994213880e084a714c52d1cb1169e03d85a68e7f148c7164717802a1c5a377c02b1c691b3e009873e82ff0a4c0bf415185a205420d9c1b305ee1bbc3c786ce8deb0bdc2998e290de91bae37582f69d1305940594e87804e0d121fbc0c5010d0fc61fb853907e1373602e83ad1b991b3618486cc9d0b369c35d4e83849a08ca740c29f03b6075a73fc1f103ad39f603f800a9cf707fc012819e9cf30ac40ec432f9b5a0cba0bbc23f02ed1a2e3a2868a9cef11cc199405180b2014273ac01f1c0d39ce2f385d29ce3138c1d34e6f81a603fa3c4c7710f111e6e3b8879a9cdb00446fc47078f2e1c1c735c309065d39a603981f29c7705f435cc5451c761ae2733c5770ebd399602e86609b4b367c37d47999b4a1e62731c3d9074d397e0118e5e9cc307d47054e5f81a2059407f4daf81a2059409e4da9861236ba3adc75b08551b1e363818e8ebf1d7c2a246a1801e002a344c01b1c0d19762a28da9065d01460ab80a500061974344404f80a20014027462f820a0d6c31786a08b4f0b440a942138426158c2d3441f8442032a1bcc5250ca508a620f822901990dde1bb853f06f1397616a863e9c5b10347164e5b882a14042a04e5981da05c272bc4ad0a52384620785408d67008c05841638a661acc0b1412380063844091468f8a661a3c0804e55896204326d1c0231c891b36366818e8f4707fc0ec471787860212317c6f70e2d030610a840b018113f6006800a858713f4161862f02861e8c357c7510d5d1e4e1b2804c8e770f9c1d346e181a6368a34ec36500951a6e082869b0285040e17b81030dde1a363c7869c8ce71bbc17b40c3820a030c34e878f0d1919c6338873a84c31e4c13086730dc1394e3c8869f8ea21a7a3a5c025001503be077810e8d671acc3a3468f8d3a1e3c3a5466f8cde1a3a359c7a70d65394636c87858f2e1e12727c2a51b91393618c8e4b9c8205ea3bacda90a891b463ba86d09b431be418c47558eaa1512355c5451b420e6234dc6ab0f3e1a6a389c7790e253926009800a8eef1c443c787769c8f003c6d84e4581a2002a721cdbb0e091e763cf879c9c831b04380c7450e0138fe33986a09c7b0c5437cc5450df238ee3ca87549c730c2c02d83988e6310ac330c0030e621dc43304e0f82ca04da33ac7950ce91b363668e0f066138de12c8e0a9c6b122c1a24e3380560d12718c0d50015389e2978540889714cc713844a89d710dc2754e2f8a461502716c39f07dd1bb637682f69c4b389417b4e2b866e002a714c6730ea51e360c982708cdb19b43c641518a1e02040a844478a66111c713c7490e6f1e7c39b474f8ce21d3c29947258ea21c92712c6eb0f4b1e9c3d246a38d461a463cb8690992f325c2628c8e9c4712e4300472f82521cbc352c7870d49388629d837c9c3f15cc301417f82fe0b341214e1d8a1a190270dc71d0e5d38663c386888dc71e9c37147758f3e1dd23b9c7870f311cfe0f480828e671e9c39f47298ee61e9c39446678e66170c33387808ed71e543b54e178d8e06323abc7570a89385636486938ee21a4a385c7450e15384e6e986c49c231974352466b8cd61b32707c66b0e19196e32d83090e0e0cca701c30d1c051a1e3cb86869c1b122c01580fe9c1737940c84de184b637846ec46db8e161d1436546638db6198c704c6610005381e008800a9c0b0c342368e03866610ac700c7070f2e1cb238ec7870e3937fe02a8dfd8632195e37c86570cab195400146c38cd61b0a214c30d085137ee6dd872a9b67000c6d9817c9bf300740054df78e8a1cca3adc75b0a8937d62a284290eb71d6c6f9c7710e6137c610281d88d8f151436387970ead37be186842b046637b639987450db937ae0d4818e9bd3096c6e4c5451b9208ca6f3c01500153796363865b0db208ca6f1c22d1bc306446efcd9f0db1377636c8ddb8cb61b1c0c74dd984b608ca6ebc75b0a89375636b8dd38f2a1ae26e8cdcf1b9215126e7c23f046119fe3ca867e9b9b0c2c2bc865e9b43368438e4dcb8a8a08c46e4c75b1b8f1dc436d465d8f0e19726e2c0c5003602d26decdbd07391c7e3a2871e9b870c2c1d6839a9b83009c005465f87361c7432f8dbf8cba000a6decda50e3936ee3ca86f89b7306446d5cdab0d8d36de2a2875d0ccb199c33280029b6b000c6d9c6b90f2a19526d8c01b001536be1998dad8e0e36ae32d86598cb2000a6d4c7571b4f1e5c3834da58cbe1d663ac85449b47122c21d4da18f0e1d626cfc7970d8d109618684248b4b101c10985630b49) (q (ReplayFast.packedGroup 6 0x12ec022500f869a0c5a806c4e10875402e0ec82c703a940262978650a00f0aa409a900585a2075a801c02d07460d04800c4ad1cb5386e1ce8e1b08553ffe0f78ffd8556075a044c1f11cfe02247fdc2c9025e053a7fcc3bf06c215027fac02d1fe93fde0ea82e5051a3fb27fac19b051a07641728fef9fde07627f9c52d02e103ce1f8802d05de14c41f883f302e2103c07983429fe307d40524fef83aa3fb610f82c706093fae17281d89fd307840ea4fe5804a3f927f3cfe306313f960ff80b09fc737ec2144fe188de380a7efc1a7031a3b3e76786c49fbb104410e85ae9fb70d342b38e6b1fb31c2c3b24fd7883616a27eac52d02d53f4e07383330d2e1c327e8c01d1c893f3e2558fcd8a5215027e5c2e90a4e04cc0b64e69844239a26dec30b1b791c6e12c871a9f93031400683f71f8f02147e2c2d1029d3f0e0678fc1843607522ecc5d91dc93efe25786009f7b034c24684369c3f0a6c70f4fbb8a560bc42ed864e9f7307640ea82c7044207ca7dbc3c107453ed6169859d0c7d1d3e25e829d02211ade25e810c82c300ac2498344817f1adc3a780bf02c103f625e860281f303e400480fc9f6713841d24fb183aa0b9c0eb4faf8a02141c21c4fad8116021411080cc9f571a1c34880a51cb2039a124c1bf04ca0672123c24905fe091a7d4c00d0046041c3564fa78b5e16a410e8fa583ca07527d1c1d50336067c0f2828d0609398e25f8e629f430ea47cfc3d907453e7614f81d89f37077471d4f9980a619923c0c5c3085237dc3c04e4b9c960c5a7cbc3d91cd53e561838db69d4f110c3bc46ad818a0122337c3891b6d051615881d681830514060866f0d59174e3a687850ad23a9c2e94f93835606327c8c00d1c613e3e12c822e9b6b36d475e4f8d8d0e028a1fbc00d07ed3e2e6e9817a9f1316dc35c817a9f0f13142144f8580ba0e727c1c443062d3e06016819c9eff375c7becdc7045d3dee38083169ef3158c0bc427984f20c5a7bbc34d0cb93dd60fa81d48d47055c02c81290d46039a7b9c3091b6d3dc66e9817c9edf007c0054f6d89c60e927b5c3c3074515be023856f00911c1e1ed87071c713da6230832c9ecf00b41a14ebb80b63aea3c7c25d0f1d3b4676885988d3b008434e4f65835206327a5cf4b04613d8e0d481791ec3384c0c6465f8616197a7afc2b11cfd3d7601084fc9eb709347564eaf9d5e0e9a2e8c5e70ba13906720817c9eb3076c0bc4f5784ea067230ac79b0c293bc602c8664884b37dc3808443084a3bc418b4425888610927aac02106853d4e0f881d49ea31be418b479d8042002a378c79d0de13d3e261842a9e9b09646e44e9380a63a4a3cfc0530f3d3d2e6f684289bb705e46ed86ba8e3736ac0c747078e0e1c6a7a4c0391cd619ec3864f4787920e8a7a2c01f03353d0e1a68f3e9e83390c7354f3f9cd63cf676687049e770d3471e44eb8a7614dc25b84b109d513be27f84ee9e7307641d180af1e653cde10e85ac9e6b00b40cf4f3385e605ba022c04505320442798c4b309560cf2797c4e501aa10e2796c21b019d3cae14582748d0b1a143904edd875a3b72794c43d097e10e2793c24d03393c9612d818e9e47097c0c74f2188c23c7e21e84369e3b139406a843a9e370c0418182449e3309741194f1782da02da78ac2cd042e0c12776c30b1dd93c4e2f385689e23096c0c54f0f8886170a786c25b045d3c2e2f385be9e13110c5944f07844616b23c4c7890d913c161a789109d8311c47604f0388da0cc2712c4110681191e71286469e030d543b14eff8e3a0e6a77ec461067d3bee72c87609df312fc2144ef78832107a77ac461084d3bce2138ef1868e11841a14eef89161bbc1a1840f068610ec1b58ed49ddb36fc32b871d07313bae21c843708f63b52774cdb502f10de6311861f05e20de2773c6250c3a0b2c32042cf859e1902772c2910bfd3b8e0698ae29dc30c5413cce4102f109de13c82fb04ed119e1a6831486970d2c23383309dbf07d40c84edd873612fc21c843d06313b6e1b3836b1daa10ec21c848508a6150276cc1ab031d0e661a383989daf12fc230843a9dab133c26c85409da7188c32082f90ca53b463b587549d9f374c75e4ecd9b760c5232bc65706293b2e0df8ec984c60672763c4110b5938b62628e2c9d8b09747564ec3805a0d8a760c25f01cd3afe1af83409d7b069c0bc4ebb8616199275cc0270056291275bc25f03213ad634880e686c70d8c1a14eb38eea0cc2355c30b075a1aaa758c4af0bfd3abe25f842a9d5b08fc1174eab869a0cc2754c35106613a9e12681a103393a961aa890c9d4706e40c34ea18bce17023bfc77f0a893a7e1988e9d9c02109a74dc6650dba08ba74cc28d04e93a5e20c80cc9d2b08d40c34e93817601b2748c3db1b513a3e1a78330972b11b42388b9487330e641a04e8d88862c22745c1b102f1396623083d9068938d6262834106860f642308e2d873a386c3b04dd5884e37b411747a78c66188a3cfc0bb1b7e1a040364797847e1e5611787939baa05f23c7c7570f1b1e142e94787875a0c623b4c02b0ed10e661ec83988eff37dc213477d9b4e0cc23bcc4271bf60c623b8c365004201223b6c3b107311da60098e448ec70eb418a4761898a10aa3a8c3db06651d162ea842b0c8612fc312462f894e18ba3a0c0110f251a76008869c8def) (ReplayFast.packedGroup 6 0x45468708428a29f13141cd514d8d821b74793cf2702f5199e11f84270cce1cac6e98dbb02fa164c18c4f2783423c9c117514ba22e0dbc24c81c107be3d140ce8f370bb215d28a4c05d1b6d451e53b844314dd439e3af86c321cd2b2e5658f52a1cf069c75e8f751c2d14be87384e1074e428c29783f4a28b02241d24fc79f8e021a8a1c34f062d450626983a4a27f00ac1b58481068544f6360817aa2770f247a390c90a460fd429e8413011144e627f8507074944de1d68394a26b06a43c45133a2621cd43b0513180ba000a897c25b1bdd1e2612f818f0f1239ca896d12d21be2ada896c44314693c3611f8f0ca257034c51351298e1637dc893c3331d5f0f6475751259e820c5a891c0d3224300346fc511f834e3af40c68f7583b63dd27e7c4e11f663f3c1d3511d89fe1502337c307212619bc6fa511b8e5636ec18c83870efd44666e986d71b9d445e010836f06850e2618c838908513e3e11f8f8e9f1708bc0d38f8b0dad4456249845d80560d0a22dc45d0a76116a889c1a9222308fc0bd510f869a3d946d28316a21b0964846510b875a424a884c5791471429e18c87030dfe1b0c3ae90a702f9441e1838dd70ebe424c3ae86c30b86164c0be5105a15e1d7a881c46f1d65440602e86649e1f0e4c81c4387870e0e2c85945878b16161c0be8f0f0eba1afa87fc3070af20eb46d04acb83ea3d92557caaf0af615dc5534aaf955e15e456550fd8ebe096487dc66b1b9243e68458190a1ef2ae42bb8ab2a1eb374c6e3909ca1e7118412685e50bc143c61a78e639cc60c5a877c1ed1ff943b615284c71bdd43ae1e385409e9708fc15284c71e9543a680083a6a1cf13847d990c9078e3b9a872c3a3074e0ea425f8fe6a1c737d484990e1897e0ea41d250df888628f286dc46f0886436a86ec46f21b7109c396872b1b4e36ec18c8fa10665400e801901aa02f07a480b477f861a1dfa32bc3070cad38d602e8e348d57016c748420d8af21aaa034c20d00d13fe61af8ff8a1b30c1c6df4e4d860e3932868c40d21a142be18480029fa300347e84fc384423f0a7facff51e693fa60fc8fe88d5b00343564e77861239da10ac40b0429072e01290ae8393072c18181c88bdb12a42f6474180421d0237bc2ed0ded433601490cca15b0b448564e1f8972387a07ec29d01f9176625785d88d6f0a7435b4fb58a1a3ed2765c0291d95169e28585a69cbb144472e4e9d88863c0c2368e9ca1af0d5418b503f833a067c0db81b5207d043614c810ca1ab104c065424b858a092a869c23f1479434629e853f081e0c9c22cc55508b11c5e1e18717025a0e92867c2fd060609c2866c26f033d1bb614186eca1971494328406980d2077a44dc1151135199e11f8667084d174e2f385d28b47122421d4215842a168a864c3c907493b462bb8ed0a18f15e46db50c58c82188a861d081020943062e28602a17f00242708fb30866141c85ed0650a8142ee1898e638df61bfc6d38df31cd6398c21450b9842e07ca3d3c5010f4d42de282814ea16b3a3458b4fc58a0a3f12859c6610851411e85490469d670c241a68eb2a16312dc08850af83fe066a856c0812045088611080cea15701640014e2d80ba38b2854c343081e0d12853c5890b85429625884b70865428e1d2840d074d38a6008832681db38a425880ed05f604321e9c50107a542863a686ba9eab0d947aa4e0f8e420e72100c0071c1d07ee10081fb0609427e003812b011542760be909b9d0208c284cc29f03ad3f3e2068faf08763f3c21c5097862a0e0c7355095801a36c2849c3071b41424615790330c4937d61868df48cb7196c396508f83ba05e2846c1910466422e0fa8f9ca11311c46f7465d869e1972843c02707ce02ca842c7930461420e12c85771b913b463148ed0a1031a34339507f8cc608ca83ec3c90b3e18641d2507b803e06f40279079851e067281dc413207541de0de810b009d41d6149828b033941ce1838664a0e3131c215506f82ca36bc068906d826a41ae282815289330dbc0108340808f013402384ad083a150224bc4990a6e125a834c28d0432064c0e645ed851217b2833c4c70851419625984ab0685418e29a853d07e541862218dfb884e37ec18b45db85e214ac2ed8652a0bf1c043b24e2587ce0e8a2d7c41b1c4a16ba82ec21d1fba106c80f505b895e17f282cc6750071415e0148269033d41562378426a0a7107406650518a460fd2827c511029d413620885a8a09707a40eb50498c76190429a85030ca61892823c37d06853a8e281863e9c43105471083d68373007c751828b037141161a78f3ea0870ecc7a1504183ae07640f381e1207f07f4182503da0661942817c50d205d40ee10d80ab019540e62218fe6a06f07a40f583d6a06b14d41eb503385ea0bac0ec503185da3faa809c2f5202540be7da90190c7d193e29782f10c9d40b610e85b0a0570e8c814c3a706820d14800c521200114b62968f328de33ec4102462b8de218aa813c2b1027540960eb81d505ce086418250238a1e054a810c3550629407e01683408837106c2d7501d892603ea80dc02d0689406616581d68dcf0b140eb43d58da61b9a0dcc1b903390f461ea853d07a13a8e0078ea2a02f1b3c009808b030e10640dc80cca02b0d3c18a456d853615b40e750138a5e194a808c29901e9386e2618e1a808b))) (q (q (ReplayFast.packedGroup 6 0xc9c68b412d87460f641d28007025a10c416880b9015646cc1a38351064e34528d9c0091cd61c1433a8dd3007246cc0d081b103362c8a096c23f025a35d26e5c54b1676152c2a391df01aa3ecc11f8d231a3a372c60a51df8a96343a8d1cf49074a0e8c8d183d9000e0b440558c931f6610c47a983090ab60c9c1a38e6b1b4e1d5c8eecc9f23af15dc6554e038612248c49e85511c053d267a4830f0ab60e8c8eb82d09e930e8c1ec83090a8e2c54701834f1cd61c1433a8dd323660e8c00482d1017202ac01c81a103362c9a701c95512ca257c06a8fb3047e24546e5896886f728ec1d183d9074a12fc1bd85490aaa3d248e78c6d23ba3f8449e8e031cd611b438286751ba646cc6908bb1196a09bc73d51dd927a47661a88d149e930dec2a78a3b0a92473c58a91d91e9223da8edc1ff03a947661d183d9061223e41a78e6b0e0a369c6e98dbb0eae0c542c58e8b16d1473e06282d086f728ec2b791cf162a0dec8b091d90a9615447a4c3a307b20b445b380b906a206c47a451d9a39e0dec1d182d123ae2cda8b0c8ed0f03154447b437b87460f641d284bf239e2c547f083e1000e23e4701846108da1e0473587050e1219d46e98dc71be646cc2149161087a152c193837b0972476c5ef8d9923b233aa3c0c34706a21e028edc23f21391e061d284bf000e2ce42a583271b1210f411f8780a3b309bc2f051618afe156c8b08cb4a3ab31b42a88c9ea3a731b42a58c9aa367001c0d38ebd236600e28e7c3a5097e473c8e991d51fc6110c1d182d116e6475e0558f52a3ab0e9425f91cf23a60d3c1a688f50a8e23da8e9cb75047e110c3c046678886199a8e8c30f2169473e653892308860d3c7f14f798a8a1d643aa87010ea6374c7bc83148d7b1af42cb4def8e5a37bc8ddc691220f046c0734f979f2e1bea096c1b106a2441a03bc007074a0e8c1688413019a3eb4180812d00ed3e5e6d38f96a1eb375c87a8754a33b152451b4dcb854a15dc6e550a587460e94291916305a13806700842a9177160c2b342d1800e46ec043808505a246722b7c009000e429406a80d11476031438b91bb075246c42b78131074e0f641f483bd06e612c402581a111762d0463d8b49047e2cbc8d78e4c9177116c5b08247239e2dd445d8443167122ee8e88adb08de08fc45d51d1847e39328e7d0b50cb62b62098c009073e04c405951bb800e0e940968084a14b28ec06291bb239e46c406b856f23520e9c1f490a5077946a61cf91a89ee343441fa43719ed60f0c1d28523000e0dc244fc89f07e90dc62668431113e15041b88e288f0310a46fa87810e5616247b851cf801203148dd91b10ade03a408380b307d20ef22b7c009000e15ba8ddc0c5000e0e948dd8fc8a39b43441d291cb89ba0fd28e4c1b1238f199489e510f9d16443c18a51c58af21d7a2c2c5850acd390e1a784431c8504360628009000e04328e1c4432167131402e90b29c5b15e4716410d8d5a043402543ed8a6a14f41f651a9801246a28e0c5551a1d46fe689854b1af146f60d481b1125946ee2828084a37315dc6bd4e1d9c3a188a8d4c0c52352149c05951b79cae1ab28d4c00923513de67bc8596a36b11bc19951b383b602e404351b187860f242ad51af88862d2232dc46f0cb641528d6d0e52357110c5ba50dba1b62dd28b0c00922c146a60628dc5234f02cc179816ca34b11bc1a6832da33e0cb438283a91d99468e2a58c6ca2c307fc8b04eff8cc2415237eceff0df9390e18b8e43233d46861a68dd31b761d1c0bc8467221f16442b34279869a06a48878f7504f1467e2378330a33b053c040919c80ef053c03b919d8a0a0e928cdc5350a761252041c083010e143c0a7516983c6075a7a2c52309dd1766016849903823d140ce85d922d146662458342a32f06a40d388dea32b0ef42a083df07451be62bc86f8a3272aac2218aa2a3230e9c1d185210a0213b28c7c3e507793a5e0418e97011545961a69164a31b1d243aa518b8cf21b02373c28b04950b3616686e68c2718a430946bd8ea61af28c4c2591dbd461e1a68f51860e3d42883c17b214f3a147354edf845e1e5436c81db1b3e3b7c0ea4587a20e161c8534ded9bda109a8c2c34f1c95390672083189ca309747628e511ce5452602e8307226243ae6db870d0e06425a7e3c70d06610cb61d283a3097e0f642158e0106593d5e2bc914891732a842218a9883770bf418181bb1ead0ef61de90ea91430f942428344913f0ef41d184131f8d226e172918491330be418082ff04ea073c0ce48978bce1e3a08cc8991136225c08c88a09137047c44d4899913222e408b889ea30b0b9c79a51838592053a31ec6190c79413e2cf808b0596413a8c0c47b20ca10da31ec2cb0c7945fe10c81ce9f9b0e9c8518fcca02300a41319011033945f61828265037945ee29a853708bd45e600f819c837b06f40ce51778a4e05aa7c8c01f1f2145c621b9171087545ce1798170a2d30cd48b49172a2eb086c0665173866a3b1c2ba517189fe117a8b7c47b06d63d9a8b6c1a1049a06627bec17b1efa1afa8b5c2f50ca145a610e8574a2cf140c31c5165869e237a8b1c41307e945860ec81d50336067c0df90311fd9457e36186df1e4d457611f8f269fc73f8c18b515b853e39fa8accdd31b761d240bd83170aca17028abc6dd22ab1c046fb91538632) (ReplayFast.packedGroup 6 0x46a41a68f7a9e7b022c23791d123c646a44cf8b6b00a647cc3d3ca3d1fee2ca2096c12d0a9215743d38b0123d22bca3d3c0d10f4e454456d91d123511e9e06887a723a22bb68d48b748f4f479c574412d825a0e9425f83a307b2022c7f08b690f4e262c579904315f91e9e045830901a23cfc5768adb131215141d98f3c825b05cc2ad8b6915fe0ea4068812d1e7a022c1b882b109ce1e9c85183d69e7b1c048e8846715b50dc618491f30a8a0dc42bb8a3f94723fdc5924371947e3fdc596412d811604b423791e300a63cf44c8412d95b626241a680530cad022e04585590aaa152c1e1812d011a484406a837100ed377e7c78ddf23d541f612c857724251aa609486a90db904b619491b10259405e36e823091cf13841d3456f869a1c2c38091fa89db0e9c168c1f507b20142059c5471dc1022e059921101aa0b440f4904b09da07547d8808b230606e2297d20b00b2055c1ec8dbf1b660e9c35281db097e075c14f812885a3484406a904f0166156c2ae82d101a614bc51d8ff7167632d48e98edf04b22ec2297c2d1242203542979017161114be16880b316750b4690880b305a207a404580d52096460c0ea8fb1037213b60f481d50116035482591830d9e086c7d8854d000e3fdc06280ab074e138415982ff059a07360e6818685a348440598b7505a20ea406a80d3065241f4276856f162a3b7c8d482590e02405447344ed81aa413c0698329011a13b480b852f04b24774909507da3662c5480bd1a91de22bfa44fc259242513b656c889f15ad09162a383c91e8e43240f88e7f1ea6427c2918fdd011641f427641b98d9e086c0f48007040a3a5c80b81b9059a0912909c30921f743ec3af520d853e3722827c007209d480638091a8a09f151c1e48f4703e239fc7a98fdd209d46a611f91fe970f2e1c8b18bfe9dbf08fc76f489f847e227a862c4e721de0ac486250f5847e43d28c4c0d116c62b848b1c23f231110c627383a6816710c42ab8c6d0aae02cc16883a901a603542189163240228ec7fb91a908ce1bec6cf8b9f18be248c12c8ed8a4030d342ab80d524022fca8b1c5570f23152464d40b38aae10c40598c928e2b1c543c842d186520e941d1812d05a2135c0469162886310c459c520b80b2483244fcef123fd10c690880d50aae02cc194920b074a0e8c21884d7099a227a905d20b0752119c38091f32422484c8d9d1b31475484e1a680d524022bfa908c0b316c146de2fa85dc9f1709647c551a981a646a48db520f869e23d28dbc3a707d20f1c00483bd089e10cc25891b6a41b36cc7ba8050a41715245b4520980b236da44fc007113d481e1a68656a40b068405cc0b90095480e1a6920180b2436c32b870d1f3f0ea47cf8e6aa3ff1b0436e909ca3fb0d34386870323f739ac7d084669c9f15dc72745058aee3de2045c007078e0e94282808a9de30c2477851f98cca47ca8fbc1a902f547d62bb8d22a3e706a436086cb23e305e47ba8f64a3df436c8e7437b80124532059c37b0ab202ca8f6c0070ebe385c74ac6df03423a54118437b88420ca400380b31ed60f0c1d2837b0a4602347b851eb835247aa8ebc19f051a066a8e8c46f0e1637dc75791b49d6b3ad436c40b381662ce28a8d1511676152c5b551518a92155459a50db861242aa85dc34d0886398a059d15107460ea486d834d016646b422190baa35b155c5ba51518166155c86d834d07b239ac3848df30e0a36ec5ba844322a20c4a86dc0b3214b15345b44e03a33e1c246f9846f1d5e380425f8e0307491ab62218b6a81670ca4059808d0d5a4292576cae50aee2bb2356c32901661ab486d91d723a20c241d491ad1b95475e23780d9065202cc35690db0792108458b84430efe196c1ec91d7074d47ae12c818ea3af035c58984e723ad436e86d83c907520c248f5805900061c0c8d58318a3d747948f380d123d3161c57e51e78b0e2b928f2cae901a22c028f1c30923b13cf61a68f3d233d09f629980e301ce38fc13e51e184ca067a13ec27d0209476600191cf8e1a1cd489351ad80b237f27a4cafd1e7f03445724aed95ae139c57646ad8a920ca435680b29c0311bc700919e8d5b0ea48d686ac9dc32b8c6e2c0d115f51ab618a86570df601646d3919f0b0b2b9c074c0d115fd02ce0968a3b162a3d242a48f3f074e03a41a391cf001202ca074c54907920ea418483150e0215140748b6723660c5437d8d9f03523d947ba8ee081d30ea42a48b6901d206a48d940e9862a1bec3a685851dc102ce0628dc50d5a02cc09882f30a4e03a40b651cf869e0d344ac4f3f8a920f641d491ad1e7d46ce7fb8b26a35b0d345b44ff783fe39ec0e58ff70f45468e2a48b669e932c54096856f235a0f241d483d9208a3d244b08443047e0c6438191a18d861b7c84e4f4992ca161e221823f0b0d3d067a090149c070ea479f4dcb973e19760688bf2825b28ec1d183d906f604b42a48555086231b48e782d1017202ac47691d9236510c62a7854907460f6421891cf05a202e4055865d069e46ca32ec3a307b223d41a6865d1cd524860cd819f051a073a32ec7050cba468447b465d801206840d4819b126510c62a4854f07460f6418491cf19263ecc8ee865d06123ddc490412d86f628ec1d183d9074a0c24003856f1e92380c8d18dcb025a35fc21882d1017202ac8d9834706a2)) (q (ReplayFast.packedGroup 6 0x266a5c3c08b025a035409881250aa615bc2a680d313922e2c61d805323fa2ae45c3456f824a15345cc813100aa04b40458309179e0d342b785450aee28947d984e107520e9c7cb8466979f04c402a91e8973304942a6812d01aa0c245cc8c3d069a15bc57685450df615dc6d38e6b07b20e9c2708c50973304b406a808b13952ae612c8a6e817304b406a80b915dd29be33586df211904c6092813123a113b62ac89f682633bfc852812581722c5205ad1a70169048e0ab8e0902461a9c14f812503b212fc276412d82623d9409685591a1d04c68df8c5b00aa014c5e78a6f0aa60c242b785450dba1b2c09681311812423412c8bd08263154c1a6830f025a022c57685770df6369c73583d9074e0e8c28083d7083230cc0f38131157129be8df8c5b179e15bc36e86cb00a6015405c812d14de2fb484680d104b22e625e7d1bf18b6014c02a812d1eca154c2a68d73185e2ac406881e71fee2f3c6bc907d19a9316e77f91dc94df316c7fb8a6ea3bb04b47b290858a9a2d727b2c12d0172324a77fd0af23f9325677f8c950a9a35da77fc5570a92324266ecb630aae2c3a4ebca150aae275a5e8cbd101a230c21b8cb630a9e2d7a05cc0b9047e3d9406980d519ba0dc418491ff0cca01545c640b99eca034c1b880b915b6155457440b99eca034c06a8cdd06e20c2405c856f23fa000c02a8053148247cc77f4f65a10a3d9466e8371025a437402a812d16c615542a78b3316be0d3487bc3b30cad437657080d115f13d967b29085a3520dc40968ae101a2477457c4f65825a2972686c6bb0d7e367c6e38f652116373a66ec371011646fc069898899af15bc8f94c0999ae3fdc559437186e205cc045830919ba035468690dd21ee08fc6ef8fe30aa246a4332805500a62e1c0ee8e3b210a15dc14f80d503b2075c85c82d3240a30242708622a40b3fdc5314fe386123f8c8efc66523513f8e02a80531fc543de87b91638aaa2dd287bc37116714376686830901160dc466e80d521ba377c11f89cb0a5e27a47fb8980a1bb26442aa899e9a1b337406a8371061234348a891a90cca01540298fe30a9630f27f1d1631fc534361b8808b13ee152c50c4cdd86e248146868ddf237e08fc06c8173025a022c18491ff234219943af80531666154406b90dd21ee3fdc8dc8cdca37f04b40458a129a1b481411f8371025a022c18492192352199402a91a10ebe3434617854b181d34360b98d0d0a9615446b990dd0aee46fa686d1df1a194866508854b13e548160968371238235fa688d2051a22152c6bb52058a9215546864b8794c23fdc6014a5da4322d8a514c34724090dc61b8921f14ba035418491a90cca01540298a291fee458c5784a5da43e0dc409691a90b660364184866500aa014c8c48a5d1fee2e1a8c4d189244328d47fb8b20a43f04b4045921706e2022c8d491dd1315485e06a899686e30c2490b80b90ade47f4001805500a61b2c09691eb06e2336c06a8b0099b72adc7fb8cda86e30dc490eca291fee2bc21b8c54f011647ec1b8521b8766077403740b9a42e02e46e28b6aa36303545b040b9825a022c90c80d50a9e15241848009000e2bec5b391b100aa0ecc0ee86c11b7e195c0bc8681068e0d3c05c52198a922d7290bc08b133904b6210812ca42b2c4c2ac8b36a4232bbc905c55915e547ee2a7855721bb05141588e7909ce42e486ac2d30c45401622190549dff3fdc5c04dff876637fa731c055000538762a78afc9613480c86e479186123bfa1bac30f0f2242d2096c3750a9615340968b091c3a0dd42a4812d0a96153485a830921ba2e7c0688e6323cd05360a682c9200938761ba812d0a9a47ea461c22521a9079e2ab855309ce051415883a503ce38723ccc4c7054a184e2bb87990c250dd61ba88c323a3156459c4fe397f63fdc52c4e6380aa2fca701d1d104b2276636586dd2119230e0968b1491832c1c458cff7145516061d980550cad0dd61ba85810aa6155c5b4834d1c06398c221865d15d20ecc068865700aa2c0232ec44316e516c602991e68b030c3c0968b11069a160485a8e628b0304b42a78b13025a0dd4588834d1c060ecc233870315b2197402a90ae86eb04b404591e9069a0dd42c092031cc516062ab854f13b10dd609683750aae47ea1bac57f23d20d34187808b06520c2422d9203062e1c047f18545097e0e9485183d70a7614341ba88c30b12160445888c10447088c2d852038886267a8fdc08b131947a60458a18a1c3438439851e79bfa000c77cc3a90e6a3be41d24177845e0a7c12681d7033a076c0d08176a3c72c942a78b28a0873d242a791e495db0ecc233412d825a2bb48ee91a91b892bb6096904315da477604583090cca01544ce4aed8aaa2bb2821c08b208646a438091dd201e0c248e98990a01f110c80751dd811646c618491d31331410e8d89042a3a7015433251b181160c243328055133215bc4fb509f96463fdc51b5043a3fe410c2a78b6b167647cc9018b291fee434a821c6c101160c240048007208647cc59a899916ce01541d981dd0caa195c0bc8ebd0cfe0d1c05cc1a111ea02e4036504396d22ce490191b29ef73fdc51d4f3d945e3fdc58d4dc58a922dd2096c12d0aaa152c79e8584825b04b42a785471b8a2bcc0688f3d15b5371682180d11b8a3dec58050439e7a2ba45718f7b8886) (ReplayFast.packedGroup 6 0xc142fd85c89f93022c5a34f979b8a2da27abc39f203e400480d4f4986d63cfe23f83429e7b07743cf4ee9946e399671283e72051383e004913920ca115a6e1ce2507ce407c874901a9b0f42b409c43cf8a7614fc1e78fc8970f017426285791b8528fe02e914e93af3e5c2aa8551188d2306732908c913f01741ed90db1c1d1bee1488602871f0ba40b640b983523ba2059c46f071d022e04585590172154c0598d1c82ef096433289d8811702cc04591d501730c2405c8f5702ee1bea05cc0b901aa022c059921081731bec2ac80b90116324a37dc0b901660c2479f85790ebe44c4807438f861215143858df7236a10ac1c78db6817302cc04580b90df615648ea46fb811602e405991d50aa6347205cc08b017204c62ac8b1481732e1c09880b901663f8a098c1310ab211bc04583090df615e444f85450e161d4446046fb826205de2ac808b13ad04c62378f3f0af2227c05983090a8a1c2c3a88f3c8117361c059808b0a8e152c59b408b9b0e04c42a88b67016605dc6c38f4901162d4c02e8ff123521bec7788a3e826302cc0bb8d871e92022c598805d02623fc27a4cf490aa23f8a7f8d11b23113b8e7718b5c9fc72bcc0688ada996f32cc2a78cb69f2f305c2a78c1282ef361c059910102ee3e5c2a8911b1bbe2c927cbd1012312377c58d41779b0e05dc345c55116e105de0c490eb213e361c0598f97166e46240bb8fe30d16403c02e8f3d13220f6c0ab8ff11ea5462659b91498a9e2cea88dc5550aa22dca880d1010a9615445b35101966e151c59a50eba13e361c05990eb22362c942a88b1aa1d743ac237909f02ee1c2c3a88f7aa1d7427c6c380b321d6440488dc46f04b2227c537870d0e6a46d4881c38d0855440659485550a9e32ca875cff7213e02cc8758e9180b63a42875cacd0aaa2a3a748c46f1d2143766f291eaa13f022c6c380b3213d431e75a8232a13f2cc42a88b52a11b11bc3b0507d964203545784d879b0e2e1c2bc830921e9410e11f91a0a01f2bcc7cbc0d5166505de11f80090d821b740bb8dce9ecb2c7c7fb8a329e7f02cc0458d049b0f458c0598b3899c7039c08f8232993b32746af854b1a0d32762a485551a012e865d085530aae35925d0cc870a9e322a096c12d0aa6153c2a38c9c97372e6c2a6855717b12e6e5cd854917412986671854d14c1338e6718bee8adf15bc2a685571abd338e2a48bf494c3155c61f47078e0e153c2a38ce287ef272448983f714c10dc658b854f06e2034c5744ca1969e034c56f4af7969e035457b4c9995b2034c5874c95869a467a58bcb5f01a62b92588cb5f01aa2bf237dc30923f104b637d812c8e0f337c2a48ce68df715342ab8d86825b32842a48c98816704b405986fb069a2e1c38391490f4f1e9c86e80d315ad1e9e08980d521b91c1e09680b30df60d345c387070aa6153c3d391491f0e016c588921d1bbe2bba588c0d523122c3a3d3c6fb06120dc458b80d51602017489886650e1a47cc73583db0f4d1c1e5af80d522922bf237dc08b192a0c2474686fb0aa6151c5888b5d235203548808f3e8df73a340458c9506122d7c5b380d50a9a3cfc589805d23bd02ce09683090e0e02cc1a68f651f2e110c80786fb0dfe1c046d38df30a8a10a41c68e6a9f2f45248214f878612000c8754f65869a11bc7008dad07263aca059c12d01663a32770cb890a8e2e2a059c4430e0e0c2477080b321663cfe57d8f3b8a8e2bf2059c11301663cfa770c443061211bc88d90549d1b3a342a7854716d53a368d18b728e0f022c7468ee11e76403c38087069e77022c6bc4eff999a3fdc5534dad861236b48cf4ee181163252746c08b1b97154c5a94d7996ae153c5a94cdd99ba151c2a48d6499bb356c66dc54f1abd32565a8854716a530262218f86825b04b45c380b980ba02e25e8c30921560f6c3908e3897330c2479d49d781163222383d1a919110dd634186c0825b0c24096854d06ea1c1c2bc83ad0a8a1c042338afa8e0f2e641bac12d01aa03443838bd10af2275c1848375132d275e09680d501a21c1c4eb858717a1275e5e883ad0aae15340b989d70af20c245b5834d0a8a2ba4385919e97a3022c2ab8b57169e022c2218adf132a11bc1d987788e0f04b45e88c950af20eb42c3854d01aa0c245ae834d03d2412c38381d5053e30249104c9581aa022c5a780d10a9a022c56f8b5103d211bc0a28eb318b715dc5ad4bd181aa04b42ab854d02e6022c1848b570af20eb45e88c95069a07a4825870703aa0a7c66d8c0983ea47b25e8c57906122dac1a687571b4e467c8f249d793ae32545e7c057240d0dd602b8db6825b04b41ba8aee8b0f110c87f4375825a03541ba830f01162c345878e8d21fd0dd6096837501aa022c5868dcb19ba15e4881437581aa04b40458c9506ea43fc2b7cc8b0a923212096c12d0b0e15bc2768b99811630aa2c3c12d047e022c18491a1238a2bda2b7cafb0a922c02096c12d173215bc2d980d50b0e2f3c02d9188979f022c5a74b9989da2e1e0458b548adf022c09285790ade484c12c8ee10a9247922b7c08b024a016c2b785490f4d15be02d909e89db0c242bc83ad1e7504c618491de825b022c05c8b54824b2d5c2a48b5081730c24863408b8ade04c404580b900aa13b409240b98ade04b406a920b017115be098808b024a154c2b78b8700aa)))) (q (q (q (ReplayFast.packedGroup 6 0x452c03b83c7218a399c5b241b9837208fc84f835b84b21e5c0ed81d703aa0a7c0fa8de2837302fc18391df00b2022c6398af480cb019470781b900ca11241ad805900ba14bc90281248a5f022c0048ee9154a1524555435b860e002433291f31d1a0d6c8ce9205221a04921adce8d1bfa0d6a224c3070892199402c808b215a400a224c08b23e6400a1c0ca7f0a9e2a0a120c6330c3901960dc8fc900ca46ca0a3c579199d048e16690750481038e244909c80cb160402c83070caa374c32c81571d1a01946bc80e303b605e40d08a2923c5038e02c83071c121a9c0ab81d703aa0a7c0fa812900a20e041c691b680cb0c1c02c8dbf1c32382434986551ba6055c05f852f240e048c0a382370476038c27c84490e7a19c471f80651d1605e408281af01c2095417b406583b601940ea81f5013d28a6004819d0336093451f45819bfa2d5402c83070caa374c33f8009000e051c1d981dd1e7a16040368179145223e239cc4890689051e02c83071c121a4c0ab80bf0a5e481c091823b01c613e422481470d621cf21adc059060e382434986550cfe055c05f808b024a14bc9038123047613e407184490e7a1ce43588713028e0ecc0ee8f3d0b0201b4204835a81c7127425280e2a21b0eb42bc8eec87d70fac1f18540a1fb123c1f5834485a30b4488d509d80120d14854909ca17f1c0438f839987320c5284ec3e5217d403e27390c89e1f02fc9104dfd8af20eb48db41b983722bfa6e5c0bf16c131ce06a808b1a6d2a765a79205146906e68d880bf98e6110c05f8307153a0e240dc8544953b31cc2218a9d017d33762218307047e48aa54ec307153a37f265ec30723d131ce6398aa78a9e2dd2354c6a904650e263808df707112a7600183870ebd1bf637e831883730e1c787412b860e43f2058c16d016102fe0dc80bf1b96154c54e9205037228e454e8aa70e5e0c1c00180530372108406c812b01ad2e8627383a4825748142ab85530256287a553c5570aa606e432e4a9d8aa648a21bdc1f922f902fe0dc8a9d017e0dec5538a6d1742110c39786df0cd63fdc8868c58954f2a7405f837b03722a9c7fb8cbd0a9e31f466e4eff835247c26a2cf7502f1337666e8e0f19a132f60dc8eff1c1e337463ec44318f92a9e2108aa70a9e464c5558c7da0861cba1bdc37b240a28aa1bdcc7d22aa06e48d4837a98fb06e490291ff18f3153c51c437ba40a28e42a7900e817f02fc586837b017e2a740dc872f0d861b7c84e823f1af10dee05f81b902bb110c6bc40bf953a02fc210837b048a0574183872f0006014c4ed437b8372327a0aec1b9061e2c4c2a790b4817f2a7405f8c73084209142a7830722aa1cbc00180532352267a05fca9d084231cc2a78245088210fc2218c7908420c1c70780d90012035c594899f02263fd4815805303ea0f646df86651c320dec05280a3046e08ec0ae815b017a02fc17b4c79888606e47464c7383722dc254ec1b90116456c54e8d2918e632f42a38e0f1a4d2a7663e808b153a153c2a38b0b011645548d48d4515412a760dc808b18f2488c54e4c7d888606e4210808b153a153c2a388b918fa35166a08ff71c1e331a54ec08b153a31e46a28ff70a92330c7078d3ca2b706e4183808b244e34a4639854f0a8e34b46938443047e477c8ac80530dae27e48ad8dcea457456432a52278116489c04592290a9e2d22914c1b901162d12913c443244b2c2c911d1552351487e02a8a0aa43301544be521383b607d47b14cbd81162a5c7fb8cbca2fb07f48be520b860e0ecc0298dfca40f0c1c02c81571c1237f435383a9074a0e8c25f83d90252422c028520580123992807c009201d47fe21080091cca44b28fdc461097e0d0c1d2834707520c4a77cc059060e42ac77c8dfc879f0d1c086c3cf021947e633384dd09a646528f6c05923f147a6001872e8bb3176488b51e580b2195a8eec3071bf946fe1d6857900123bb26e6c4c51b993eae09480df04653b363538128947f07d47d541b99f920c1c0dc857921fa0eb48db91b28e3328fc71a8719068e3b328ced19d147946de004805b1dd9463e0ea8e61853e39820dcc1b916a91cbe00491a28ccf0e9c8c783a48b6311fc1b683428a0b055c3978428837306e422185051f92002473285b308420c1c06c80d7025628ec2d8899c825707a48258fb102560752282c667037346b4282412b825606e28d3d02b05a30b447fa51a38e6a1c0c779519f8e0237dc779cef3062d199e58a844301160024333846123521c048aa8317068e0d0c59f514f9b8629d288dc3a71eae0e8a880ce6514e943ae1839208a187047421550ad9c1e427e0458cc501163fdc54f508d98ee152463e5029a1860382774d0031dd21524807ce651599400e69f85491a8d14167cb8b550a0a2c527f8c5e50c861772282c42101b2141406b4e0f835209648f586c50d92374c6e381790beb3a0411945058afe0c3c2ae855b08423f24707850509ce135426f8307097e2de42bb85450ebe37dc335842b23d611c45bb8b2720060f7c2a0847f0bea46dc7f1c5e10bf70bc480445059f9215fc187855d0ab60e941d483070bf626748fd81dd0a0a2de22fdc3a5074e0f9c1f280d9231e17ec2bb8b79028a0ac484890ad02e204e22fdc3a90afe0c1c3af8f790cd646840ed91eb046a075c0ea81451f622c9c15481f9205e) (ReplayFast.packedGroup 6 0x47a44ba51ff8e163e7a7d4c3731f51454e6428a6d23fe2472856c39116e93a7e2218e9e9fdb07fc3d181cb03aa0abc0df8fec9fc311b412d8a6f94de473a3a1c7350e06110c8a94391847e42b4604438d88de0e341c883931fc10e366d4838d0e61132e26587430cf9489e1838eb4a4431a4c08fc11f01cd3ad6237825d236e37bc090811d1d6a3c626f7c46f1bde10aa8ddd1bb0e5948766638d4d08e209746fe8e1f053e1e8c55046e38dc60a9a366c34d03521b3290bc4ab0bc1080e1358203033d481e2bb8b70a40b1c0c39a91529cc70c1c73150ed9cf6072c8188e98972b31fc5ca825d21d9422612e9088a3cb0d1c8f251ff8382072a613cc27216634ba312d0130c493bfe6cf8dd31dfd47ee0c786cb1dd33ba433251f18af631428f6c57b16f147a602a91e7860e479a7c2c1ef0552075a2fdc5f30bf53bee26287350e423bec7c251d383b6463e8c781d6a37f0c1c8e950f9a1f23762788c1a916d1384e8df8dd9053e075c0ec81db03ea05e47098f10a37f1b6436b8d9f1ba63514788513da2aa44f2774c4710d2a37dc7744ded88e2110c6f68ec4a34346848d151b788e2097470487310d26371c073811f1e3146ce12e847121d9375612e84711ba946c61b6833ea35b110c6cc447988f21ccc33e51a980ba0164551517d82ae04a2075c44301d5456e6b1857b1b2543662a98c589f570c1c86c8e090e6227463528dc71f55270e4e1857b13a130b6616805b14c9452e2bd8b54a257430c51990e180a62652861c05700b625ba779c4431de53d2e2218f4aa15b468439a50a58af6130c6fac4431be9427e1ef83e5211a1502022c00901a20112846c3c509aa0e9283fcb2d0af62c7a83ac70121ad413e5f1857b178d1af635e81789fc719ac3618efe9ef714ac32843998af21c0c39083989ef33a040be4efd9dfa10aa7b2c44321c53c3e11f8f7e9d073a0c73d40bf817e2d82774d0c31d81387e02c81571c3e3822771c30721c2195a766c4c7054a399e02c81571d9a3822730cfe30bb938fe1f38a3a8deb110421f86f49c3f1a4c0734e0f8766014c0dc47158e2a17ba6ffd0a9208e14dc1f94241849a09026fec4711bda3c626f1c05b00ae25da6e5c05500b226026bcc66b21f132f62f985dc994338640514c99855a074a63ed07506090e661d6805d07312c5e83a8f149623096472745fb8bc217742fd8344953b0bac3294a5d8a1a0f5a51fc1ff1fe903a612d89d8808b011486680e902c214c47994a29a27210ca458c2591b711cbe221922280cb022c0328b468e332b740698b408b0342342ab854d1a8103ae18390b281d3058402280af2199019603280e91b95038e24985e080cb038c02e806501d62c42032c0e300ba002403283710a5f2dd42a78b7086e315e41d6871880cb0194004910d06e1038e2c088b118fa1cbc2a985811162110c071852f240a0c1c51440e38b0222c40718b530aa631f458648b1954e1cbe0718b70837b098c0de458181c601941838b171942481445883710aa6160464c452f80121cd4381842923f6109a075c4431979038e5aa920501c603ac8529205060e3e5c2218c7d14521cba075c065060e28fc52e40e396aa481418380e3153a2c42071c0e316aa46b46e5830f0afe15742ad92050226002458a8b27147614bc02c902b1fea0f941ef80452026378c2bb8d7916f203ac47c4de3a40a43ac51d4dcb80ca2b9a6bcc30706aa195c32a858b1ba63a2a639c307076607747bc4b1180ca2bde5b080d315cd01161378493008a445251fc8b11dc601642a691df1931038e5aa8a3f240a019418380e3153b110c39790ab1475038e90288b100b219946db89d90aee096c0718b60947f28fc7cb4a5d94ba3b8c069854915d128fe5aa91ad240a0c1c58a91ed147528a68558a2a916344ac54e4241853e08ca075c0eb06860db42a084d3048103ae0048007066a03ac240804923f240ea297d205001240ac7fa83e51e6501160ce804501f1038e0698be301c62f8203bc3071bfd01967e4807700ca2c5203bc55300ee2dc2095c2591d3501de6e580d515fe04ac03b805d237e01da095c52f0af204aa297cdcb01aa2bfc2978b548e7b07a48c7904a8a5f0c1c6e58259240a2764727869514762de40ab852f213918ce7a98e611cfd14be23080e68893096483f435b8bb2156a122c3431c3e17820dcc3550cad01de5938dcb1f9201dc7bd80bf060e055c02c80091c1219643538dc71452060c0eb81d5053e07d478c812900a212fc1ec8345074e12245ac40bf81aa2bfa03bcfc91b960194458806500ee01941838009234e322203bc0d517e50196032823f06b60c1c03280770b0206e4319805d1eca481451d407780ca08fc1ad81b900ca112403b852f1e1d01de05f8307011a477c029805b048a2bdc06a8077209e262a03bc0d500ee300a122c30723be016c05f8af7060e477c02980bf048a02fc2a38b10848b0c3c2d981730ab609144cb41b983720192338c3ad0af242fa224c065047e0d6c032904303720c1c22485811ef628b490281470ebd18ce18391de8b0301648ef4449817e1124910852f81aa4872224c0bf20fa02fc03281b9011a37f418391df00a611242bf80d901ae2bdc03bc173061e16cc2ad916f0012262c8a588a1077a01da224c0d5164203546aa80d5208605cc18785b30afe156c1838009242e)) (q (ReplayFast.packedGroup 6 0x75414f81db046645b40bc427180ee2d0a0e0c02503fe478413841b38352376a096c1b31cca07040968c5f0aae2a047848ef884ab31742a78c60838306cc0968259060e39940bb918f00b2015453a81e9130106ce6628259025a0c1c0bb918f00aa31ec0f489fe825b04b4593825900ee0c1c732817700b22af48f581a90d92376c6e385f4825b331403b8065060e05dc02c8055153e09640d98233053e075c0ec81db03ea376c7b181a7025906ce12c86d90ade367c8f5812d93fa42544a2411f991a1c1c62c40778a9201da08dc059155101de0d9811b060e01dc460811f1fee07047fb830711822544555834f025907062218e430f22016446d41b382360c1c03b88c1023e11bc2ae802f0a9a070445181cb049a387c8a98549060e2304128846f0842464c55590550f2208fc0d98734825b01646d6411b8a9a047c2a4807708de046c7fb812d04aa110c721827c84ab249453b834f00b23b8a096c46f025a0d3c2fc8ee2825b095421f84410e5e11bc18388e300b2055c70487311dc61a4c260812c84fb3be446a42558e5e11bc77c8dfb069e238a128c307023906ce34b86c30dbe05ec0be83490462082c1288255054206ca090c29f03a5047e2a4811e823b11bc12c827d1bde048408e90c684fb09642378e090e624884224411f80ee047c1968307118211bc13e8443200a390c3c8872d0e6a125c495427d860e09f2196c11f00ee0c1c4a4832d0886390c911854d12310cb618380771292047c2378935069e0cb24b0cfa1062925262378259239e1a5c36f83490005125e34886df04b20d268838232823f0c1c03b88c10236047c1a4800d13290d2603b811b060e2304032827d088640143c8873500b2410c6d8854d14d909f64608d68823f0c1c460846f00aa38243c887310d26110c6688259023e3a0a08dc07700ca046c6d8807708de47bc51d412d869209f208dc46f001a2c24075ce63239d01de2a480eb025a28fc03b830708e2097470f802d00ca002c8db8055092e110c6fe91a302361a5c07344978842260c0098a77225a434c8d040778a9201dc075812d147e00b41838497129242ac8d691a292930c1c55691c315a5125e09680eb005a01dc18391a71cca2b4c3c18496914707048bc412d81d601dc0968549060e11c412e91b71146110c6fe91bb084d228e0c48307235e4872075c54901d5160618384491d06017402c8a0f191a2ab40098dc08adf069c36c86d71b3e374c0c58f751d7909262c08190825b01dc6a4412b8886455c7c740eb81d604b42218077060e04ac2388ded1bfa109c39686910492153462f412b888604ac2b7830721661534646456f9df2399424bc54d14f104ae2218307244604ac8598cd2825708fc22183071f1e04ac85986df00b2468c0138aac81d704b4221807702260c1c0758c2708e237f4213872d0d223314124c9491d8103ae0758077025a092421080d9092e110c13b8113060e15bc238825d1bfa1de414f83a9074a137479c88a31293046c8db456f80ee153463f4249888625d46f692231a5d04b603b812d04921574183894916f611c4899856e92930c1c7328b7b08e2097470f854d14ed0926032830712920924238825d2266258466881a723f52586238825d1c3e46dc8998055141a2aac84a895084930c1c6788d6f22660924230911712d525261838e6516f611c412e8e1f15061c1e77486cb0dba3adc2c0d08b1e3104b603b855d1a9a331c2c0825d08e2019418391b71dd2387c02a86cb154228040c79095034e2522075c12d00ee2e544b080eb088632042a68c8d0e0e323a640ce651df215342828a7a972b01dc4b0844301d63d2c6f692231ae125866cd8077098e0a948448d988e0f0a946fe412d80ee04b44b0872f0a9a1c1a4b0c077025a03ac59f470781b22e54640412d9a9a46cc6a740778a9204b403b83071a8e00b42a390b32262110c1cc8d8e825b152403b83071a8e1c1c8e1855d060e44c43908b8702591c1e18391c30aba0c1c899913108c21c8488b8b8712c21c1c124c05d060e09224b0c54712c1351e03b8975860e46bc85945ad8a922df2124c1a70e3501de6a58077049216b42a68b0c8f0700b4221823f22be468a2d6c549060e2d5c22190430e6a1e0c8d185ad004e1b7433285f980b228ea2d6c443047e170421390f3045d09c60e581ff04063fba124cd4b1a5601de6a385490a9a10841838e6500ee09c40168f4904920b448a342718a8e036413880771cca15242a691ab04933be48fc897480ef01dc01682491e92446c7fa83e507be07e40fe8541060a134c7fe82ab21a901de2a380d900ee09c629f847f06d617e42f090cf206209c42d6828d0ae901de73285470a9246ac77c9223158e47e403b89829a8f15242a691af244a351a7d5c25918b1141615290670a0a1cd436f823304b2299c7a58a829d070c1c02a84489a97044c21085491d0635b46a58d9b1f56110c77c8ad09f570f9c8c88e869d0715342ae8e83024a3d2c6444e838a8e15242a6855d21063a0c0168dc3054a131c7d5922b22013a0e74184432005420e152830723d2110c67590831b1d48b62218b56a4573d2c5664e83854a419c2828735153e1b7c741522982ae096435451e9854a419c39a86df0466096466285051cca2a02282c2a5098e01642824fab80b23eaa743c3e71d0d39960138e6492eb) (ReplayFast.packedGroup 6 0x1a0e18486828d2b069c8e3468d88864612331c6631b9d1a0e0018fc68ccf0f6c7354649869e195a2f7c0190015098613085ee8c7f00ac80e460f86a215a47ec83308c0312dc07c45f58c023efc25a84368bd7067410c819e8b37142430e4581896212dc21b4511895614242a042ef85de03ec0b5445988b2115a03ac075083d10162888640857f114c21c40ef851e03ba031c30903520d347a18fdb0b0239ac89287051b4e13d46e9817b057e09c4031840507161d5a202c405041e0edc39386d503bd16067a185911fb515be18686648a0b09bc014819c81df12c407744c189fe14942a04497834e3d840bd446b80b245f21f8c3f117f22fb42618bea87e3325c26484c7190503ce1f880f30a623ccc79a4465a17a0fd20fbd13903ed11562088f36887f166c7834425963610067848b208703081410b81d6832f00940cb4371810a104c0548fac843b115421b41f789563f320c5c351065d05d627f84ab02b714842a0412b80ae0ebc1cd4105869a425a072c6f90ec5017e02f91a5060e05dc0828b4700be157412c8065231e27640f581e91bee04ac6e080e482570c3c002800f01ca0f9c71283a71c4212fc77e410584b2017c8c781db03662c5202fce0300be2d1a075c9ff00a62a7a038cac500a6287a02fc25913b2017c18391550886399412c918f03d201c40bb40e5947601de029899c80e3467402985571441017e12c805f08de29ba02fcb1504b206140958259060e463c0bb81db0f2a376c11d82370346017c235846508e209648c78b471cca096406c8189233a01c414f81d9042e081416b82f505da0bdc33986eb0d3e19b43d281050bd6192444a86b7117901c612c82331c161b6404b81f70d2240a202fc05f1cca2d1a02fc25900ee10fc220918f03b6376c0d1879504760c1c87d80eb03120dfc55c87350e0610ac25f83a507520c5402f829f0c1e07640fa82170322081436582d70d2a0a9c07286e50dd9017e12c823308921b6436e86d70d22367c3418dd301ca039c02f8d450315017e12c80d9031206940d1862f080e102402f879503b607540eb82e7040a086c10e90cf1125017e082868d0d3208ec0ba869b0ce601c40ad805e86930c343cc432da13a4032168c3090cc90a8e185913085030c34398427186120cba128c02b1ddd06f600e81bc840700443b841d38af23b720e0c63f0b9106be1e49144823f047c26f8666830b069c2b78233053e07640eb81f503b63b3c0c5412d86d6396a08fc66709aa465203bd2051bf61de434b86df0806039411782830c5d00fe075803f060e01dc1a68c950e1a489c08f8e01098a42ac51981c116b1047e01f846f00ee0d347008c950e121a4c6e38ce304b213140758b1e80ef03ac01f8077060e23045a840eb807e469408f80eb004a007c01f812d00ee061402c88df1c86155c55f4185860e00fc23791d881d704b4032800b001e004c183803f1d6a047c237807701d609c402c920f1dc503ae0e080eb143904b608f8307007e3ad42378077025a47bc538872f233904b60e08b6c823f00fc8d2803f00ee094459140b19cf6072c3d181c105ca3a6201fc12d168e00fc058802d16aa0dc402e8307023e46dc6c8411f807e2d542a7805d060e46dc8d690b2807f2d540588dcd16e2019406c811300ee0c1c0d7829f007e153c73f8553030a42cc899844308c2047c5104185959a1e0c53a411f9ece0ebc8f2403f805a43f40ff81cb0406002c0e9816d043e06047f2803f124102c618380b1023e061485590b30e42110c5c391e284fb153c672418584fa01740c28dcd070229fc66e855314cd061613e8307035e0a7c02e8065004e0dc400581d719ca06142a78c5f19ba33aa13ec07719c1047e18381af053e01740ec81f5116102c60588307023e01648db827d19a5047e58f80b100ee019418387071ac22ab4013800b05020a7c0ec81d703ea076c4588f6300aa047c0098a0e8503096486e8580816302c4667827d860e01640bb40b180ee02c414f8b5114660194013800b03b2075c0c281f503b6333c7b18b0c81630a0403282a3016229f412c8e83046625f436c8f5d1b3e3b6446d40b182260364032802721fa002c13e85570a9e0b440ec900b03aa0abc73480b084fb0194013800b00ee0c3c13e855b030a0754168c1f51c6e2c7a13ec27d0aa6110c8d186df20863eac11942a380ee2d42140c28105430a946b6428196b60a042a78307163e09647a68e4f22b50a0626384210502464c5558df50a0a154c5574281898e0c1c01382810542109436e823304b22c7a150ccd116223592140c4c704fa3d2c21286dd0466096486c427d99a209647418633141906be262805d226636fc4e88e08825b04b40d7827d060e0b4213ece65147509c603b8abc835f06bc183827100b246dc5a54271835e04b406c90ed146106be09681af060e0b4401682711b8609f42ab914e84fb0194005827d00aa28ac009896e84fb108489691e684e3370c2fc8dc3060e19547048dd31b8e09f40fa8a3b00a20f6488d41af825a0704138812d035e0a0477c8b0b0aae46ba140c1c1084229ac8f38557117106be09681c1035e09c602c8a9e835f04b40e0830704e2479c6df86551c1238646e98dc704fa07d454f815700a2027c1ec8401074e12fc7338731053e0a8c150846b03ae076c0bc8db3050206bc37a427d83b2))) (q (q (ReplayFast.packedGroup 6 0x24d60168934992f001c64b491981a224623b8c0210ee11b561bf86d48c330b94795425181a60942165c2cb0c312c8e06a8b6c8a0f12cc283463d8a0618f22d8c0210b610e1e1858386898312cc229848906ce32f42608b23001210ea7a6c1f91f493d2e82e819a8eef00843504175892a05d2378c2591801107620e80c8880f016c5aa435780ca2ce210dc21b0de1084e203856304261ddc1ab4e5387b6358a470cbdf189a347c01f8d7e88ff096c12e8ba682df11fc2a040cb82de2382023c5410962032c0648225008d17b612d86cc895312a41448e530bd93d2612c89b68eff3a140bc46eb887a1dfa371c6e30dd53d16585823f16913cbe186856f0a890ba676a843a82df069c54041338a4e0ba4099816e953b14ac54e493b83ca0c1228cc4dd074d058e28c80dd02c5056e280815a924f19cc49d81a9124d3c5629184d307be1502729ce5302013c26244833c8f2708fc0ee87931b9d3c1601590a8865f0c1c1974efd84d609941824ef9801a370239cc0270e713bd64cf823f131928a6244832d1cc229b42668a2894db12241f283df0a8229b425a8343001237b221fc417087d3bce3808df71de53bbe183834d173247fc2a2479980ba1e620e1c1c3030d3ba61d7903883db0bfc0f68c26833700b40cd418b8612062a056cc97056239e4005813d015a0bca749c1dd07623a4a179c2f31fe531ae56e8c6b15d53b8e5748edd95c2110c56d4ecf81f203ec068816e98d711b4570491b9ece117413b4673923631ac0d58c5685c30b843394ec1834e06a44ac4eb5999235446ef8bc08c33186475144958a7214fc24a4eb180ae197a752c05712e93a861dc854098fb0c343aa4b4b81a62d2a396c30d0e59226e184854491270f7c44942eb8bc2177c1758f7a858b0b14016889b0bd631f274cc48508a311442a04e83a31a3a82042c0851f8a021a734c0651b5f0d346638eaa8a6314c4057917282a708046d782c902a538e6045800a9c6f03ec3a785e0914715ec1ed88a29c5f0d1c77a845c8157104c05548d191ba234401f88d2829f06dc1328198814f07a40ea8065001605148778083014e086c74b80cd0a7a053a713c15508c203fa70dc007000a3856244879a9c230d14854852309fe42f26fec48922e137ee10c830305fa3fba6f7c4b5242d1986262842900ba0c343304ded887210dc266847d0a81370e09e81370592408a6d5c3b3202902ae055917492930a2c0ec894903ad031e11280c69ae30d448538e8a9adf462c01c4d4f828a484c73c4d4b9e6603fa678c1ab1db233c42b44d479a8e0d347824d479d4a307a6a2c4550ae933c612685e519b905c609b81710275338e1aa81b102f642842b44cdd891a1782663c4611e3e0c5a37cc437097e1be2078c0f10279325e79784e5028a0ac42d3813a992b39e41588624984f075c0ea82ad0552309a647c02b068132068dc8d8298ff12041b6845c92c31c2c38089611cd531ee273902685770d3415d4c619afe08fc649494398ea08fc69c42bb86aa250a0a1c2bb02852db62718b6d08752d2e2458b4a984f07e4182479b8f3610ea5cac57718e52db627181f708712d2e21d802b0f352c8e1a290a91c4d1cfe270843887df148c00480050e7e0c9c20783ef086e133472b4b218436414a0a1c11502851a3e27c868e86f7007c1bd4b118a7e12bc7b383f4961f00841b28340961b086c0654b098a460fca55cc2b305ce0752556ca830c7517c602e921e87db114421984a7066a0e941f644a7864e001c21c40c38812129c0198283018515c615783048837089c2b8841a850b0a142f84a8385a64062323c52702dd0a7614e84bd021d05c61748170840308046d145078a0e10542a04221883208822ebc5d71d610b7e16f86090a3a191a53fcc4f171a097c6024a7d8986197a53bc1e1204a061a537c4e70562188a3bacfe9060a0ab4820461586121dd478144a183b2402c15942e38c2a375a081c4a105c603740814a6d89723842535c23f19d528c6247834494572f2411f8b96920f08fc48349d1965e2d0456e803f15e925f618587571b4e44141c28e6a92eb0c2c6db4699834e1a62177c2ef02dd25ae85a8b0e8d5f08fc5b5465d966e19745af42c38b260b0a17bc2f70d5e050a4a4c2ed1e2924d680d90a91c5d249607b80ff096e1de248cc02302ca03da3c8c0230f2123ae0159198918300ac37786e10916094489f8523117242a426885408ae7064470a80e6808709bc2498f67005a3e0400580431182411c2b985e0918312e42f048bd91d608fc47d48b9886e3d1421d48a3898636f236dc34d062515ae36d833287330a8c1cc429189fe150426085230bc6177419e82910ad643023cdc3450a4642a421b9181223916f62bb86291bae1d743cd85bd1fe2184244ac5c5096a03f4301826701f5224e1dc83a28f4b0f9c7db422180f2088222bc4ff08ae12248548e2f0689107e065841f1f811e66262865e8f23059472f877d81ee1de614781108ee30d948cc437586ea3a4a3b6c3db1c711d8e33286dd1e311cd62448f1c8e630cf418e83a28e5b1dd48da47278912406a384c4611b511c1e2bb85448e0b11bc6d444c98992399a37ec57b1c351be621e86fc8deb014c87b46ed84b2463a372c0570af21db236ac57922b51ade33a86548d3f069c0bd469b87b23da234cc3091b56063234bc77d0db1) (ReplayFast.packedGroup 6 0x26e62448a9c935f15444ba49ab87da15024d4c309061634aa4d0c551060e0c344ba847b1a1d25d6184830719f1249e2bc89748d631c8435846f989121be42d144ff886e13fc21d46e7a1521b9c1a147238b46122427f84368ce7249c3398723036232c21bec5370a420df419e497b874e17ce26b85f292ef056c1d343c5878a0eec2a0494983561e22464c05300b2262a3d0c3071c791c8e0d386728dcf0dac2a041b5836a06dc1824599875a1662300c4ab0c011afe23687508d2f1b9c4a4462d808212ec1be46278af2282a307c1ef0b3d183636a8c5b22b512ce89c84b30a81182e02c89768bcb017402d897283c300846dc41c3801e07840e144ff805a13fa2e9c7011bee38bc18b45d18af61d7a2e1c68f1d0a3aa22e0c0470e161c04663833089f706c4307438b88c217821a9c05d0af63e52122c245143e15444fb4245848a287c2a78a20857b016c1ed8270848b3d8c50f8547143208fc34b8245036206a415e8ead0db21b5c3c29159087a110c4c78997008e10dc2308e73118e264c4d0801f1b710af650f854714323d8c12281a90362068434b824d131e06747c0801f11910916122843d0579091650f854714323d8c34b8245047e3df40bd86bf1b8e373c3ae86bb0f0a374c2a7804706a6108421b89a9008e10dc1a3899308c209341838f3509122d2c80f901313420a7c12e85d11e161d5430686270c3e26e21a9c5d3057b287c2a38a191ec61a5c1228353047e05ec35f8dc71b9e1d743608701060e0c642e085c3057a3e2430584fb0c5a1e8439183b7071619922e9c443132d091611f817b0d821c0435d874d1efa09342a78547008e392c7c1843d0bca174c230843713f63e0401682451e26285a2e9c5470a9e08fc7be817b0d761d3436087011f06392c21e85e5060e265c2e98ff712f6199402d805913f22c8c4e045d3887a011c21b8489005a174c4d045e5849a011c4d4843713c6096c2b485e51f7526a64d4825904ba277c4f1848913d526a612689a913f6278c4d7825b01c6285a4d4c9a916963ef44ef825b140526a64d489ab04b612247a446979ec608fc50f854714320d347b48f83062e10f434b8f6f049a3aac0d4898e9edf08fc0238ead1efa1b640d48da71f3e278a34bcf63143e151c50c834d1ed20c5c21e8f83008e3dbc34b8461086e265a34bc6971d593dbe7b18a1f0a8e28641a68f69062e10f47c1823f049a3dbc755c17b0d76369c3a685690bca179c7558fbb808e178421b8a169f3f10dc755c4611d553dbe0d081b1033a007c4634f69a4023d8e50f855313b53cfe0238ef7801e3dba6dcc0471c29038e023863f01fa038a175c26505d534362308e5e8c9f3eec32783449623009c71848b788da473a073c15708de039a13fc34f1f0509862e082d904fe098245ac3db065f0d3c19748b3808e3d72457c57b1b19108e2118396915b016c02386ab1e42477234dc3a9087a0e8c34d843691571b04365911e86271c2c3808f9f06251e562bc83ad0a8a1c041894717808e36fc001871d0d631c0c0e943cb802a0f2c193414389f2050a299c4b102b5050e25185330d62050a35bc41902b5167601180b680f301e477b457385a6167485c4375876607741ba908e8137446449a409983b20e9c14f84bf08d5025e18480970ae6039c7e986930136382204bc309012e1c34199809d013236e204bc66b215e025c0c845b987b20cf22dbc3e90a8110be12d90f882630d8423d8342808f0d5c0238130880b1adc01d431d863a101445985bb116d10162dc85b711690c7645788ad0b6a22aa14cc5771b1905361b08f3e82370a6483c407780ba046a023c04700ee0534686814d008e06a48888076840701547b4414d86ae04662a58b6880ef458c1ab4047964e011c3458356808f0d5c2aa8047047e2dd2023c3570012046406a80071f922c447fb8ff503f201dc1b28f550682053429483f3077e0f0c2a080470962080a03bc113017e0c3451d83570a962da447c80cd239201dc02d871716a904660458b4700120d5c2a8854b0e6604642ac8555048e2dd457f8ff7147601648ef830d061620ec41c8b6116aa16442c68f631452101441f414d86ae0024003832706823d9c832842f08b244e4831411986ae15642aa82470116002418e8b75168e2bfc7fb8ff506823d9c20685290a5a0fcc1e18f57029a267408c829f0f2510161ab85550a9615442ac8009000e05f454187950d7e19041268dc70a1206742f58231064e0a7c1b2904905f6073a16ac2d508091cce7eb904d068111d639984749bbb096c6ee4fc58a8e17662a485d89f7f15e47df47998af20ec43cc4fc1861a343a7dfc30b1fc61d7a7dbc5791f5b01744ba4faba30614f40664fa58af22cda6bcc25b1bd235e43af4f7b84b606a46eecddd1d593dd618591c49ed307746d94efb85463bea7b1c009068200241a283a720020e8a3adc4c30eb53d8618182ff03e632f655c81d68be713342a042f18be632f42f082f121953cae0168eec926b08fc347467d89f219f2034c59100d113fe27f906512692c468688ebe8db70d3436d8f2106611a3e0d8817a894b129434742df857a0b7a072c30b01c902b627280ac897312e458840a78026029a53bc30314ed29f62bd8a7c8f2303443c844c98616132208ec30902393b361868ecc9183034c46040458af244da021c0450085)) (q (ReplayFast.packedGroup 6 0x77412185a104461af4408856510350b0e03389a1061a0c2469a833b0a961ccc1218d728433278c0b6c0471f5e05b20f9cb5303ba26520b6c5290a8211ec25780671342152c0ca830903aa40b40b641958612088c0b6c2431685019e157816d00ce065429481f3058608641cf8047087108660b68067032a14a40f982c3055e08642568e570be60fb2161c4ab08a108660b685591c52152c0e4816d03e6065429482af00ce0a4c7fb83f483e70654157816d00ce036c4d0840f081a156410c84a7079638a4271854b1ec245fc0f94219832a10341578067085a0e920cac0db13420abc0b68067074e3dac2a584e3008e15641d1832300163d840f98219032a071a0f9cfef03aa402c17e81f2852f163440c429388f612147178175090a11ec71783df066a3a642f984a682eb224c2f983a080cf019c0b682af018e156406d89a1008e15542a58aad02ea14a419d903d00160044192832303920e947fa821920d2073c2b682ff05263d842ef81f320d6044c6c087d71036222c14b82c310d105d6815911b00420722063c047002a002c19d8f6a80cf05b42ac806706120c344d08d3502da0abc63a80c702ea0b2c4fd4175a3360f0c00a8f6b074a395c0ba832685970c3418487930aaa34e2063c309061a31d44d08d3501b634ec0b681a1053e075c0ec81db03ea05e435d8d9f031a32fc0ca855503fa34e45568b170c52250c41f40679d52019c157816d090212441f38e2f0745019e754816d00560b541868a13055e26840b68481092238bc01582cb00ce031c1c7c0110495031e1868d7b018e0bd43d885910b1a1eb43db821f05a60c762ac81f280cf0c3403380c70f6a0bd655a80bb12a9019e4338365161e38a446184590a16019c3da42d5808e379a165c22708363b1c1a0416d82da25d40c1c307061a343c2458bb082db0c1c1848cf9061a0c1c725816c80cf019c3ea416d82da0c1c690417f804e02d20b6c307061a343c4ba847b055e3a1416581d903ae05b47ab839f043240ac7328021040a060c17d81c482db0abc16581d703b2036406d89a108f63a148178fcd03ee1bdc02382bf02fe05b2165c2af01b20b2c06d89a108f63a1424283bd059e0be417e8ab9030607ca167c47b1d0a036424282cb071e0b5406d82b306020bfc16682cf20150b5639d86b7210d0b3e06c827501b6268423d8e85205e08147ab8fcd03ee011c0b6c2bf02da38f2165c47b1d0a121406a84e30e763f342878170858b0c2467c428b8c520a2a157c30b16a90a2e05d87b685130c241858d271a5e2684694830719e6036c698905b1a5a18a42f3888b22ce18e4284850d094d092e023800a81b70c341858ee701b63552121c243110a21842b188048487090c3fc855f1005090e2b2856110bd036e4d4848901b614f426781430a12011c77541438c462a7430e40db93521214244848b1dce3a844d0830b060e3b4c21680db0bb6194c30b82f905f6175c0a182430ab2341c6848bad04ba0b2a0a1c9a901b6176c24284890ca60bd479a89a11d423b4c30b842d09163b9c1858307049615742a581431939092e4d480db0bb61214244865305ea3cd475082fb0bae0bf417c89a11da6185c216847b0a823b9c18585ab13f20d7c2ac83cb038e07cc1678b511aca322c50681dd0639036e4d08ea1135212142448ed3085a139425f847b09163b9c23080db0c3e0a242a5842d1d4226a4245847b090a15042ac846113423b9c244905b06be0f2c145824b06160abc6b4830b052e179c5ac42af86162d4214ac35f004238a42068ebe85170c2c18182ff0b5607cc16a82cf052a0a2c14982c50e8212945e18d61055e332c12f880c894b0c2c18e84a5191a31645cb89491239129625281dd1ace333489a8bc4894b26b4507913513c10c7640c881b0ac21fca16ac30b1ad10b3e185831d052e0abc2f38d67191a077450742af9ab632140ee8a06852f21dc41e85bb11150a2630f829f06160c1c6838c0d1a122eb41578289052e050c01691d704ba07fc3518a8682870c1c1858bad1a1232bc12f827702850a5e1858307052e0a2c1674289860e0c2c5d68d091a0e187c2ff82890c320b3e1628caf04be0b2e425884d0b6a211a144c30706162eb4684827502db09740a1c84d108e16ec41a40db93423a844d4848509123b4c272847b0a82122c773830b060e0b3c32082f906020bfc0b6827501b6152c6838d09175a153412e8c69047e20d206dcea11352122423d85ff13420b2c16a842d07f2122c773830b0b5627e41af8e550fda2d4406d855f10ea22243f5885502861f5206dc8650f8621743f087cd1082147c14480db09491fb63f68857111a21dc3eb88610287147c0a14ee793523a844d08f0b1e5a121424484e11da73b9c54e8ed29b030c346c08d7f0bce35d27a4c30d048e318441e4f2d861a2d820b7c48f02dd3c2e4d484d31e161874186862313720c1c8a083bf1a1d3c2e269850d0749250e1868309128526a64d48047061a0c247e78d3695072a0c3204ea19d423c2c78bc0471f9d3c2e2aa89f89d5742e40ec4ea986120c3469b4ea1860e0c348e040cf816a033c79682fd1e2d38be1df8ea094070e8c78a83a4934326844d78a031c5e12141e28e8587460e941ef85f29c9712246874e3d860e347a717c551198f0c1c7e04a038aa227e618583071a09278e185830d169d) (ReplayFast.packedGroup 6 0x2ec417280fd81a63832000c0012451036e0128fb2813b0654012830b061a03fc07e80db013a355206dc36100424194714409d804a03f41b085590a7e07d42a580ff05fa027406d8f671c4a072412184b5064e00540b740fd81fe02742a580fd025a011c18f89e31c561cc2096cf5505fa15647b381c9048600947b385590aaa0d0c19e845d0bfa0014193812d07be0a441d2412d86160c346418eb51aad03f62a580ff05fa0274033812d06ca1d042aa80fd048504b60fa80ff013a04b20a8c0250749036e033819b01b626842a582fd048605443a7816282a30094185830d1aa633244a581ab10061fec2c68591100e1fcc16985550c7504b6033854b05fa0c2c1868151092604b4121829d1aaa058e2ac8067033626842a582fd061a031c66c895503561fe43dd80331f721eaa096c339025905462a582fd06160c340a883351aaa056e01283a282a3019c121855520b504b6023831f001503fe01280ed016e0aba076c44d06c2011c1938005230102de44981750be60f944d5409d8a960abc44985510b5102563be80fe812700040ab825d0d51024602385a2804b0094157407980463a22012c12d02b603b418e88e71ce20b2c1838309004a02dc0ec900b03aa0acc03c903305ca0244413882910661f6c41087af0b9e037c0498a93148a0584542409181da056c165812d004a02dc183831d1ce2239c0ec900b05660b940ea80790612025443687b30fca211404880df150a291475c8e6e812b0b2c0968025016e0c1c0ea8079151e027404a87a8816f0094096815b03b204cc1d34025825a056c18e88e71ce20b2c183830902a2167405b8027003600946058cfd12722eac65682a504b208cc36c8d9f031e3b640d38cf50a9a319a0a8c12d02b60c744738e7102a205a4250415183b23f2c1d3412d85960c1c162815b01da04b420a833c825b03b474380ed02b60cf40ad80ed20360c1c18e83a709ae39c479985f30936140419081f50596141c09684bb16423e9c07c829f03ae40dc10b81510ce6072410287ab10061f243ff88010ffa1f643dd82d7081613e4049816281f30c1c65a8e0b04b2093407c8bb086430c740ad8359082a0c841838309059633e21acc30706120b2c076815b19f20c96010833e86430db44bd431d8596331a17ac52722e50a2e1868a13156a30cc5e982f505150bf61868b5c859f11342f942cb859603b40ad873085970ee41e083c302b60c247548e7111ce0b2c1d3902f0be60b3c5a682a515e90b3e22688e71ce20c2417e8817101e207455c82cd1016155416742fd889a239c738855506420b1c15982fd06390c86428885906120b3c41b8559048d0b3e2dd8b4885970f041e183090ab2264c1848b4506120774585415b82b60652145c1570f5106561848b4682b70e7c07683e5032a0a2c0ad8e2e858729b4730428b860e2ce20cac3e5061a0c1c07681951ece3fe46874195861a0c1c68783e7081a0f0c0ca4219861a2ac46b98a1112a60a2c6bb417f808e05fa0cac0470ab205fc0c1c54b02df0c346ba81c9019205ba0bfc0211c0d05be186895519b2284c55a80bb03561eaa0b6c88d10fa173c425415b889a011c21a40ed82b606540b680ed02de0f941cf83e701b60c1c18681831a46343c54780d908f61504286850f008e0afc0b88d1f182a05ac31481570fdd05be076830d060e05b40ad8d0f08f625da076c30701da05bc0ad80db07f2103420a841704323ed40bf8d228433019c18583090fe6206440a88110a3a0b0a0bfc21902da103420a83f9061a0c1c076815b00ce343c2448d210c8a05fc1858309100e21c443182c387ba1ca42d2417f82b60c34183816d0306103420a901f196a343c2448d2104be03b423086090c0e0e9c06c8419081a14e42718c150d4605fc54742198832105c20a840d0a720c34183816d01da05bc0ad8067110e2064401885f10de1ed43048607006a215444081d1105a02540c18d0f127a2a3c06c84e3004202d2076c0ed01b614ac81e40ed82de207c076843f111103b60ad830706122cbc0b7881f00ce2024076839f200221cc43282190513009c1a042198ac60ffc183830900f21ee401a83590dd21dec2d240ed81b605bc40f8fb5111e019c404819502b60c1c18683090e76220c03c84f30f72102c1d3833510ca07dc01a856310f20d64251870f0e261cdc37984450a2e18a43f8894101da013a0cac3071342056c68e416f861a0c1c0ad8d0f02da056c24483071a42076c0eb848903aa0b9c167818282db25d40adc3b9077e056c72b90e882b70c842a58195008e26840ad83d30872278a0adc16d0432407c0ca80470ab2036c185830d08c20f340b785550682323c010815b0872320c6a88cc91ab2355c5e091bd0f11056e29084e908f6056a10cc195008e0c2c18683091a4a155421c828908fa056a0cac21902da0e9c2f984af0a660f0c1df82c30526156403389a1032a0c2416581d5205a090c63b89fd03ba34f2165c309102a1fcc408881b0f7a0ff41438565006e18ba161c2c30be63f32161c067134212bc2ba8f371e0e075210cc54b02da25dc257806713420c342d4832282db156403389a1061a0c24294816d043238bc25782c318ea0cec2a5873304863242161c5291c5e12bc16183c30752019c4d0830d0a960b2c19d87330647090c6ba42cb861a0c242a189fb1a66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c5f7854b0a8e2f9c5f8810f17d615e402d83ad0df1043e0008bef0a8e2fc45308047091210dc21e85a3097e0cb42de8bf8820700042bc8dd681fb0004881854481f30e948518a5c81df396414040ed8916034c21a40df86a20d544f740dd9bca063a06dc25b04b22f2a066c0011c2d0326836813c818f11ec1f540938ad6063a043c2ef01ed01d621c81f70875019e0008db6806f0da42a04033961210ea018c5dd0df6178a000c001055d00961698ea3074900060008309061a34dc0128e2501b6224c0198031019a089403a4031804a0e8c019802501b6224c186800107ca00c4002802d0aa20cdc2a585a90ab20c9c0e4816f2272465425a8322806300dc1f280330062009406d889300020d8c04382d500ce3cd42f58f6706c2150408181cf05f6046c76783a522e61354145408780623e04033c10301b600dc1b180331126000416a816e806f00cc01880db1126000403380c70ab23e040c1403381b600847aa806701be1a72018c0db00660c34000817f1b06036c0008037005a03e416a80c90062064c2ac854b01260c3404387ab1aea06c46494093861a2552043c30d010e02ec55a4087861a284a018c0db006e00b407c82d501920374019864f061a000404991d7006220cc3d78f671d8620a455a89550176388c50b85cb105d00de06e803705da08141818272806f021c018c0db061a00040498067018e03bc3fa87bf12aa00c401b87af083a209206ec0db01ba03b407e869d0206021c06380db0002152c449816e810f03b407e810301b61a740008025022e152c08782ed040a224c0b781e3010d045e06d8001000a005407c836302dd043e07680930f5e03f43fa810301b61a7418680010a96043c01a8031104a1efc1b08778821f24b44a981a9123d040e2ac80da81fb036c033816281db036c03a8067051a08947aa8559038901d606d802501be0084076807511260322076c0ab074501d606d80df01261fd47b580210452024c41680db018e20a42a8800500660094183830907be0cdc1b8882500ea397424f80ed0425037e06d82d501b603e406f8b0d134215647dc40f987be3afa06fc3431eaa107206ec0db005a053416a826504de09ac0198001004a0e8c2ac85511fea07e4449855507ca402434b8455155a064c8b98b0d1dfa152c34e82b50c0608640878243066a3d2406f80dd0ac2222206fc30d18c21fda06ec2870ac21fac3da887b0f8a08440188102806700941d18033004a000406e8005066e0c9c66340dd87be3b9c000802501b615647aa836305aa05bc7b383611405036e0008cc680670094773830d060e00041d183a522720f7c1f28f15096612d401986e71f4e343c7b3800102c6090c17e40339dce00941d183e507be12cc7b38033074a2e8400080210156331c2ac854b044605ba019c025074a0e8c78a84b707ca0f7c259913917423b9c0008093104a1efc01980db000a00841b88ffb03b1036e01283a322720f7c1f284648067024c414830d08ca00ac010816b01921f6c3d780dd00662402000c02501b638947d98025074a037c07c800101b6009426b83a31d0a03f4227863d03ad03e6000802501b60e9474281d9089e18f206fc001004a036c7b680b70126037c418815b07be0f9408b8f9d10460e947428ff5026612dc07c411781260c1c244848b085a0cec7ea864d105611943ed88330a16181c3e581171835037e01283a301b60f9406f802501fa04b60ca859e81bf036c0ad845501be03b41f280fd804a036c7b68f33060e45ac10b83df000202dc742812d1452074425984b5096e3d9c10290310c02348c07e87df05220aca07ec307054a305206fc0db004a02dc1838d1c800300941d1815101b60f7c2f9847b00020a5c18380251f66036c7b6815107be17cc23d80b71f3a0a7c0eb821709ae3ce426682c30c9a38947b3820505f240c407e829d10fe1fc442780df17610a7607e847b1ece126c0128307216e0b1416b82e5053a210c16587ce85cb0c1c42382cb0fa10b5e42487d3022a29fa14ec51f216e0c1c14e88410f9a0b2e2e7811518310a76201829c858b009418683090fc61fa43f087e70fba1f1c28d84030b9e11d433e429d860e0c3427a8446800300947d9815109ae036c26683df0be611ec161864d1eda389425f80b7053a3d9c159800102663ce2159c09310b620cc17382b302db0c04102400188f63d9c00084bd01f3024c07c40019ece246c22e800102da17342e5884880030c1c5498c19176a000465c429d88f60a5e19b809c85230c1c42988570f82172c06e8bb4848f37b426b84388447005404240db935e036a0cac5471fb9036e06d83070612155467c40db804a0e8c06d841108aa0754111854b0521036e06d8aad061206545a280ed804a03b4123858f0b26219a123c02510d61644443419586120a442ac8b45004a0e942668309048e3d140ca429181b62ab40128f6d01260c1c1848cfd181633dc67d8629106207441528858832b15fc012883910761634541883e82eb0f842db40ed804a207414b8812816f03b405b41639eaa15642a581c8825b11ec742409d808e1e6a049c30b060e02740498d0481ff14e41be4093813a07d40128307061a0c2467c8d0f02a212fc26684e109c63894547815b07be17cc23d82c31a4207648058133053e0c1c60a830d1a1e0c2467c80930566) (ReplayFast.packedGroup 6 0x37c2170c489008e10dc21e81e11696153c16d91f30e02435c48a42db987e2e241088910821f30cc2a481031856151c0878c45185615e462682b5800243d2142cc2b0af20eb43c386f90e06016c61686df1f1e2902087c0010a8e15745f38bf10af2011c08787550a8a36ec38f82848207040c6024225800200442a28db11d76297a081c001020630ac5f982b5044a31040d4855518a6154462485790ebe1b0c888422f800230ec4e385791f35089615a8bf3020630ac16d8551045e3dec0008c3b0af20892117cc3f045e311a16dc55502050ad62a5810284d7000434a42298002439a081cc1502062c0a0f1c0010af6151438f8dd71be631f46dd84c3075a011418a832b1e9d040e5788103045230ac0f18b0515ea00042bd82da83c700045778103045230ac1728b050af6130c63e85d11bae15146e98dbb0cd637cc38f812b03c609ac15a81a911d205e401081db05c20d1c18a83a9075a3aec1fb41e3800215ec6eb8df30ba219ac15a88e900420b841a38afb0352153c0f142e185c20d0a0f1c1e316010b965828001185615ec6eb8df305ca23a42e8866b0af631f46e9911e85cb445c170c4611e9d0b6e236875a85af15ec6fa422984522c0a159c34d12fa2e62114c22918090a4684a8a5e850b2fa42a38bf105660a42114c103050a08a45f942b3875a1db2143c57b0af2312a135c0010a8a30ec12d8219122200840a88671001a09aa114cc2b23e2096c1148afa850b040c6198c2b23e2000457782b30aba30ac2a282d7008e3aec00087571b3e0ad4145800104b61d7c36f87570f0a367c6d38287055e0d2c0c8818f08e63e3c78c81a5034617543c78f7f056e0b84336828485af000406987571b3e0ad414588e9003a002c165c00d13150b161a780e4856b069c79242b3985647c40008c2b0a8a3aec12d821900ca0a2c159828b11d242544e542b392e6234c0068150855f29044d2909511fd0a465f882911376015c0e9429d8002199214bc0011ba10a465f48bf114aa0eb484a901512110a366238f8f17150a2e1d78eb11e52424a143ca5b121a42544e0425f875e2f3a11ccc2b1e76152487f844316010826221813c818f009c06383428207040c581416f8b8208fc36091f6827b19bc1c391dd07263f9a081c103180a30ac0b78239027a0a1c1048c11045e304a104c25f08da0a2c2bc8208851717b461d4287985605bc11c813d05160a1c608428b851611b412d86cd15f50a2e60f81a91bba153c612413d97ce2fbc5f4846d027908e60b78c2b0a8e2bd41328209800211b43ab8dd70f0a37cc12d920d0e8905be615820902de08e2143c1a90a9e377460b416f841230ac5f9816f0ab630ac1048bf302de16cc12f8287185e13b46184287850e0a261a685c123e50a1e00080471d1a15e41d68db70a8a22b402b85c114be271c84a8d4684bf307c1178c2082df153c12f8c1d185e30d40d4834d047e05ba12fc25f050e06a41a685c10d963c92143c001187e096c11f86331d3609ae02b89c684bf307c7bd8c24841b307c8898c24841330ac10485470a9208f42bc820d188d08f60008d78844b08fc12d8f7e841300042a38bf10af235e2081c10304122c0c5788c2b044a08e66088be70352096c6ee8c170a9e08f4609422598562fcc11c825f03520894132c57915f9097e5f982390352153c121c25b1efa08fc58042398002096c11c854f187615e41d687571bae1d546f487851be636ec14f83150e8a0d1c230847108ba2e2211ccc3f0472110c11f86dd1baa174c5c442399e1a30fa104cb0315e600040818c2b04122fcc11c8c01180601942bc875518e636ec4de8f011eba242a11ccc2b041a08e4617822f186108f62bc81ce8473096c0b58001008e3a342bc85450e2e073c75d8057034e297c4e39095122108be12d8579045306a40e7420997e6153c1048c0117fe301c2f38b4b170208fc53f8ec519c61b644858785004239cc230809c8413153c5f98209041b096c76f4209987e30d40d48b4b171e097c6f58ddb0d92076c6e390991e31040e6278c15185615240818547041a08246018587180d0826626844321fe08fc7868dd504121b72106c00117e22fd42bc84431bae15143ca8df307120d1c213820d08c216e2104c5d31715040e2a48c2b02062fdc61b854704a231242bc800118a629fc78741038a9230ac1048c1717ce2fec607854704a2304c5c1810304be371c75642098a8e30ac1048229180a00042bc90ff0eaa15143ab843d1ba636ec38f8d9f04ca090a114cc03188e08a476f4209800218145f88be517da2fd42bc82511bae1d5c5bf8dc71b3e376412f822f1d6e3c8c11e823905b6082437142658e3e0eb40328021093242fc1ec8057072a054425f800d08722712121c243186a243c11f869e84870eb418a834700ca10e40e984bf00b6011488f88d307b20a22114cc031862097c1288b8a844b096c0e74219834e073a07dc0f50a5a03ea109c02d0015084611f8f8a83ef11b427d41e39f06417c78941cf80021b1a0e2c001076636820cad1d31bb5064e1a78e9c809b034c21d8549009a0dcc8b8404d803a01342759170830700047bf416f9e2642840bd416ba3a606ca0b1d0d71b4a3e4a063c0c70681056e0f5918e82a301943ce413d869a3acc74f857917ea153c5f84133869a1bd208bc4cf057d043e6dc802714aa)) (q (ReplayFast.packedGroup 6 0x2e2222c059087110fe1f2851888730a7407443f9a01a0fe4242847b078910ce67a83f1150910b6243841da2f610ca20dc0d31f9d106602a8992882f08fc10143f98e7e403427085a3090a0fe220ac055079d0fb61f685491e2e34dc7328d7f156a01642a38d7b047e09ac10189551166284a207c23f073d0fe676985090c4626e430e43ed87da0fe47328f1707e22ad21fccf171a6d0fc602c83ce87db3c5c6ba43cf853a47ca1c1c057139d0bbe18e82ef1b8e426a13ad1d71fd609d21c0c29d07290d06740833a812300b404842db85b63d3a18ac25d05e308fc0c142e3847e0f7216dcdf306390b5e11f82b3853a4532157c3af1dd90a566d482919dae36f2146c23f06750a261a68f86850f011c39140b1816200a40ff905720163e8a142c31f0d860c746e3915c847315e4117c05b00cd089602d8f94841b1c2c73b41e380ca102a0c7c78d060d05be12e839e826315041b380c68207122417880090bf5038e8cf8308808b3014006c00d185601145f981a90aa20994183830d1b3e374c0238c45211e47ac1148915139644845c6404581c600342a8816f008a30ac5f78c1f187e30ec11f85790306063c3788b890452022c890891081c730ac081800d008a04c40b7855101c62fcc132804703c600447aa8365004236c4230848f06820fcc375829483c70c346e98915126a3132071cbef187e30ec11f85790306093437880e31711063e1178bee826304c457c4161841a24d2098c16f020601140068c2b02622bbc0238551031e05840f18579188e377c5c541e38352078a0b0c1a90aa23ef4246801d04ca22540b08cdc831f30ec2bc822482630034081816f026201140c7420d8d860c7a0c7c55118562fcc0c782db035209940f1c1cf04b22b5a0c7c551187a308c13283071b3e1d34474835119e105be2aa800c826330cc022800d020604c4023810f8aaa12242d18437089a043c277413182060034048800902dd0246244813121523b54048416f801a040c02285550912168c21b844d1c2200c4013864b0c360e040ec4161849a073a087c525006104360ed833a81cb0a7480b40458a960036081810f001a05bc0728af318560a1402283f9021a15ec63e831f041a36ec857828907d904360d48c551852110c11f83831c990116022810c81cb2bcc081800d021e05bc6158aef01ca15ec261804518fa0c746e98df302c247dc7a78461035215ec0e7824d0bc6190c11582e282c316cc60f81e31d1901162bd83070612367c38f804515f647ac56b40458af6130c095806502c244541ec840f008a38ac316863f049a063c0c881a903ea271c7a98c3a81cb30ac62181a9050e2e4407282390a9e312a143cc2b04b20cd40e78057050e18cc4e140e5a22a0d1c2a780e518950a162108c2b17f20fc416b8bf482df2bcc087800d185615240868c2b098615ec6fa8b00821b082462a404d80b6228a006cc1515f20034615810f02de0a1c0818bf3021a013414280d315ea30ac1d6830909da3dcc3808ebb00ae405418a8a5f138e0f3c488428598460eb4184828b09da1c0438f89c7202a1db41488910821b30ac1438c3b05660c1c6108d9f169647ac5c5404d80ca03fa006cc3302de043c0818bf3050a30ac143800d075a0134184831d21fe1c0438f8dc7087a405418a876d0a923ef41a3828d1f2a015c157810d1f1e1e9a086ca65021a2732157c8ff1f1e245a146cc2b21fe10f47de831d1b8e0c2438f87010516074c1578f8f082a23a2026c31d21fe371c21e85491f7a30947c78b84801b30ac143830d063a374c6e38549051a311c24680d3047e0a2c0bd869f13920684489800d009910564e6909518590a1657e84891182019445c84370e723c2421e84c1050910366dd830c8817000c358416f821e30ac2a3816f17da30e42bd8c2f0a9e30d4186823f1ba647da0b7c57f021e040c615854f008e03fc5f9816f0af6102a0b7cc55185205bc621440b808e0834183831d061a0c241458da71b8e36ec2e082451cd2351c8918e8d1f1e3b8207fc4890b4622e421b8e1109de008407f42f189120bc42d1410f821e3052202c23f1ef20a5a1ffc1dd067508e62768af4821f043c11c8bf31856156c57d8fbf1c390b861838eff0619043e170810e87070d341ff838322490ffe8c3820c87f3082461f42398472043a000c0010ba10fde0008e8287db00047bb43eb800236d21f0c00108090f7600091c68407000410143d3800247221e6c001112d0f2e0008612877300043b142e380020b8a1cfc0011d350e56000870687270004331438d80023e621c4c0011ccd05de0008176870b0004458437d80020e321b9c00121f50dc6000844886c7000470f4359800248221a5c0011e7902e600080b886870004727433b800236ca19cc00121550cde0008ed0866b000438d432b80021962193c0010ca90c8e0008dbe86430004704431f80021d7a18ec0011bad0c360008754861700043ac430980021512183c0010ead000e000800285fb00043cf405180020142177c0011c750bb60008dc885cb00046f442e1985604f4221854f1899043e0878c3285130e14233410f982a043c5f982e1187a0a24611416f869a05ba106c0010d720832170c103021e2fcc5a582e50afe0b844eb8c111bbe2e0a172cdb9004e122402384370b462d2c2ad85c50bc21774325861b219e) (ReplayFast.packedGroup 6 0x3aec455813f8682255a05cc3410a9234e204dc5490682355a03bc04b009202e404d8077027e3d7402e841e827f01741e78a9a80ef2a9403b83ce824f0d5445d90208137026c05c804b0092049c02e8a9f0a923d7409f8dcd0a96235c1358a90827f0d045634127952e15247ae8aab11b608fc0d38f8b02f6291c360854b00563bcc543409b8172012c02485471cfe0a7c04d805d079e01741a0854f157d026e54b8aa51eba236c04d854f155502e602480590ade02e409383f116a205646c2412780b215bc0938549027e05662bc8308828313141408661093a112a09fc3411b1d049e02c804901fb15241a08b5681731544024804b0a8e02e402c83211be61a9c2b786dd027e131473f83f1053e049c094838902b2153c330876109f212741a08dd91a2e11e41d580fc827f01642b786dd1cfe0fc414f8dcf19b502e62a880590ade1b2c05c83211be610cc604854f044502e65658d268097050409f804b009208042a58d7b0172249c50240b9924e02e46a84141827e012c02482010a96050450f862700cd05062b786c102821e645b841419ac60e4c6ae413f8aa2012e024804b027e2ccc100814113e227d42bc8f2e828305045438799151905060a08799166d05061c686c11a060774847833b035234042a4823f1a0d04fe02580490402153c2a38b35167606a417140fd898a40e408983210006195c6f98721068e153c215839708c20f6419f802b11c1012e07e8997009208040018721064e19fc14e876f0c0a2d3c1d791dd0cae128c20a857f0af21b940ee921b00960e6c1fe85150b32050409f85b30c5510565af854f077b0d045b140fd809208041de8415089226740018721064237cc14e83af0cae0e5c07e834707b2118419f802b007e2b9a224c201132a0c846f9829d0d8211242d9854f16a6423c0d48124889348b42144415809213145aa43bd809208040018721064237cc59f8b4118122e1c5a4854f1689080602e8059243104e612c8362815f41641934049877a01245d0843109ce10541588e79028a02bc0408138812f11bc12c809680fb368c03e8200882b062427382b11cf242448b4820487d32e8463d808102890d761ae87110d690ef619a804886eb069c6ed404980922bfa19acba11cf205142b98a6e85f30344736427180a6000a116c0550345085e0ec81d7042e081417c8eaa813310fc04c404980922c52101c02b173d04760548b1281af37dc385846d224d030e1a789608153153c4b540999c5e280a024c049009e105404c811d0092044c0548d0f19ae2d741ba8955018642547d480d683470d3c3248fa104e1030e06183a3074e13741de40c387d205d41de914081333c5c08e841500920ca404c80c31562335c1018a888187026408e80a187e22d7204cc11d0aba152c04c8a8900b2112204cc11d082a012451a837500c20164168834106560c8c36e86870d221a94227845908aa09640ab8335070a03840d181f503b2026414f83d9045a09c406180a088b3011c89044558a922f52227c54912ad0fb638588aa823b012420a811d07da044c0548b3887db019466b83750e5e42540e388f4823b1054210804906520474101c015078647347b5411d882a012408e8203151e3bc41f64203945e157402c834122a1047608e806519ae0dd422a90db0406113c47a4455944e4484467420386ea019421090db0406481489085491dc502a61e18f6b074a02a416a444f80ca47f427e801d15c5105620a899c88930d046884415882a015420bc3411b89105602a83cf16d10d0614e86dd047e0d046e743eda3e634521c9c1a9211d0dd61a789611155080e86d8743038f15244b2410b92fe0ecc559404f81163f3a025c99718c2080c5af4049968e39940248455147501260258049168e47e41f685490a9644fc027844f1522291410888d6809f012c5a3804923f244fc2a4810b07d9012e02488b3168d01265a38e65082e2d1c21f8a031c5e012402783c507da071c2a4804b151d013e20b8b47087e280c71783c500920fb402783751c42107c1c98055222a1052027c04907da1524027844900aa1cbc4c144498ade000c3a188ab11c5013e5a3854907da019420b843f140638bc024804f005617ba20bc417168e01241f68459009611221c9c39300aa23144c28439834e384a1c9c3cf08722b02025c05907e215bc36e804b1d8236241ee839304563ab2025c555009511662a4913f0a96113c4bc8a4508a301540bb444f8a9644fc210811300b215bc36e88e11f1e2ec220bcb4700920fb420b83750893372c20fc3cf0ade22ac46f437580b20fc400187431d1a3b044ac83751431105e21081130a9244fc02788d1082a46fc4554415807e25c2085c4210226013c46881a70891013e18784210226113a024cb471cca2d1c21f83ed0092280c1e28e2f009e042c0278549038f27dc68f84171a3901261f68b470312013c010853f06da107c22880490022042e0258979082a2a2a025c3f11a290126024804b021637ec0e344518b62152c51780590ade03a4690404f809e114422ac3f116d111464b78415146d013e2a49117093211841ef841f009e280c1d48ea716e9013e1b79117061e1084089913f0962013c0d08449089f0164001874311c1112621090d3225a44f2135c23f04d5088e55083f11a8102a60548222888f09641b940b983ba))) (q (q (ReplayFast.packedGroup 6 0x1e420bec2a315fd05760378c92815b0354056409b92aa3be4509406f80de026a036c06d00df071c037413f87222a9a037c06f16d101b60248b310c0a01b409f81a904f20d348f98fe302fa110438587010ece0c7c73584670ace0fec2c183b70e4a15f2036c06d009204fc0f9828d1df206a4478822911563f8c380876721ae049c0ae428d80922cfa0f9c049132a04fc0bed1f31a9e05f20e3c3cf1a9e017457f417da37e2bfa09fc06f00922d42098caff022f01740bb410d80ca2cca037c04700dd02e62a48bb280ef15e44af406f8a9602e4037814503b639e40fa80ad0a9201dc0868fdf12a904360a281db1cf207d40868fdf11d9043609e8fdf088623ea03bc0ad00922d3c0a281db022601243028076817301bc03680ad0092152405c8b6100da1a2459c91ab0279036e1048b2e817302b42a4814503b618145a78689022601de5988b57245a08fc03b40b3890a04c2052c37d016501de03b817c80df152c59c80db00de012457f806d014a017420b40a5814a02e447840a59156029438081f2817342542f885470aba02e206dc049021a355457f805d021a15241de406f95fe01b406d805d038e0a3409f811700de085c1a0893e80df01742ae840b00dd045e08b8edb018d04fe0e38aff01b604342a4813f00ba085a09fc05d027d0a360e38aff01b601744a38217853a22aa0e3c10d00da2d1c24c836f222e0f8c0e38b6082bf15e46a140db842e0124086806d1a56009c00585491aaa094470d80db02bd085e036810d00922cfc24c836f222e0f8c5a781c7818e122477584cf0a12050a086c54b0219057e8c781db0f2e376c0d3895082ab379c4ca410d81362bfc02e8549215a0d0468f40fd8006468a052c3ed1d1d025e02d8b4e80db011c031c15500962bfc6a78abd00da01240258aff02aa018c14a86ab08c23c746a78d7480c701b4031830f00962bfc04b80fd00b60f6c15e8ebb0d56127c365846906561a1c73c8d4f03ea029207ec04900962bfc031806d02aa025c73c81451a9e07d40ed8bc31fbe0be44a640a58d32064405280a304a6057c204835c80db0554036805b00c6012c57f81890562353c1a080fd021a15442aa82171166256a086ce7903ea251417c8385177501b6031804900962bfc086805302aa01b418780491cf2353c0fa8a07193a22cc11f8497129905562a58062821b043411f855516ad01b66a78d2680c701b4031804b15fe353c51b406380c601b4517804b15fe05540568a3482ab04f42a490de80c701b4031407782aa1b02036c04900962bfc03681c71a0a3d7c02d806101fa2cdc47685791ee601da0e3c04900962bfc03681c7051a3d7c6a7823916cd0a566a780ad1aa10a366a78b50838f026c0258aff028a076c056806d00b60d040e3854916c5071e02d833b07d60a3407881c6851b3d742a488bc838f15247a241a58572077c1ea82a682ab1c046fb8319062e109c214851309e2127c20184ca821b04340a240f187b6016c09e8003057a1aac3908311084501b6024806d132a016c0258aff028a353c0ed89990676152477a406d80962bfc03681a7071a1b0407840fd828a076c1f540f19eb20512036c04900962bfc078806d1a9e23d40298341038d01b60258aff00da353c5b4406d80962bfc029832b0d0e03f403683db056239e40fa80a502aa401c06440fd80061c842ae849907b21b94037c3411d1901b602983270cfe0e3436580030e062cbc73c8145075e07d40ed806f00da0c640c6819106760b0427c80bd034a094c17b40f19a9e2d4402980fc815b139478e8c97056202b4078800a8097011c0254223869e000c341870303e7118478f914282b300ac370848b09b210dc043892521620bec3234141847e293a025c04b1475018e0248a328097026c0a0806300b2012c001870d02b2199c5b4835111f1056602c832b1b3e2da48f58b4716962b9a0a0c059009601240a08b5507b60a542bc854716e10506031804b00922d545a3854b0a8e050419c80590656367c0ac8d91081634820accf251eea069c4af41418a9204e624485a31bfa10dc29f8b091e61028633586df085d01de03b899080c7026c02580490272028402c83db052a15e45b480630d162ce2050c0590656367c0a0815903e6028469f91eb15b9028605084891ea907ce02c832b1b3e362c8f58aea82b301640a08b77168e1dc405041418656367c7888f24827301641908dc70aba04e41ed86ab052a11842bc84370a96050422281590a9245c47468f5b1bdd056602c83211b8e2f842a48f8f16f50506230843b09b2133c21b8113003a021c2c0854908bd04e62ae80590642371c0ac8139028215242a5854703e63e3c67d840b1d1907ce5d5840b177904e602c83211b8e0ce40f98be102723e3c23091170a9235320f9c55d0642371c12d8f751d5a3a320acc8c1168d05062a580a0824b2f1c8f58d5c817304940f9828c80c706a41ed834d00c61dfc33340a18042168c24485b108ae10da03bcf5d19f1012e5b0804b00ee012451980a1221201747b940a180ba153c1a08acc813701245aa40778092012c02c90db0e422d5435583db057a131403b8469072e0e1c201831109ea0d040a04077898a227a025c049009601dc8d4809b153202841e78ab0814346a42a48f5d156e09ac46e409b809201dc02580a12352026c05c8f5d0a92) (ReplayFast.packedGroup 6 0xe7438f810322120c220f1c10302f629320f0c10304a2019a0bdc17b001a154c0f0417b808a0034081817b088d07860228259020644240068067015a463c0f4816682f70dfc557825902b5040e081800d06fe011c2ab85590271040e0068553008a08bc2bc81e31b210036022800d00de29d4022800d00de08445a58b9f091201bc75d86cb04b205ec636854b1eaa040a0bdcebb0d9601bc12c817b0a8e326c0f08ed912450846022800d00de32a402281e39d7603a20bdc05b03c6327a081c9231db2326a006c211020629d40228b4b001a05ec33591eb144d00365a585b303a6293418f804503120dfc12c80670546086402b800d01aa233c01084fd12dd084602d91ed00cd074e2bc8e8c828315ec655410fa0ea0c22081c1d30206043c0228211008a2d2c11c817b028229d20bdc251063d05060d486c30cd605ec8f5814084732d2c0228a49158609642bd8248842315fc5a581e100b63aec10883090af605dc5d142119d761b7402d83cf1d1a3e3c13589028207074c2a5837f0272152c244800902060d120e9c1d30dde0dfc14641d386fe074c827821083a7043c02281d3047209462bd8ad08473011412c8067063e015c33586df0c6610bc4c2410f86fe2d2c306810f042308bc513410f86fe183411c810f008a09641088249808a06241bf8067063e073c02e866b001a035470a8021232e235476c8a7084230964244805b04223aec7aa86cb073e22f476c8b688473043c1bf860d008a019c0c4837f00ba003411c80d51c2908e62a580090271084602d8ebb0dba08440f18d8f1d5a327a108cd1f1d5a31b2087c04504b2043c022818906fe183418f82a3001a035401084fd0306019c02b8ef483a7016c0bb410f808a0964022810f031e016c6cc840f1951043e087804483770a8c000410f86fe06ec087805b155e2b541788a7a8377000433586df0491063e56988e5042229e2087c18f124e043a0c7c9271949043e6cb826b12c503fe08780fe82fb12ec043414b875e3caa076c23f07ed0116593802d1b722c9c0a5804501da155c0be818f0af20dfc0dd81d30ab22d2c1288461152629141e68a9083a715e41868dbb1e02074a0ddc17d146d063e2ac85570aa62aec5a58a4b159209741bf8ac70bce44241288461031d05f62ac82390aae154c5a5837f04a211845ed80ad045e09941608d9081db2c9c0a58295037603b42a7817c85e73fd415fc1f500a106ee076854f045e2d2c01685791b222f6c056809d04ba0be457f40ed81da06ec2a8817da2120c7c056817c83772d2c1bf825108c229345668a751ca22b3a076cb4b015a2bfc016809d08c203b402d802d03762e7a076c02d1d760d8c12e80ec852b2c9c0a58045052a15542a7802d057e2aec54580ad07322bfa15fc5550b662d2c01680ad15fe011c04e8e8d08c20afc68c8baf058309741b142bf80b60afa14acb27008a0b02128c02d203642a41f98b090839052e0a58a3a83a700b4032910d00ae002c009800f1189052e593814b00b6000c2a9823904a1052e02d892700b6000c0e9814a84a300046c941d38002153c6c9414b9d761b74360805b005a019c2bd8d9b22ba32aa076cca9054e366205cc06503a501162a680ed008a151c2a58251029602e45218b9d1726016c0f140b9829600b42a58251015a2bfc02e829505ae02e214ac05d0aba09442a3802d221a292c02d82f28297151c016854b04a2052c0568aff06220e646dc809d18de118412e8294862300b453982871946097404e82f988c20d8a0a5c14b015a3edc57f414b8a8e00b40568aff050e052a179c2d71d19052e02e855d0a92052c0b782d71b29052e11f8e8c808b03b42a3837f0a9602b4022805d05e6317462b814b14cd0bce1bf80ed015a011402e85470a9615240238003068232d43588ce6804b3ed401242e38a6e12e214bc30114ed059e02b85e480df05cc0374033965a00cc0b38aff0a92317c152857b052e33aa0b3c02701aa059c0e3c1c70f3602ce23d80b282cf2c1c2bd8167056a2ea20b3cb111c3615ec5948315165500ce076803302ce1554160c02d058100ce171837f0916034c0b3803320350b8e07681671b1a0b8c57f8bd7054a132455e42e3805a0b0406a8abd0b66016c19183270e3a36ec68a81d31d190b0664d8abd1d761abc8a642a7847e45320b3c0ed19c103ce02d834081db152c1bf80ed0916034c16040ed81da03cc57f8a8100ba04dc0b38f951975059e15284c9174d04de2bd8cee81e728b406a8b1b0a8e016c15340ed8a9645bc016837f01da2bfc09b848b01a638cc88b80f3012904de09b802d06fe151c0b382e300ba078c56242e39526291454a8a8d04f309741a141bb85ae2f7a09bc547026d059e2448727020742a4081414b86720194358413786fe18341ac410382062c2421683f281db0354391802d06fe03b40dd800b22de13fc2a384850bb2052c171854904f103b601680d50016122c7198f051d960fcc5848c2702ce04dc2d380ec829715040a5801885c70d9c80f84111fea15d40fe82f3037e401c18242c19c6600ce7828032857f0ce435842b9820604e2153c40b19c90a565c9836314d10a362458f0501a600ca13cc5ff1dca06fc7c041c781aa071a0f9c54101aa134421a850b02e1071e26882be8297035429a814b09a205c2020cda30926445448c80410976)) (q (ReplayFast.packedGroup 6 0x33a06cc63303d611444ea40cf81023414040806f0ab23222065c25b047a463c03780cb0c6607ac4ed805702ed032e2bc806f2429031e0008a3f164d02de000802707ce224c092873b05aa135c067409187461cec7a383bb09ae17cc067847b2361020600083e711cd018e7328000804b00040138024806f03540008027038d00963cd848508f6000401b80c680030004069802b02e20652000c19500c6000401280cb14c50006012808100022b3c5408a4d08fe02dc568827902b62b12040c0250102298c012819501fe0a1c0008acf149a2b4412e83430aa62b12012c0010ab22d2c012819500c602dc0008091019602f40f58c45180a314453f857706e5032e59181948123009405b8001005a02042a98c1518a23114032857700ce39244644025832a018c01280d3005605c2012c001016e044c04880bd03d607a40ed80cb004a03645f08445174d036602c82a5030a0dc44f58ce900ca0ecc3bb82fd126d00960488277016e2f8c0128d9c817b07540eb82e702da2ae2012c44504ba055c02c8113016e065400080d903ea01441dc816f06460cac1ec829f1c321a441d381d72096027c07084d722ee07ac01289ed050640f445280bd05be229a06cc1d9053e0ee2065c091196a111469040b79e2e0652048c195000203fc7fa911b03ea0f642a9805117c62f6c2bb8358810300b40ca80d5019500360298176800f00b46ff901a8003001c0068001052602dc0818143024a0f041df80d904ee02042a581c90aaa18e45408a750122096c0c78a508123465c0e78ddb115216245624001801a0004554400d800e003404881391646040c5cf804917e60844655413982b202460068007032a2c8c08181430a9602445f0825902ee05ac02c8c3c812304945918555012211145c641258526008404e4091812208447608242812301bc0f18c50801b001c09c8125001a0a4c05b814301b2318a006c007000231646468091001905660008c888273001c0928139052602dc06c8ced02870a4c05b8081077e224c16180471e120c6c1234139824a04e40008007001a35aa09cc0070002152c09c8ccb19a612242a885551eaa3334668892b028e058209cc0911ad50496003819516460a4c05b808101b2040c6028cef030a2e9a081c2930056034c0a140d99ece406c1f28ff88103011c8064045800a04948154007808a000406c8aa9000e05ec526400781b20114003800115523f3c5688e1b159e29d4002825d01022a040f9837314c615dc562902b213e11ec0be4081808a0364003800500022aa4040902a81b3011470d8007000a00040818c89195203640bd8b9e81b300046448fcf195603640c2815917e5040e0228103032a05ec57340cb89c63db4065911a820701140ca8103000e096406c80050272084457f815989c63db473880cba1460f94065413983123f3c0ac8f6d13b2463c1c68e7d1449040e0ca80450206001c7e78e1b1b3a04e45918c4e820706540818185040502061f283df0101080e5918afe8207011400381951f9e00146778fcf01b2446c1ec83df07ca0bcc0818c50832b00045aa417d800e00143cd417b800e00140b8c48b02873c1447586ef07ca1b84271817d0be5040e2718f6d019705c428784650a8211ec21a408189fe11ec7428faf0a81018e023817a808b040c0228063019632ac62f8081173e080c0a1408194ea020406a821117e5020653a825901b205ec654818501d2463c1c68bf313b6138c7b68e7101020f940b8418580b20a941dc40cb8206011403180cb1476034c06a842102b22c9c57b8421042202fa0acccef18a2078c5f140cb830a032c0ac8a4c81972a0412c800b0042032c0ca41f39502096415283710466372c36c817b1eba367c56780cb1e4906160f98b271646061410981591719084e02c82a50642371c6ec800b02f600ac5f0418584b208440058021030a2452108c059054a0dc20f9ccef03e63144271800b0b4600846ce843912d107ce0f1815917c5078e02c832b1b3e0c846e391eb1f1e16b46c641e19b8e0c720bdc4890b4628a421b84d707460cf47988e5a82b300ac005414381a6002a09cc059054a0ee45bb41259fea0f6415f404580c60004081804501aa034c57f8125148e413c8758bac824b2aa402c8d6d054a0dc458f4045824a0004022810315520004505805302f501160008c89008a0496000800b00562f1a022c00115520004031810301b2050c02281390a9e183418f8ccf0cd604920a1c14315fe38c40108d6b04ba333c0ac894e82f705dc66741598c66183410c414380b235b415283b906e2334a081c0470425018e0238fcf00c503fe270802d1b72011c196873f090a050c2e3851107f20f7c1d04063808e00041098c890002018c667408794d62c1a022c2b9001b152c006804701fd003624485550a962d2c06a85a3086e136c22681f300620d7c78486511cc20bec3014001810e017402b817b0206003402280011696290439a8158800300342ac80010912021c02e810302f62d2c52080d5086e10f400685531496294c2bd910b14890006043805702f6040c006804502b2034c015800b0026261c0228103010e015c00680d30056002c0098985014200020acca5112e207a412d918e810f040c00681e103c6122c069802b0aa61b8478e9109097e1364043858105d205641b4832507b2) (ReplayFast.packedGroup 6 0x2c4032802118a247c418584c309fa1c7409589ca816300040138c328123005c03280210d42010c00b806f00ca008427e809100ae2632048c00102ba01bc0338579023a04f200bc0b9002e021c0488017116602cc0588b35222e126423083d90dfa2cf2059c0011d4a27ca048c0170122010a058c05713210246010804709fa02c42bc831f01663f8c04840b3924e02c6010804709fa091402b80670af60f3c63840178086008402386a1002d010e0608b271fee02cc02380211fea010c05840c1811a011c013802101823fdc063800b001e32d406c8c5e818f03047fb80471df2008465a80c7221a00cc12240c1811a011c0138021018215ec2bc80cb196a03640678aff09fa09141d78ee91d4e12fc2308345192a002c0078c6481b315e42bd804700422bfc27e8245075e478c5968443047e05140ed8e408197032c79f8b1481972ce42bc87830a5d03060238021018213f40658de3221a2c6a065c021008e13f412280330195033e12a85570aa6339a065c001197232cc65b85530a9e151c62b8cb1084a03b2060cf3f0042011c27e8b1501822ce4861910c8183091402b814b050a4622059c02715fd02c61bd900722e614c451840a980b6015c4bf4073888603f2013c02716a9012e18281fd20ad009e046802706ca008402585590aa238d42bc860d00de327a025c04b06ca00842a880731c69012e2628365061e00842ac8f671c6a15542a884610af210ac8ea8d8f1bee0a9a013c0270096011c7234027816213140258001004e019477c8a3f018215ec2bc80cb00da327c4ed80a9016501b60368b78819701cc09f8c5e8183019477c84c500ba197c1d7899c804f02c40258a3f00423bec0138086816303042a980c1009602c40008fad016a057466c40c1800202847d6404b809602e6010800f049502d62bd8d82814315e46bd404b8096028405a802101722de205ac3530002360a050c04b016a028205cc57b1df502d601080871df5028600081bb1a25012e0509117093211841ec80b51c5a151c2ec8c9f0096339205ac0b5016f000464940b58096028400085470bb23362050c08d1672019426280210142373405a8ca71dd213f44ed40b58a9e327a050c06f0142373405a8ceb0886302411f872b22b2338205ac06f04f902ce1d78fe681431e0c6e6852e813b000466c408d80022d82043c57b1a45020648c8e5f051e40c413940738af23392000cb4b0001009e65a801780de31b2000c001004e36e400b406380ae249a01bc0471c9100ce02b82ae804b06ac0664017802e00940198be100c609640ad8d6b006e0964056873d02ee01741c14033802e0094019854717c202346b582590c6609640bb8057143a05ac4ee40378c1a111a019c063002e2bac00b80251ad60964019860d06e500ce0568130804b005c00090ed19d9005e00b854d002e151c0408033002e152c12d806300e6413c0c182e5004a2f3451582a5006e2bfa012c063000201cc82783090e3e0b9412d8183004e021c0128037013a12641ec8ef50dca2f6a04ec09d17262e744d380572219027610c8906810f096c0318001004e01cc827830903060b9401280d5006e13f456c82191179009657f8025054a01743388bdc80e7096c03940818066000451f8ba68067005c01980630a8e0974039860d047901ce00080270142011c04e878b08c202cc2ea853d099e190c2cd8eea8067005c2a6801700c600cc0008a3f028e151c672403384ba060c00b80730102018c2ae80328103000401381ff04ea39ea019c033163d01ce0008fed0a92021a012cbb7054a2e0a00bc01704b6020401280a1011a463c0ed81eb063e02d40d98ddb115e01ca05ac141191102464e9805718d10096040802500c61832039c1a916a1009611e8017800243b45d380010102005c51f808d20fe01cc012408d8002009c1f38e71012101ce0008a3f04ba0bb414f8e7f00e6018c58f407384ba0bb42108073165a0a9483e40738516263a012c017000228fc06c8cb50f4a333a00bc25d0002020400b8073004a28fc03f80651c8e0bb414f81d7163e000401383e71ce23894450822101690096039801700020204876802500ff33942bb8cee804b0c3c12e8183046a0bb414f8001004e075c0ec80650016032c012801900fe3894667402580023be485c82ff05a617d42e48453004901ce00b825d0002020436a8073147e1b5412e82ed053e0c2482580b71266003c0a8407380020bb40c1829f056e43b413b830f061a1dac184871f0e020c7c3618001004e02340eb81db019e038403283ad01721e1c2cc800b0b2e017402b84f7003201ec03f8073113a030444840e199be31747458930819f0c2438f870100022c9403280b91df2031e02b89e8816f1c04839805713ca3c044f3401784ba000404080d901c2033c0638017162202dc61582a105d90386000860d147e0f9c7388ce5016e47d206cc25d0102000406c8a3f026e2c6c2aa8553019503661bf8081000218340678559018d033e12e8001147e031c2aa80cb810e060a063ca3f1969020606380cb01022b7c12d80cf02b601bc56c40cf97b615e411e40cb80de096c05680810142463c06580cf185603643b38703063e03fc0708d5d129e06ac09340ff800201947238c8881c3321c0f484511411033e8c780cf03d6045c5f940cf863e045c13240cb8196)))) (q (q (q (ReplayFast.packedGroup 6 0x1c682806d898615ec03640178066010c5bc801716a901ee0d8807a806700040198fc516c200cc0358043167200b47fa902b03ea0f645bc88f9016a00b481583e51fea02ac032899d022a2bfc7998059007e131c04a8ae6816f02dc0944095a27e0a042308094822b3fd40fc81fd005a40ac0f6811f060a14ec1b582e3037e06bc6a2407b80a601ea019c06b0002010c0198b61008604540968123026904b6021811502720184096872f0a5d04b6016902b07ca0f7c7fa81f903fa348c68e812d182a3b345d88c7f037a15041e283050c6e183a08ac1151672048e0328f5d1339045659c8b69172a2de2019c001024600cc09d8115142602ec6bd413b800215fc6408d0f027635d208ac02d0229048e47c8123029a02ec5b8414d9fea07d4016902b07b202d44ce413593ee02ec68e41239fea07d4016902b07b202d42bf813500b22ce43978aff029a2dd408f81ed024614ec83282e30381053604f8a19027706c41aa8309063e0c3438086c30e8e443a09ac38116f104c64af88cd0177153c058406b8a9601ac05d40178af6005a05dc043005a2d5402d80170af60b5c2aa8b7c80d700b4035838f0aa200b416a80bb0f0104567fa812b205502ee0168a1f00e23fd481580bb064607d41ec8ca080d700b41c7802d05aa01ac4ce409f8aee2892035c05303ba23e405d834b053a0c8c19d83b50d821b743408e19046e08ec0bc806b034206b47c0819b049a07d4119809f05ba045417b40f98aee25a2076c0291c8902be1648e96813300a45df407b817602ba021c0470085011623882c080872c545a3802d00863fd406780450a96155416a8551013204c41b0814d1ece120444c90b903ae0a7c03d90d304621b5c55e8dd30d1e233a03dc8c900d30d045ba404594762d1c01680430016033c8158ff5026a3d7481d807b01da00b48158ff5207601ec0fe843f0ca601a407c804515ce00fc57f41359fea07e40fe80cf087e3ccc016800b003243bc1829011005a04d4005404595b6011460a413595fe011457340f980022be40228ae081db16c41bd8f1506b60aac31a862280f73fd40fc81fd087e3ffc182907b06da0f1450140699fea07e40fe802d205631fc0de8f15060a03e4155862080872d1c02180691466152c2a8807a80d31554016806916ae0d04029815480d3152c02d816e80872d1c0008043145e28d4519878300d228f42bf854900f7442400b4043968e01ec11f80430aba15245ab8b3b02da3a32021c23f00422dd411d823f0a9e05ec203829d00060cac36087650e0619dc5aa80170af2074c0218b3880f70084016817d056600b402c8ff500162bfc0fc8019028a0ac4877807b01da04d417a813a82fb00840be85b30a9e05ec5aa801700b60f4c0e9417b82f623c20bec021000205f40bf805b16622d3c3c18b5682ff0d041e98b6a82fb000447688f30f0623ea0bdc077002d05c6029834082df155401680170aa215e416b8d8e82db15e4112416b80aa0ecc0dc4161815a2bfa0afc70904390576206902082b7010467f40a1814235520acc15f1a55055e7d28d0480ef01dc47840078312001c685415188da11bc4db414b966200fc56f4143869a0d3c4a6414180ae102a09fc01f09f902e606980b8827300b47a582270b5d04de00081168263011c73a412d9f0a3fd488d8f4d03fa40ec84f830506da41da095c1f507b202d2093c0151ee23daa074c3d9041a03a203ac4bf00e9049619481168243104c7e1411d80b60a44355411781aa138c73890a307ea14a421d41079e9a03b2081c443038903fe86481f107923d4c10d808881fb0e941d390a3206a0fd2077c24d04ce09b449d918e81db3b2c02540799f8601e2070c56d071503660838483123102d602980b4819f0fa419a40cb854a11aa063c34f060e369c1988f211ea101f603e84e302ca370c7b6407d89c601f47b640c1849a343205cc02904de123471b40b7849a389a05ac0bb1f1a0caa058c0b11cfd02ce7a38f53079207c409640b19e8e0f247a990c903e218f409640a9861237dc2378eaf0e590276184870b0e021b6a04dc175078a0e8a048c34f12c20c2200bc06706fe005c016805b147607fc0e58e7b1242093410f812105d901b602d80ef1b79001e0038b3900821e0c6e24007964e01040038783147e024404d857903a601b4566854f221101b602d806c81370c243808ebb146e3c04034409186fe005c47c400786fe005c51f80410122001c547802d00b60b5c8a48fa4800f00b41bf8efb06120c7c57f8df71d761b0c5458e8b000e076c23081451e9e2a52048c37f002e24f2036c29d07a6000c19386c10eca08ec3818675008501a663c8a3c808706c41aa8e8b204200e42b380690da20852020c0b700020104021806f016a08a2020c00100da336402d8001008101b604e802d00020b5c03380a10a9e35fa021c37f002e00ca020ca3f156900ce0008954804f0a7436e909b067500865aa801782fe005c03280210d42026c00b8065004e024402180330af601b40a040338042019427e8041004200cc4cc89a3222e118416d40418082263402b83af14fa2c62020c31f0cd60c2475d8df7031247ac0208057075e42fa020c96f134626247a7804108c2020204dc0210002005c03284fd012202d40008065005e0c24054829d00ae026a054c0a90539009e0488017004e) (ReplayFast.packedGroup 6 0x14c00440278aee2f8a008c7030e1a36ba003c0071629002604f8a1e800f28ec0198045004e001c0088009167200d402d801f1d760a2436e86c100d100d601a805900c100d616886dd0d82007c2a780348067009c2a7804d008a009c0038009003e01b46fb8ebb1de22bfc7a68f85006635549169055178d01b636086dd229a457463080f116ad01a68ae8f96808b01340138007065244ec4ce8053008901360088b388073016402989be804f00e400380110012009c59c8069009a2dc2034c05900b6018657f8f9121c101360268f9115fe2d541d6857917a101360018721133a2d54025c3db0dc9009e01c800700220ca408b8b39004e0116001834123fa3e5a01cc039008a025c0508066808b001c008803916aa03c459c403980220024003804516c20134089801f0072014c02580610152161427e899c809734740258a1e80c3018402591f480c30cd404f40458022002402280068097019409f4045808a00e61a080391f2d011600f8059008a002c0328c14808b014c02c82ca8073000c8fe8b38806b45745ab402780b22bfa008c0070012004400f8e38802b2b442bb8ac4801328ec00a8009000e009c01c803480770f6c08e4039807202b406a805b0656369c1938dbb07b61aac15e8461087612fc6de857b010e04142a4804a80730f6c02d80d502bd00d600a80270012001c2aa80ad01aa2c8c682894f018e153c3064027804e001c0048015006a016c1ed80670af6155404a40359d761b040a281db02f22d8402d83db06561a1c73c81f501460af407880350aaa24f2013c02716aa0054003803b00ce01142d983090e1619e4061803922a101162a4855511da3bbc47a403b802a152401d404396e215dc5bc403b800e002400a804300a60ca403080450076320489d8a12808b0a646c2913b143100ee029804503b6309c0eb827b007601a42fb82ea80d3288c6ce80bb0aee364201dc1db03ae0a7c1a881b101ae22dc23681f70dba1d9433d85c30bd208cc78c8567007608ec12b8101041e4202030c0f90261010e2a48b610b66018402182991d1901864ac80f9000647f48b04027804e002201cc1b106a200e40478e6a809b022c06740459ae23a2c0d88351011e35ba013c02716a9010e1958da705a21d940224027808e033a00ac043002a009c0048acd15520ad42bd80ad15a1010e02680f3000e013400480150226058475d8d9b0af6226a00aca3b002a001c013804301e6016c03640439ad235540c48d05014a253a00ac04300c2005411f80090226013402d8ebb06760f741cf822f0dba082c2bd85791b9e0b640d2404d804e2d52021c015004e03cc8708340802b0024021801501da001c0138d691afe3a445ef40438012001c01380b1016e01c40218f851e9a013402d83db0656062c6d38d7f0d7e3a446cc8efd00d207d40fe80b5060a26d47658a1a80d307648668199055a2f640df8fee809b355c506805300f6357c083808500d1010e0218d65009a365a05bc95112ae01344b640b192ca39e40fa8085016a2882042c3db1ad1010e6ab8a151afa0f6c021407194420d2c1d88d68804f00240038125004d01061a78e711eda0f641d48f40804f009c0208a3d20862a3c3a18ab480832dd40208027000e01c4042872f208602c4640831e810b009c59c407180e202140c480a50682014c50940a5869e08fc346827f0886390c0c9906103621c0c37f84630dbe1d746e782611d59021639780b680e30d0402989f680830024020900f0669010619a8ba1078e4312013ca3b000e15445ba8085047e0ca40208071004d02165ba800706520024020823f010a0294821809f063d02de0b888ca814b2e841e18334810b014c1ff407b86a201ea022c35103623c0c1a8856907c236b4254400994760294022800715fe00a402c80b70012021447c40b796c22b9c01f8b38814b28ec57f80590682458a04ac969065e348a036cd691a3e22d44b240698e0a2f22025c95d069e346a022c0450bf22bfa022ca3b15fe01140038067054a3bc436e8dcf0aee14ba022cb7914762bfc0348045000e0164778806d16c202e4069804b0dba09347568233053e0252036c41b16c101a6034804502c230ca034c007008a3bc436e86c11e4e08fc036805900d20a7c0ec81d703f2076c0bc81a1033a025477e81ef0612022c5ba80a100ee1554042409586122dd42aa808b06f218c40508077010b088c59c40699de21b7436090db0e1a08cc034824d033e06742f581fd034205e40ed8ffd060a0a6c2f084610ea22d52036c08b1f9e2d82034c05916ee0ee45734045800e011457f806d053e01a4131826f04d2075c0ec81f9060a0b4c1bc406d9de21b74119824d00d3011c025c19f01f6046c08885370962352a022c007008a2bfc02c83210d263bc436e86c11e4e08ac0738ae6808b001c0348aff21b63bc402286dd0466012c1268555033a17ac0a580e1239d01a60528ae6808b108419490db008a2b7c63591ce808b01145bb404b80b201a2003c0071629005e3538dc7002d010e37286851d25001e0038b46808300541e18f6b008e379c02083a51eda0fbc1678413010901061e18f6b074a148c0934033837a012a003c0071475005e6f9806a800f00b40218033002e001c5aa8041041215240368d9a80d70a942639071016e08ca003c03300d600b4000804302b6)) (q (ReplayFast.packedGroup 6 0x6e2a38b68802f011403480ab003601dc5b08b790aee2dc40208551133a2ce41ab805f15ce020457f8055002d02060208f85211a41bc0a9829f097e137c04d80d90102025c5bb40ab815639944a340ab808a01dc07c895f008224cc0558915015a259c7f08955009a39c40748904815b01dc07c895f211a3e1459189551c0624140778079016e397a055c0771246011407c895f008223344998969054a015407283cf117a15244ac40a380aa27da03bc077008a01dc79f88f8811b3fa40514077811a01da04ac03f174d02365938011009101de04680770129028e051904080ef023479f855300ed028e1558570812b00442a9808a811b023458a408f98be0236037803c8117051c67240899a1e38045d84025804a47b2042c053042d01ae0248069807a317a031cba109ce10c41588e79028a14c46c3404f874a41441d1404b80aa01aa020cf5301660f248648f470a06022407f80c5015500f60b98039808a2c9a01bc03714ae014c4de403780aa182a019d203132d00960378021962a00462ab818900220084012801303d23ec406781d4804b0044010855300021564019802513362dcc32e8b370e8643941f382711471009601985590022008459c899d16ea110c9058e3f21c900862a980110ab200040108b53007a2d7a010c025002200842ac83290082012c01b8b57166202c45ad8447069200e456f4037804a004401085590082004c0008309088e00dc04290ff1d7644b201bcadb005600da025c025002215640098001021a111c005802b15c100965aa8011000200942ac80330aa600f632e813d166d00ce0468010804b00942ac8b550af20c7c04a899f0b0e2642012c01100020352008c189002207a40198025167e07540eb8559007a07d459780b9008e15345a08b43235e017c0b18add224223ba012c0110aa600cc5a28579004a2d242ac8587165d009600880330026009422387191bf22b72012c011006607a4477854d03aa00945a1403383d2154c0098173031200cc0ea81d703ea0a7c2a6803d01721bb4034804b009e07a40ea8189008e3ec405d803303d215640ea81f503ae0a7c0c4803d0172004c034857716721bb4025854d014e2df485d8b6e8097011c2ac855316662d7c57085772242029c5b2403d8a9a07a40eb8013007a023a019c55302e600cc210855900962d4c32e813d242900ce0f4855302e6012c5af80470a9a48540ea86ed16ce07d4572803308b223da025c1e90ab2412c0ea829f03ea012c22c81e903aa07d4825829f002601a4376857915bd012e0f4801300d201062bc80d7014e2cc2008cb470a9a154c025817300220104027d21516e642ec5b34041884215342ac80471c0601040078db1019a289c5748adb1dba482c4c4404196722dd422190bb21e223d2008c54d0aa6011c0258173008248541228b5f16ce2c8c0088afc8083013c02580630081013e2ac804f16c5018e02380cd001e36c40318997146a00345704063808e0334051854d0aa615647e7808b00c615dc2c580ac81471564023817316662b6c5918fcf04b248441a18b3c8083012c2ac854d008e2ce405185770082079c7e78af9132e2d740b588f2819b003c6fc404f9676267c025855316e6033447d800f009e2df42bb844715d2034c6fc40cd876636ac822870307b239c47318b0080c703341d483a3074a0f6425f8063167a0ecc4d140cd866e2de2056cb3d16ca268c5b78aed1e861c0c1ec8e711cc62c12031c3950aee18a41e5870b06160c341838447053e39ac19987530ee61d246cf81d903ae127c30881f503b6146c0c880cd0b2a096c127822b0ac611dc38a85be808315fc59e8b65134623f40488dab0082029473187028097012c5ab80630aa62dca031c063133d012e06d80470ab2154c2a68e4701c202b406e854d0aa615640b9804b04124852025c57906121c7c0738103009628ba073c99109da2662070cb3f168a03ac49340ad808e391c2a685530ab202b406ecb31132a2d4c5a88133146502b62a6855302e602b490a80e7048902b60238579015a265c01d896e81b715642a9854d06ee037407080db167d0386210845b07a20384598899516a6050c22183b3117d038607080571e5e08247d240dd8ab2154c02380dd167e2d044c98b2f02822d1206ec5530ab203b406e8b5281db15342ac855302e6038402b8f730af24854073c25f16cd03864cd88c7058a264206ecb5511f20b1459c40d78af2316a06acb4f00c6265a067ce65040a3c6c14b40bba12a081478d81c2811f0bfc166808e8173011c5918fcf157100f60238e49209607a400982cd0592061c01e86ce816f120c0ba40b183d2029c376802108b22ee2056c0571ee502a60a88a00814b2c142bb8afc81470c2477780c311e9027e5428a9b021e236204bc461225d025602b800280f301e41d14017802e0c8203cc3bb00f1023e18082c70399022e1848701063e111c591808b1cc63bbc4d8408b971626945768b88810f03e44af4027804e2f6a042c0651b8101f646e8091153101ee12c80dc80db07ec182816900d901c61008167185501b62ce81210d6500ce0198f9280d30c7c74a80cc80731da46154015807200544bc406182ca008c07a405b80aa3dca012c1f500490136068807c808b3fdc00340119cc6004201ac3db016900ce3358010802b015452c4009802a) (ReplayFast.packedGroup 6 0x3c2ab804700c63094500803f01323922031c02d1c92288202dc06b006f34dc0078f3f1fee011c016911b1fea39244aa8a1302562ad2007c011006e016c007807300ea2ff465f80110aae33ac22185531986011c033806313be24a4890809480eb01cc007805b0022155c1a6802f08020c4a039c00f00b600442ab8ceb0a9a01ac66a400f806e016c008854d008e01cc03b8cc11802013c02f86a5125e03340078db1174a2a0403a80ca80ef00dc02d8011163a0186023834d005e0184385869b062501ce78b80111659016e2ac8011163500de0088559196a00dc02387771cca029c02d40378022399401b405b83d202f2020c05b008246bc15d8d32802f005c118406d8886016a001c00305c101ae0018f6480d3000c20240678006040a032c003012100ee001803a80c7000c08740618006027202fc003018d0176001828a80b7000c849405980060dca02bc0031be90156001835880a3000c18e404f80060c2a024c00305d9010e00182b4807b000c177401780060782006c003063d001e0038557159a00f4006802d002e110c00180e2802f001c2ac8a2e801b000c0038557159a15342ac83090e0200345428a93002e235a006c4431f064594006403d8006001c2a68559008e00f455988dd15122ac40ae810b075a2a8c724802d00f9005e00185590a9a005a020c0030f41005e00b8614807b154c0034037806e002201ac003061900be00183088057000c87140239dee001a010c0030451006e0018eee8033000c02d4017869e0d4454540158006111a006c003013d002e7a186ad0cb500260338003806a00f40018ae700160a7c0048021034e01ea005c02103b2075c0fa81db0035000e01180030aa2000c2a9800d005e000c00b80410032154c0068e6500562c540058015008600f2017c003002e0104004802f162a22ac02480091846030c60a4049962a010c00180170082106400180170082002458a88ab0086030c051402f8092002200dcfdf00110066001801b002e0104004802f0aa2006200dc0030036005c020800d0ab207ac0278e650179013e004802f00320044024cc05198a27a41168cb48087085c004401580ca005200dc0170006154c03540178006154c022400d801a006c0ed803502f21b0400181f1002e0e344ce4017802e28ea006c0350012069c0068038802f008c01a8009005e006c0ed80031f0a07c40f2908d00da01e40ba8109002e093401e83750011008e0408022806b003458a4023801a011483f800d008a023a00dc14503aa075c14f82ad00360c0c0fa800d008a081401a800d008a33bc01180aa806b452c011c1650046003402280d100060024017908d008201e40ba806907b20f9c0848b1501ee005c0d38461090609340498de11a91006e001800d008a3e140ea814503ea07ec58a81d7055a0c1404b8041040e0a7c01e801b14760214004401b800615fc00489e9092e069c11d8237031a1b143648dd31b8e3af40ef86d30cd2094c119401781a20182006c553000700340218017008a02340db800300c639e415884e7086214143124003802e0114021808d036e006c00180291d91009e1eb804e8037006c00b80450086023417f8fe9001200bc012c01303d2412c74b8fab0105000e0068017008a009485184bf0a7e010c78b808d00060e8c50183d9004e00d40fa8c33029e313c7028c22804f00940068003002e01142a680430a7e280c2ac8f17004d000e0068017008a00942ac80431e2e428c7ab854d0006009e01389d100aa003400b80450ab200240d18b38804f005c0228559003600244ff8a1901be26040068017008a156485184bf00863c5c004805903460222001c025002e01142a6800d21463d5c1d4855900863c5c61e8c33000626fc4e091a51349000e004802700a6000c381902118290096021800d002e011401283a3074e134c2ac83d6804b006c00b804500860034046800907b2156402891d7004a07d401a8049016a006c00680431e2e2ce451a803f144d014600b80450ab2006c021800d005a0092024c01b1302005c7fa81f500a2262201ac009004e02d44e540278036298a012d1cb01f9006e7fb8017964e00440068049008500365aa860d002e00342bc801b028a09942a6805d1b0a15640ab8289004a056200dc017001a15e400481e9143e015c00d87a303b244240fa8025006a0562012c001005a15642ab80a102ae01cc6c7401b802e00342bc81e9143e015c004854d03a23fdc6c28ff522120564729818a801b00340454017801a0114045400d8c1a004403780251911002600480770072003403f8f3f00ee021a006c0090aa600e2004c0110012481c05640098012005c022809b0082372c01c8b15079e006a004c045164e026c00b8b150162029400480271396298c0068b8c804f15440138a4d13662ec4029813717a61cbc1e78bdf0a922f5a013c1770166017c05f8b6d004d02ce4fb8053151d009e50980531569002603b8027001205da052c0b1015a15dc04d8017008a01dc020895f014a009c09b80471af63d747018d42816302b42bb809b008a01dc058804112be3f4405240b1802e2c5451d899d00a60d041e78f96815b01dc5bc409b808a026a055c02516b5005e0228017013701dc04bd07f010300945aa4017808a01dc00b8001162a2c9c5bc8b470aee2dc42a88b3919ae))) (q (q (ReplayFast.packedGroup 4 0x476c014400d964e003c01682ff207e093400681d6805b2c9c613800f964e00b40ff800f0302018a016c1e90053001c8954027809a04da011c0470095006e023803a801f011c3a5400b808e4252003c007164e011c022800f006e0bfc0db8029001600b488d8ff51f02392429880610191003614f8048801701140078b231e7e15642a68d371a1e006c0328952800f2c9c02291d1008e003421080451fd205cc02f803700ce008c2a685570052001c00981e920963a5c09783a5074e0ea41ec80411e86002c0368b9a800f011402f80370052154c01f8067061e003407e84bf09be135481e8007004d00a617f802900b9001e023853f084201142ab854d004612540188007005e37dc02b80090856014c0544067808a017c01b81b70395018e3d1819700c30a7c126804880bf003c022400d808a003402f8037001d017e01682ff00bb098c81f400d808e01147fa911b0a6200b4724800d0dbe003c80380c9048240fa02dc04700b901568208044807f079c00740378eea0aa4820400f8ab2003c7fb80371476003419c8c14806f003c79f8ff70a9a011c01b803f00c228ec02f8055122100fe007803700023fdc6118055153d00de01b85570a9a362401b806b210900de00d85530aae016c01b8b73001e155c7fb8acd1e7e00fc7078964807f) (ReplayFast.packedGroup 3 0xac56d400b80022d82003c009167200045b0800316d2003c8528dc480030034003800900022d1c59c88f900162d52007c00500222c540378b78801b001400680151b8a000c007800711ea2b8c22c80271332006457d400f80022d1a006c0050022010c58a400b8036016c51d800b133900260018118800f00140088b1500420012001c0050022000c58a4005801200e459380071fd200140078ff71e7e003402a807103d2004c0578cbc801f2c9c046800d964e0bfc0028fe9000e3fdc79f802500e100165938fe9001e476c0068005003e00a474b8149005a06d40c3823503ae0a7c00b402d83fa3262014cb27001e)) (q (ReplayFast.packedGroup 2 0x2c540378015009e014401780210d4a371c6f98009001a2dbc57188f5003a11644cc8023071a2bec51b8e65001e2d0a006c005002a1524006801300862cea009c0511be6371c01a8dd3000a0084017806f002201a4015803d16fa23ec00e84590066008c1c68b01159a39947a2800fa252030402c400d9dc6) (ReplayFast.packedGroup 0 0x38b55000a002c00080030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26879 : (runProg 6 (evenMask 217) (s26879,get4 s26879 0) p26879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h69 h74 h85 h89 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u16 := (R (R (R (R Z6217 u10 10) u55 55) u74 74) u119 119)
  have u80 := (R (R (R (R Z6218 u10 10) u55 55) u74 74) u119 119)
  have u64 := (R (R (R (R Z6219 u10 10) u55 55) u74 74) u119 119)
  have u128 := (R (R (R (R Z6220 u10 10) u55 55) u74 74) u119 119)
  have u25 := (R (R (R (R (R Z7244 u10 10) u55 55) u74 74) u89 89) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s26879 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1188 85),Z7006,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z7417,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3103 u128 128)⟩,⟨⟨Z293,Z4695,Z293,Z293⟩,⟨(R u32 Z1424 32),(R (R Z7103 u55 55) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,Z7538,Z2224,Z2224⟩,Z3375⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z6772,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1649 96),(R (R Z7199 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z7742,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3639⟩,⟨⟨Z921,(R (R Z6897 u55 55) u119 119),Z921,Z921⟩,⟨Z1873,Z7294,Z1873,Z1873⟩,⟨Z2736,(R (R Z7828 u55 55) u119 119),Z2736,Z2736⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4375,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1241 96),(R (R Z7031 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z7456,Z2083,Z2083⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z322 u3 3),Z5242,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1472 25),Z7142,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2249 48),Z7558,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3439⟩,⟨⟨Z638,Z6800,Z638,Z638⟩,⟨(R u114 Z1755 114),(R (R Z7220 u10 10) u74 74),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2428 112),(R (R Z7764 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3670⟩,⟨⟨Z989,(R (R Z6915 u10 10) u74 74),Z989,Z989⟩,⟨(R (R Z1919 u69 69) u97 97),Z7317,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2840,Z3877⟩⟩,⟨⟨⟨Z182,Z4475,Z182,Z182⟩,⟨(R (R Z1354 u74 74) u89 89),Z7053,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2141,Z7477,Z2141,Z2141⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z377 u16 16),Z5770,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1531 32),Z7161,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z7599,Z2308,Z2308⟩,Z3495⟩,⟨⟨Z680,Z6847,Z680,Z680⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7258 u10 10) u74 74),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7784,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3722⟩,⟨⟨Z1025,Z6937,Z1025,Z1025⟩,⟨Z1956,Z7370,Z1956,Z1956⟩,(R (R Z2970 u50 50) u57 57),Z4079⟩⟩,⟨⟨⟨Z247,Z4579,Z247,Z247⟩,⟨Z1385,Z7077,Z1385,Z1385⟩,⟨Z2189,Z7498,Z2189,Z2189⟩,Z3323⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6744 u55 55) u119 119),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z7181 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R (R Z7619 u55 55) u119 119),Z2338,Z2338⟩,Z3579⟩,⟨⟨(R Z748 u16 16),Z6875,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1846,(R (R (R (R Z7274 u10 10) u55 55) u74 74) u119 119),Z1846,Z1846⟩,⟨Z2646,Z7806,Z2646,Z2646⟩,Z3793⟩,⟨⟨(R u85 Z1122 85),Z6963,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2007,(R (R Z7393 u55 55) u119 119),Z2007,Z2007⟩,(R (R Z3049 u115 115) u121 121),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4311,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1206 32),Z7011,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z7422,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3109⟩,⟨⟨(R Z297 u69 69),Z4719,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1432 32),Z7130,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R (R Z7542 u55 55) u119 119),Z2229,Z2229⟩,Z3385⟩,⟨⟨Z601,Z6779,Z601,Z601⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7205 u10 10) u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2386 112),Z7746,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3647⟩,⟨⟨Z936,(R (R Z6901 u10 10) u74 74),Z936,Z936⟩,⟨Z1880,Z7301,Z1880,Z1880⟩,⟨Z2743,(R (R Z7837 u55 55) u119 119),Z2743,Z2743⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1247 96),(R (R Z7038 u10 10) u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7460,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3163⟩,⟨⟨Z333,Z5361,Z333,Z333⟩,⟨(R u85 Z1500 85),(R (R Z7148 u55 55) u119 119),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2261 48),(R (R Z7562 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3447⟩,⟨⟨(R Z644 u9 9),Z6809,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1765,(R (R Z7224 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z7771,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3680⟩,⟨⟨Z993,Z6919,Z993,Z993⟩,⟨Z1924,Z7329,Z1924,Z1924⟩,(R (R Z2887 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z189,Z4491,Z189,Z189⟩,⟨(R (R Z1358 u74 74) u89 89),Z7062,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2159 u10 10),Z7481,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z401 u80 80),Z6722,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1548 96),Z7165,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,Z7605,Z2315,Z2315⟩,Z3503⟩,⟨⟨Z705,Z6853,Z705,Z705⟩,⟨Z1819,(R (R Z7262 u10 10) u74 74),Z1819,Z1819⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7792 u55 55) u119 119),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3759⟩,⟨⟨Z1038,Z6941,Z1038,Z1038⟩,⟨Z1960,Z7374,Z1960,Z1960⟩,(R Z2995 u121 121),Z4127⟩⟩,⟨⟨⟨Z263,Z4611,Z263,Z263⟩,⟨Z1403,Z7085,Z1403,Z1403⟩,⟨Z2200,Z7523,Z2200,Z2200⟩,Z3327⟩,⟨⟨Z539,(R (R Z6749 u10 10) u74 74),Z539,Z539⟩,⟨(R u96 Z1601 96),(R (R Z7185 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z7625,Z2342,Z2342⟩,Z3613⟩,⟨⟨Z767,(R (R Z6880 u55 55) u119 119),Z767,Z767⟩,⟨Z1851,(R (R (R (R Z7279 u10 10) u55 55) u74 74) u119 119),Z1851,Z1851⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7812 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3808⟩,⟨⟨(R u85 Z1127 85),(R (R Z6967 u55 55) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2018,Z7402,Z2018,Z2018⟩,Z3060,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4331,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1218 32),Z7016,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z7447,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3126 u57 57)⟩,⟨⟨Z308,Z4840,Z308,Z308⟩,⟨(R u96 Z1446 96),Z7134,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z7546,Z2233,Z2233⟩,Z3424⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z6787,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1723,(R (R Z7209 u10 10) u74 74),Z1723,Z1723⟩,⟨(R u112 Z2390 112),Z7751,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3654⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6907 u10 10) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1887,Z7306,Z1887,Z1887⟩,⟨Z2750,(R (R Z7844 u55 55) u119 119),Z2750,Z2750⟩,Z3863⟩⟩,⟨⟨⟨Z158,Z4415,Z158,Z158⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7044 u10 10) u74 74),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2116,Z7469,Z2116,Z2116⟩,Z3189⟩,⟨⟨(R Z347 u69 69),Z5466,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1512 85),Z7152,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2275 112),Z7591,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3458⟩,⟨⟨Z657,Z6813,Z657,Z657⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7249 u10 10) u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),Z7775,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3703⟩,⟨⟨Z1005,Z6926,Z1005,Z1005⟩,⟨Z1934,(R (R Z7358 u55 55) u119 119),Z1934,Z1934⟩,(R Z2892 u128 128),Z4015⟩⟩,⟨⟨⟨Z193,Z4527,Z193,Z193⟩,⟨(R u25 Z1363 25),Z7066,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2167,(R (R Z7485 u55 55) u119 119),Z2167,Z2167⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z6732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1559 96),(R (R Z7169 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,Z7609,Z2328,Z2328⟩,Z3528⟩,⟨⟨(R Z721 u80 80),Z6860,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1828,(R (R Z7266 u10 10) u74 74),Z1828,Z1828⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7797,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3763⟩,⟨⟨(R u85 Z1070 85),Z6945,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1973,Z7378,Z1973,Z1973⟩,(R (R Z3020 u51 51) u57 57),Z4163⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4643,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R Z1407 u89 89),Z7089,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2205,Z7530,Z2205,Z2205⟩,Z3337⟩,⟨⟨Z556,(R (R Z6756 u10 10) u74 74),Z556,Z556⟩,⟨(R u96 Z1605 96),(R (R Z7189 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z7630,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3617⟩,⟨⟨(R Z775 u80 80),Z6885,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1859,(R (R (R (R Z7283 u10 10) u55 55) u74 74) u119 119),Z1859,Z1859⟩,⟨Z2673,Z7817,Z2673,Z2673⟩,Z3823⟩,⟨⟨(R u85 Z1131 85),Z6993,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2026 u119 119),Z7406,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3078 u64 64),Z4251⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4355,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1232 96),(R (R Z7023 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z7451,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3141⟩,⟨⟨Z315,Z5116,Z315,Z315⟩,⟨(R u96 Z1456 96),Z7138,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z7552,Z2241,Z2241⟩,Z3432⟩,⟨⟨Z628,Z6793,Z628,Z628⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7214 u10 10) u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2406 48),Z7757,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3661⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6911 u10 10) u74 74),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1894,Z7313,Z1894,Z1894⟩,⟨(R Z2759 u50 50),(R (R Z7849 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4435,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 Z1311 25),(R (R Z7048 u10 10) u74 74),(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7473,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R Z3205 u128 128)⟩,⟨⟨Z353,Z5603,Z353,Z353⟩,⟨(R u32 Z1521 32),Z7157,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z7595,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3488⟩,⟨⟨(R Z668 u69 69),Z6839,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1800,(R (R (R (R Z7253 u10 10) u55 55) u74 74) u119 119),Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z7779,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3712⟩,⟨⟨Z1018,Z6931,Z1018,Z1018⟩,⟨Z1951,Z7362,Z1951,Z1951⟩,Z2962,Z4047⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4547,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u25 Z1374 25),Z7072,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R Z2185 u74 74),Z7493,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3319⟩,⟨⟨Z512,Z6739,Z512,Z512⟩,⟨(R u32 Z1573 32),(R (R Z7174 u10 10) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R (R Z7614 u55 55) u119 119),Z2333,Z2333⟩,Z3555⟩,⟨⟨Z739,(R (R Z6870 u55 55) u119 119),Z739,Z739⟩,⟨Z1841,(R (R Z7270 u10 10) u74 74),Z1841,Z1841⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7801,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3769⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6954,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z7385,Z1977,Z1977⟩,Z3035,Z4191⟩⟩,⟨⟨⟨Z289,Z4671,Z289,Z289⟩,⟨(R Z1412 u89 89),Z7093,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2214,Z7534,Z2214,Z2214⟩,Z3357⟩,⟨⟨Z561,(R (R (R (R Z6760 u10 10) u55 55) u74 74) u119 119),Z561,Z561⟩,⟨(R u96 Z1643 96),(R (R Z7195 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R (R Z7737 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3632⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6891,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1868,(R (R (R (R Z7289 u10 10) u55 55) u74 74) u119 119),Z1868,Z1868⟩,⟨(R u49 Z2687 49),Z7822,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3830⟩,⟨⟨(R u85 Z1175 85),Z7001,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2030,Z7410,Z2030,Z2030⟩,Z3086,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4299,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1191,Z7007,Z1191,Z1191⟩,⟨(R u48 Z2041 48),Z7418,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z294 u69 69),Z4707,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1425 32),Z7104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,Z7539,Z2225,Z2225⟩,Z3378⟩,⟨⟨(R Z590 u16 16),Z6773,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1652 96),(R (R Z7200 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z7743,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3641⟩,⟨⟨(R u114 Z922 114),Z6898,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1874,Z7297,Z1874,Z1874⟩,⟨Z2737,(R (R Z7829 u55 55) u119 119),Z2737,Z2737⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4379,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1242 96),(R (R Z7032 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R (R Z7457 u55 55) u119 119),Z2084,Z2084⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R Z323 u3 3),Z5252,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1478 25),Z7145,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2253 48),Z7559,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3443⟩,⟨⟨(R Z639 u9 9),(R (R Z6802 u55 55) u119 119),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u114 Z1757 114),(R (R Z7221 u10 10) u74 74),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u112 Z2429 112),(R (R Z7765 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨Z990,(R (R Z6916 u10 10) u74 74),Z990,Z990⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7319,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z2864 u55 55) u64 64),Z3878⟩⟩,⟨⟨⟨Z183,Z4479,Z183,Z183⟩,⟨(R Z1355 u89 89),Z7054,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2144,Z7478,Z2144,Z2144⟩,Z3211⟩,⟨⟨(R Z379 u16 16),Z5772,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 Z1535 32),Z7162,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z7600,Z2312,Z2312⟩,Z3496⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6849,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7259 u10 10) u74 74),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u49 Z2500 49),(R (R Z7787 u55 55) u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3733⟩,⟨⟨Z1027,Z6938,Z1027,Z1027⟩,⟨Z1957,Z7371,Z1957,Z1957⟩,(R (R Z2971 u50 50) u57 57),Z4083⟩⟩,⟨⟨⟨Z257,Z4583,Z257,Z257⟩,⟨Z1394,(R (R Z7078 u55 55) u119 119),Z1394,Z1394⟩,⟨Z2191,Z7499,Z2191,Z2191⟩,Z3324⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6745,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7182 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z7620,Z2339,Z2339⟩,Z3589⟩,⟨⟨(R Z749 u16 16),Z6877,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R (R Z7275 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2647,(R (R Z7808 u55 55) u119 119),Z2647,Z2647⟩,Z3794⟩,⟨⟨(R u85 Z1124 85),Z6964,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2010,(R (R Z7394 u55 55) u119 119),Z2010,Z2010⟩,(R (R Z3051 u115 115) u121 121),Z4219⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4319,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1212 32),(R (R Z7012 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z7444,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3114⟩,⟨⟨(R Z298 u69 69),Z4723,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1440 96),Z7131,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z7543,Z2230,Z2230⟩,Z3388⟩,⟨⟨Z611,Z6780,Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7206 u10 10) u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2387 112),Z7747,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3649⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6902 u10 10) u74 74),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1881,Z7302,Z1881,Z1881⟩,⟨Z2744,(R (R Z7838 u55 55) u119 119),Z2744,Z2744⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4403,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u25 Z1255 25),(R (R Z7039 u10 10) u74 74),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7464 u55 55) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3181 u64 64)⟩,⟨⟨Z336,Z5436,Z336,Z336⟩,⟨(R u85 Z1501 85),Z7149,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2269 112),(R (R Z7563 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3452⟩,⟨⟨Z650,Z6810,Z650,Z650⟩,⟨Z1770,(R (R Z7225 u10 10) u74 74),Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R (R Z7772 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3697⟩,⟨⟨Z999,Z6923,Z999,Z999⟩,⟨Z1925,Z7353,Z1925,Z1925⟩,(R (R Z2888 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨Z190,Z4503,Z190,Z190⟩,⟨(R Z1359 u74 74),Z7063,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2162 u10 10),Z7482,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3250⟩,⟨⟨(R Z403 u80 80),Z6724,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1549 96),Z7166,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z7606,Z2319,Z2319⟩,Z3505⟩,⟨⟨Z706,Z6856,Z706,Z706⟩,⟨Z1820,(R (R Z7263 u10 10) u74 74),Z1820,Z1820⟩,⟨(R u114 (R u113 Z2551 113) 114),(R (R Z7793 u55 55) u119 119),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3760⟩,⟨⟨Z1039,(R (R Z6942 u55 55) u119 119),Z1039,Z1039⟩,⟨Z1963,Z7375,Z1963,Z1963⟩,Z3005,Z4135⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4615,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1404,Z7086,Z1404,Z1404⟩,⟨Z2202,Z7525,Z2202,Z2202⟩,Z3328⟩,⟨⟨Z542,(R (R Z6750 u10 10) u74 74),Z542,Z542⟩,⟨(R u96 Z1602 96),(R (R Z7186 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,(R (R Z7627 u55 55) u119 119),Z2343,Z2343⟩,Z3614⟩,⟨⟨(R Z772 u80 80),Z6881,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1852,(R (R Z7280 u10 10) u74 74),Z1852,Z1852⟩,⟨(R u114 Z2668 114),(R (R Z7813 u55 55) u119 119),(R u114 Z2668 114),(R u114 Z2668 114)⟩,Z3810⟩,⟨⟨(R u85 Z1128 85),Z6969,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2021,Z7403,Z2021,Z2021⟩,(R Z3073 u64 64),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1219 32),(R (R Z7018 u55 55) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z7448,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z309,Z4845,Z309,Z309⟩,⟨(R u96 Z1450 96),Z7135,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,(R (R Z7548 u55 55) u119 119),Z2235,Z2235⟩,Z3427⟩,⟨⟨Z618,Z6788,Z618,Z618⟩,⟨(R Z1734 u2 2),(R (R Z7210 u10 10) u74 74),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2402 48),Z7753,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3656⟩,⟨⟨Z967,(R (R Z6908 u10 10) u74 74),Z967,Z967⟩,⟨Z1891,Z7310,Z1891,Z1891⟩,⟨Z2754,(R (R Z7845 u55 55) u119 119),Z2754,Z2754⟩,Z3864⟩⟩,⟨⟨⟨Z159,Z4419,Z159,Z159⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7045 u10 10) u74 74),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7470 u55 55) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3190⟩,⟨⟨(R Z348 u69 69),Z5491,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1515 u89 89),Z7153,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2279 112),Z7592,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3460⟩,⟨⟨Z660,(R (R Z6814 u55 55) u119 119),Z660,Z660⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7250 u10 10) u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),Z7776,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3704⟩,⟨⟨Z1014,(R (R Z6928 u55 55) u119 119),Z1014,Z1014⟩,⟨Z1943,Z7359,Z1943,Z1943⟩,Z2946,Z4019⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1371 25),Z7067,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2168,Z7486,Z2168,Z2168⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z6733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1560 96),Z7170,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z7610,Z2329,Z2329⟩,Z3531⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6863,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1830,(R (R Z7267 u10 10) u74 74),Z1830,Z1830⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7798,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3764⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6949,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1974,(R (R Z7379 u55 55) u119 119),Z1974,Z1974⟩,(R (R Z3023 u51 51) u57 57),Z4167⟩⟩,⟨⟨⟨Z285,Z4647,Z285,Z285⟩,⟨(R Z1408 u89 89),Z7090,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2209,Z7531,Z2209,Z2209⟩,Z3339⟩,⟨⟨Z557,(R (R Z6757 u10 10) u74 74),Z557,Z557⟩,⟨(R u96 Z1606 96),(R (R Z7192 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z7733,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3618⟩,⟨⟨Z883,Z6886,Z883,Z883⟩,⟨Z1864,(R (R Z7284 u10 10) u74 74),Z1864,Z1864⟩,⟨Z2674,Z7818,Z2674,Z2674⟩,Z3826⟩,⟨⟨Z1147,Z6994,Z1147,Z1147⟩,⟨(R Z2027 u119 119),(R (R Z7407 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3080,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4359,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1235 96),Z7024,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z7452,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3147⟩,⟨⟨Z316,Z5122,Z316,Z316⟩,⟨(R u96 Z1457 96),Z7139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R (R Z7553 u55 55) u119 119),Z2242,Z2242⟩,Z3433⟩,⟨⟨Z632,Z6796,Z632,Z632⟩,⟨Z1749,(R (R Z7217 u10 10) u74 74),Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z7758,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3663⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z6912 u10 10) u74 74),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1896,Z7314,Z1896,Z1896⟩,⟨Z2776,(R (R Z7850 u55 55) u119 119),Z2776,Z2776⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4455,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1312 25),(R (R (R (R Z7049 u10 10) u55 55) u74 74) u119 119),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7474,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R Z3206 u128 128)⟩,⟨⟨Z354,Z5632,Z354,Z354⟩,⟨(R u32 Z1522 32),Z7158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z7596,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3489⟩,⟨⟨(R Z669 u69 69),Z6842,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1809,(R (R Z7254 u10 10) u74 74),Z1809,Z1809⟩,⟨(R u112 Z2477 112),Z7781,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3713⟩,⟨⟨Z1022,Z6932,Z1022,Z1022⟩,⟨Z1953,Z7364,Z1953,Z1953⟩,Z2965,Z4059⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4551,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u25 Z1375 25),Z7073,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R Z2186 u74 74),Z7494,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3320⟩,⟨⟨Z518,Z6740,Z518,Z518⟩,⟨(R u32 Z1574 32),(R (R Z7178 u10 10) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z7615,Z2334,Z2334⟩,Z3559⟩,⟨⟨Z741,Z6871,Z741,Z741⟩,⟨Z1843,(R (R Z7271 u10 10) u74 74),Z1843,Z1843⟩,⟨(R u114 Z2574 114),Z7803,(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3771⟩,⟨⟨Z1095,(R (R Z6955 u55 55) u119 119),Z1095,Z1095⟩,⟨Z1990,(R (R Z7388 u55 55) u119 119),Z1990,Z1990⟩,Z3044,Z4199⟩⟩,⟨⟨⟨Z290,Z4679,Z290,Z290⟩,⟨Z1413,Z7094,Z1413,Z1413⟩,⟨Z2217,(R (R Z7535 u55 55) u119 119),Z2217,Z2217⟩,Z3359⟩,⟨⟨Z562,(R (R Z6761 u10 10) u74 74),Z562,Z562⟩,⟨(R u96 Z1644 96),(R (R Z7196 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z7738,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3633⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6892,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1869,(R (R Z7290 u10 10) u74 74),Z1869,Z1869⟩,⟨(R u49 Z2698 49),(R (R Z7823 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3831⟩,⟨⟨(R u85 Z1177 85),Z7002,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2032 48),Z7413,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3094,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1199 u119 119),Z7009,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2044 48),(R (R Z7419 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3105⟩,⟨⟨(R Z295 u69 69),Z4711,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1426 32),Z7128,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,Z7540,Z2226,Z2226⟩,Z3380⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z6775 u55 55) u119 119),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7201 u10 10) u74 74),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u112 Z2378 112),(R (R Z7744 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3642⟩,⟨⟨(R u114 Z928 114),Z6899,(R u114 Z928 114),(R u114 Z928 114)⟩,⟨Z1875,Z7298,Z1875,Z1875⟩,⟨Z2738,(R (R Z7833 u55 55) u119 119),Z2738,Z2738⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4383,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1244 96),(R (R Z7033 u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2105 u9 9),Z7458,(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R Z326 u3 3),Z5256,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1485 25),Z7146,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2255 48),Z7560,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3445⟩,⟨⟨(R Z640 u9 9),Z6803,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u114 Z1758 114),(R (R Z7222 u10 10) u74 74),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u112 Z2430 112),Z7769,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3677⟩,⟨⟨Z991,Z6917,Z991,Z991⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7326,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z2865 u55 55) u64 64),Z3880⟩⟩,⟨⟨⟨Z187,Z4483,Z187,Z187⟩,⟨(R (R Z1356 u74 74) u89 89),Z7058,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2157,(R (R Z7479 u55 55) u119 119),Z2157,Z2157⟩,Z3223⟩,⟨⟨Z380,Z6713,Z380,Z380⟩,⟨(R u96 Z1546 96),(R (R Z7163 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R (R Z7601 u55 55) u119 119),Z2313,Z2313⟩,Z3498⟩,⟨⟨(R Z695 u16 16),Z6850,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7260 u10 10) u74 74),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7788,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3756⟩,⟨⟨Z1036,Z6939,Z1036,Z1036⟩,⟨Z1958,Z7372,Z1958,Z1958⟩,(R u114 Z2986 114),Z4107⟩⟩,⟨⟨⟨Z261,Z4587,Z261,Z261⟩,⟨Z1395,Z7079,Z1395,Z1395⟩,⟨Z2193,Z7500,Z2193,Z2193⟩,Z3325⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6746,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z7183 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R (R Z7623 u55 55) u119 119),Z2340,Z2340⟩,Z3591⟩,⟨⟨Z761,(R (R Z6878 u55 55) u119 119),Z761,Z761⟩,⟨Z1848,(R (R Z7277 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2648,Z7809,Z2648,Z2648⟩,Z3799⟩,⟨⟨(R u85 Z1125 85),Z6965,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2014,Z7398,Z2014,Z2014⟩,Z3052,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1215 32),Z7013,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z7445,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3120⟩,⟨⟨Z300,Z4727,Z300,Z300⟩,⟨(R u96 Z1444 96),Z7132,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,Z7544,Z2231,Z2231⟩,Z3394⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z6784,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7207 u10 10) u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2388 112),Z7748,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3651⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6903 u10 10) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1885,(R (R Z7303 u55 55) u119 119),Z1885,Z1885⟩,⟨Z2748,(R (R Z7839 u55 55) u119 119),Z2748,Z2748⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4407,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R Z7040 u10 10) u74 74),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2110,Z7465,Z2110,Z2110⟩,(R Z3182 u64 64)⟩,⟨⟨Z343,Z5440,Z343,Z343⟩,⟨(R u85 Z1506 85),Z7150,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z7588,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3455⟩,⟨⟨Z651,Z6811,Z651,Z651⟩,⟨(R Z1787 u3 3),(R (R Z7226 u10 10) u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2434 112),Z7773,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3699⟩,⟨⟨Z1001,Z6924,Z1001,Z1001⟩,⟨Z1930,Z7354,Z1930,Z1930⟩,(R (R Z2890 u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨Z191,Z4507,Z191,Z191⟩,⟨Z1360,(R (R Z7064 u55 55) u119 119),Z1360,Z1360⟩,⟨Z2164,(R (R Z7483 u55 55) u119 119),Z2164,Z2164⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R Z404 u80 80),(R (R Z6727 u55 55) u119 119),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1556 96),(R (R Z7167 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z7607,Z2326,Z2326⟩,Z3506⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6857,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1821,(R (R Z7264 u10 10) u74 74),Z1821,Z1821⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7794,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3761⟩,⟨⟨Z1040,Z6943,Z1040,Z1040⟩,⟨Z1968,Z7376,Z1968,Z1968⟩,Z3006,Z4151⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4627,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1405,Z7087,Z1405,Z1405⟩,⟨Z2203,(R (R Z7527 u55 55) u119 119),Z2203,Z2203⟩,Z3333⟩,⟨⟨Z545,(R (R Z6754 u10 10) u74 74),Z545,Z545⟩,⟨(R u96 Z1603 96),(R (R Z7187 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R (R Z7628 u55 55) u119 119),Z2344,Z2344⟩,Z3615⟩,⟨⟨(R Z773 u80 80),Z6882,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1853,(R (R Z7281 u10 10) u74 74),Z1853,Z1853⟩,⟨(R u114 Z2669 114),(R (R Z7814 u55 55) u119 119),(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3813⟩,⟨⟨(R u85 Z1129 85),Z6970,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2024 u119 119),Z7404,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3075 u64 64),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1221 32),Z7019,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z7449 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z310,Z5001,Z310,Z310⟩,⟨(R u96 Z1451 96),Z7136,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,Z7549,Z2237,Z2237⟩,Z3428⟩,⟨⟨Z621,(R (R Z6789 u55 55) u119 119),Z621,Z621⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R (R Z7211 u10 10) u55 55) u74 74) u119 119),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2403 48),(R (R Z7755 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3658⟩,⟨⟨Z968,(R (R Z6909 u10 10) u74 74),Z968,Z968⟩,⟨Z1892,Z7311,Z1892,Z1892⟩,⟨(R Z2756 u50 50),Z7846,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3866⟩⟩,⟨⟨⟨Z160,Z4423,Z160,Z160⟩,⟨Z1307,(R (R Z7046 u10 10) u74 74),Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z7471,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3191⟩,⟨⟨(R Z349 u69 69),Z5492,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1519,(R (R Z7154 u55 55) u119 119),Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R (R Z7593 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3463⟩,⟨⟨(R Z665 u69 69),Z6815,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1796,(R (R Z7251 u10 10) u74 74),Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z7777,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3706⟩,⟨⟨Z1016,Z6929,Z1016,Z1016⟩,⟨Z1944,Z7360,Z1944,Z1944⟩,Z2958,Z4035⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4539,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 Z1372 25),Z7068,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2170,Z7487,Z2170,Z2170⟩,Z3317⟩,⟨⟨(R u65 Z450 65),Z6734,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1561 96),Z7171,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z7612,Z2330,Z2330⟩,Z3534⟩,⟨⟨Z724,(R (R Z6865 u55 55) u119 119),Z724,Z724⟩,⟨Z1834,(R (R (R (R Z7268 u10 10) u55 55) u74 74) u119 119),Z1834,Z1834⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R Z7799 u55 55) u119 119),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3765⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6951,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1975,Z7380,Z1975,Z1975⟩,(R (R Z3025 u51 51) u57 57),Z4175⟩⟩,⟨⟨⟨Z287,Z4659,Z287,Z287⟩,⟨(R Z1409 u89 89),(R (R Z7091 u55 55) u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2210,Z7532,Z2210,Z2210⟩,Z3351⟩,⟨⟨Z559,(R (R Z6758 u10 10) u74 74),Z559,Z559⟩,⟨(R u96 Z1607 96),(R (R Z7193 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z7735,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3619⟩,⟨⟨Z894,Z6887,Z894,Z894⟩,⟨Z1865,(R (R (R (R Z7287 u10 10) u55 55) u74 74) u119 119),Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R (R Z7819 u55 55) u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3827⟩,⟨⟨Z1148,Z6996,Z1148,Z1148⟩,⟨(R Z2028 u119 119),Z7408,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3081,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4363,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1236 96),Z7025,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z7454,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z320,Z5129,Z320,Z320⟩,⟨(R u96 Z1458 96),Z7140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z7554,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3434⟩,⟨⟨Z633,Z6798,Z633,Z633⟩,⟨(R u114 Z1750 114),(R (R Z7218 u10 10) u74 74),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u48 Z2409 48),(R (R Z7759 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3665⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R (R (R Z6913 u10 10) u55 55) u74 74) u119 119),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1897,Z7315,Z1897,Z1897⟩,⟨Z2780,(R (R Z7851 u55 55) u119 119),Z2780,Z2780⟩,Z3874⟩⟩,⟨⟨⟨Z173,Z4459,Z173,Z173⟩,⟨(R u25 Z1314 25),(R (R Z7050 u10 10) u74 74),(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2136,(R (R Z7475 u55 55) u119 119),Z2136,Z2136⟩,(R Z3207 u128 128)⟩,⟨⟨Z356,Z5706,Z356,Z356⟩,⟨(R u32 Z1523 32),(R (R Z7159 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z7597,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3491⟩,⟨⟨(R Z670 u69 69),(R (R Z6844 u55 55) u119 119),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7256 u10 10) u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),Z7782,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3715⟩,⟨⟨Z1023,Z6933,Z1023,Z1023⟩,⟨Z1954,Z7365,Z1954,Z1954⟩,(R (R Z2967 u50 50) u57 57),Z4063⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4563,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u25 Z1376 25),Z7075,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R Z2187 u74 74),Z7496,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3321⟩,⟨⟨Z519,Z6741,Z519,Z519⟩,⟨(R u32 Z1575 32),(R (R Z7179 u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z7617,Z2335,Z2335⟩,Z3560⟩,⟨⟨Z742,Z6873,Z742,Z742⟩,⟨Z1844,(R (R Z7272 u10 10) u74 74),Z1844,Z1844⟩,⟨Z2628,(R (R Z7804 u55 55) u119 119),Z2628,Z2628⟩,Z3773⟩,⟨⟨Z1114,Z6957,Z1114,Z1114⟩,⟨(R Z1998 u55 55),Z7391,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R (R Z3046 u115 115) u121 121),Z4207⟩⟩,⟨⟨⟨Z291,Z4683,Z291,Z291⟩,⟨(R u32 Z1419 32),Z7099,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z7536,Z2218,Z2218⟩,Z3361⟩,⟨⟨Z563,(R (R Z6763 u10 10) u74 74),Z563,Z563⟩,⟨(R u96 Z1645 96),(R (R Z7197 u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z7740,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3635⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6893,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1870,(R (R Z7291 u10 10) u74 74),Z1870,Z1870⟩,⟨(R (R Z2705 u21 21) u55 55),Z7824,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3842⟩,⟨⟨(R u85 Z1185 85),Z7003,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2035 48),Z7414,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3099 u128 128),Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4307,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z7010,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z7420,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3108⟩,⟨⟨(R Z296 u69 69),Z4715,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1431 32),Z7129,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z7541,Z2227,Z2227⟩,Z3384⟩,⟨⟨Z600,Z6776,Z600,Z600⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7202 u10 10) u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2385 112),Z7745,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3644⟩,⟨⟨(R Z930 u81 81),Z6900,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1879,Z7300,Z1879,Z1879⟩,⟨Z2742,Z7834,Z2742,Z2742⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4391,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1245 96),(R (R Z7037 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7459,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3158⟩,⟨⟨Z332,Z5257,Z332,Z332⟩,⟨(R Z1490 u21 21),Z7147,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),(R (R Z7561 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3446⟩,⟨⟨(R Z643 u9 9),Z6808,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1760 u97 97),(R (R (R (R Z7223 u10 10) u55 55) u74 74) u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2431 112),Z7770,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3679⟩,⟨⟨Z992,Z6918,Z992,Z992⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7328 u55 55) u119 119),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R Z2866 u64 64),Z3881⟩⟩,⟨⟨⟨Z188,Z4487,Z188,Z188⟩,⟨(R (R Z1357 u74 74) u89 89),Z7060,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2158 u10 10),Z7480,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R Z400 u80 80),(R (R Z6714 u10 10) u74 74),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1547 96),Z7164,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z7602,Z2314,Z2314⟩,Z3500⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z6852 u55 55) u119 119),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1818,(R (R (R (R Z7261 u10 10) u55 55) u74 74) u119 119),Z1818,Z1818⟩,⟨(R u114 (R u113 Z2549 113) 114),(R (R Z7791 u55 55) u119 119),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3758⟩,⟨⟨Z1037,Z6940,Z1037,Z1037⟩,⟨Z1959,(R (R Z7373 u55 55) u119 119),Z1959,Z1959⟩,(R u114 Z2989 114),Z4123⟩⟩,⟨⟨⟨Z262,Z4607,Z262,Z262⟩,⟨Z1396,Z7082,Z1396,Z1396⟩,⟨Z2197,Z7522,Z2197,Z2197⟩,Z3326⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6748 u10 10) u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R (R Z7184 u10 10) u55 55) u74 74) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z7624,Z2341,Z2341⟩,Z3594⟩,⟨⟨Z763,(R (R Z6879 u55 55) u119 119),Z763,Z763⟩,⟨Z1850,(R (R Z7278 u10 10) u74 74),Z1850,Z1850⟩,⟨(R (R Z2651 u50 50) u51 51),Z7810,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3800⟩,⟨⟨(R u85 Z1126 85),Z6966,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2016,Z7401,Z2016,Z2016⟩,Z3054,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4327,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1216 32),Z7014,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z7446,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3125⟩,⟨⟨Z304,Z4731,Z304,Z304⟩,⟨(R u96 Z1445 96),(R (R Z7133 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z7545,Z2232,Z2232⟩,Z3395⟩,⟨⟨(R Z616 u80 80),Z6786,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1712,(R (R Z7208 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R (R Z7750 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3653⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6904 u10 10) u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1886,Z7304,Z1886,Z1886⟩,⟨Z2749,(R (R Z7843 u55 55) u119 119),Z2749,Z2749⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4411,Z141,Z141⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R Z7043 u10 10) u74 74),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2113,Z7468,Z2113,Z2113⟩,(R Z3184 u64 64)⟩,⟨⟨Z346,Z5441,Z346,Z346⟩,⟨(R u85 Z1507 85),Z7151,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z7589,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3456⟩,⟨⟨Z654,Z6812,Z654,Z654⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7248 u10 10) u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),Z7774,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3701⟩,⟨⟨Z1002,Z6925,Z1002,Z1002⟩,⟨Z1931,Z7356,Z1931,Z1931⟩,(R (R Z2891 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z192,Z4511,Z192,Z192⟩,⟨(R u25 Z1362 25),Z7065,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2165,(R (R Z7484 u55 55) u119 119),Z2165,Z2165⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z405 u80 80),(R (R Z6731 u10 10) u74 74),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1558 96),(R (R Z7168 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R (R Z7608 u55 55) u119 119),Z2327,Z2327⟩,Z3510⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6859 u55 55) u119 119),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1822,(R (R Z7265 u10 10) u74 74),Z1822,Z1822⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7795,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3762⟩,⟨⟨Z1041,Z6944,Z1041,Z1041⟩,⟨Z1971,Z7377,Z1971,Z1971⟩,Z3018,Z4155⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4635,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1406,Z7088,Z1406,Z1406⟩,⟨Z2204,Z7529,Z2204,Z2204⟩,Z3335⟩,⟨⟨Z548,(R (R Z6755 u10 10) u74 74),Z548,Z548⟩,⟨(R u96 Z1604 96),(R (R Z7188 u10 10) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R (R Z7629 u55 55) u119 119),Z2345,Z2345⟩,Z3616⟩,⟨⟨(R Z774 u80 80),(R (R Z6884 u10 10) u74 74),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1854,(R (R Z7282 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u114 Z2670 114),Z7815,(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3816⟩,⟨⟨(R u85 Z1130 85),Z6992,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2025,Z7405,Z2025,Z2025⟩,(R Z3077 u64 64),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4343,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1229 96),Z7020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z7450,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3134⟩,⟨⟨Z314,Z5060,Z314,Z314⟩,⟨(R u96 Z1452 96),Z7137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z7551,Z2239,Z2239⟩,Z3430⟩,⟨⟨Z622,Z6790,Z622,Z622⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7212 u10 10) u74 74),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2405 48),Z7756,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3660⟩,⟨⟨(R Z983 u81 81),(R (R Z6910 u10 10) u74 74),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1893,Z7312,Z1893,Z1893⟩,⟨(R Z2757 u50 50),Z7847,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3868⟩⟩,⟨⟨⟨Z161,Z4427,Z161,Z161⟩,⟨(R u25 Z1309 25),(R (R Z7047 u10 10) u74 74),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7472,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3204⟩,⟨⟨(R Z352 u69 69),Z5506,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1520 32),Z7155,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z7594,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3465⟩,⟨⟨(R Z666 u69 69),Z6816,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1798,(R (R Z7252 u10 10) u74 74),Z1798,Z1798⟩,⟨(R u112 Z2473 112),(R (R Z7778 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3708⟩,⟨⟨Z1017,Z6930,Z1017,Z1017⟩,⟨Z1948,Z7361,Z1948,Z1948⟩,Z2959,Z4043⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4543,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u25 Z1373 25),Z7069,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R Z2184 u74 74),Z7491,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3318⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6738,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1572,(R (R Z7173 u10 10) u74 74),Z1572,Z1572⟩,⟨Z2332,Z7613,Z2332,Z2332⟩,Z3553⟩,⟨⟨Z735,Z6866,Z735,Z735⟩,⟨Z1839,(R (R Z7269 u10 10) u74 74),Z1839,Z1839⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7800,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3767⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6952,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1976,(R (R Z7384 u55 55) u119 119),Z1976,Z1976⟩,Z3031,Z4179⟩⟩,⟨⟨⟨Z288,Z4663,Z288,Z288⟩,⟨(R Z1410 u89 89),Z7092,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2212,Z7533,Z2212,Z2212⟩,Z3352⟩,⟨⟨Z560,(R (R Z6759 u10 10) u74 74),Z560,Z560⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7194 u10 10) u74 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u48 Z2360 48),Z7736,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3620⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6888,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1867,(R (R (R (R Z7288 u10 10) u55 55) u74 74) u119 119),Z1867,Z1867⟩,⟨(R u49 Z2686 49),Z7820,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3828⟩,⟨⟨Z1165,(R (R Z6997 u55 55) u119 119),Z1165,Z1165⟩,⟨(R Z2029 u119 119),Z7409,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3082,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4367,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1238 96),(R (R Z7027 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z7455,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z321 u3 3),Z5236,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1466,(R (R Z7141 u55 55) u119 119),Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R (R Z7557 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3437⟩,⟨⟨Z634,Z6799,Z634,Z634⟩,⟨(R u114 Z1754 114),(R (R Z7219 u10 10) u74 74),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u48 Z2411 48),(R (R Z7763 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3668⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z6914 u10 10) u74 74),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1899,(R (R Z7316 u55 55) u119 119),Z1899,Z1899⟩,(R Z2784 u117 117),Z3875⟩⟩,⟨⟨⟨Z179,Z4463,Z179,Z179⟩,⟨(R u25 Z1316 25),(R (R Z7052 u10 10) u74 74),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2138,Z7476,Z2138,Z2138⟩,(R Z3208 u128 128)⟩,⟨⟨Z357,Z5754,Z357,Z357⟩,⟨(R u32 Z1530 32),Z7160,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z7598,Z2295,Z2295⟩,Z3493⟩,⟨⟨Z679,Z6845,Z679,Z679⟩,⟨(R Z1813 u97 97),(R (R Z7257 u10 10) u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7783 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3716⟩,⟨⟨Z1024,Z6936,Z1024,Z1024⟩,⟨Z1955,Z7367,Z1955,Z1955⟩,(R (R Z2968 u50 50) u57 57),Z4067⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4575,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1380,Z7076,Z1380,Z1380⟩,⟨(R Z2188 u74 74),(R (R Z7497 u55 55) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3322⟩,⟨⟨Z531,Z6742,Z531,Z531⟩,⟨(R u32 Z1576 32),(R (R Z7180 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,Z7618,Z2336,Z2336⟩,Z3561⟩,⟨⟨(R Z747 u16 16),(R (R Z6874 u55 55) u119 119),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1845,(R (R Z7273 u10 10) u74 74),Z1845,Z1845⟩,⟨Z2645,Z7805,Z2645,Z2645⟩,Z3774⟩,⟨⟨(R Z1119 u21 21),Z6962,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2004,(R (R Z7392 u55 55) u119 119),Z2004,Z2004⟩,(R (R Z3047 u115 115) u121 121),Z4211⟩⟩,⟨⟨⟨Z292,Z4691,Z292,Z292⟩,⟨(R u32 Z1420 32),Z7102,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z7537,Z2223,Z2223⟩,Z3372⟩,⟨⟨Z564,Z6764,Z564,Z564⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7198 u10 10) u55 55) u74 74) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z7741,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3637⟩,⟨⟨Z920,Z6894,Z920,Z920⟩,⟨Z1871,Z7293,Z1871,Z1871⟩,⟨Z2734,(R (R Z7827 u55 55) u119 119),Z2734,Z2734⟩,Z3847⟩,⟨⟨(R u85 Z1186 85),(R (R Z7005 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2038 48),Z7416,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3101 u128 128),Z4287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26879 ok26879)
