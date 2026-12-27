import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s35779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 270365) (lf 7600896314765679738910) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 91270270533670) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 9224173755661961019406) (lf 1777873) (lf 1777873))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 15704998062) (lf 9298140896832749518900) (lf 15704998062) (lf 15704998062)) (node (lf 1486237360156401674) (lf 6124949611188743929864) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9298240007368015970476) (lf 945838390623420438) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252833928) (lf 8043492064049366286352) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213615283) (lf 10805583946) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929188018558074372242) (lf 882780301137838088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204713140467) (lf 9224173767756588924964) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 101715094462601) (lf 9150296715071022415900) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751533025091634) (lf 141296774529038) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003542139035) (lf 801717706868277260) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 945853785665323058) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 99517145063557) (lf 9150566932148176764958) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 1157562555134066738) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15906676933) (lf 8707809036785230168078) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 8043735281518988918842) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472298815684) (lf 8707502788712033533960) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856946225) (lf 9224110711864247484442) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295670931) (lf 9297996761853464100880) (lf 14295670931) (lf 14295670931)) (node (lf 12685058227) (lf 88519813447688) (lf 12685058227) (lf 12685058227)) (node (lf 52232641470487) (lf 1125974681821495304) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389500989) (lf 945846089083928612) (lf 8389500989) (lf 8389500989))) (node (node (lf 10404369013426366930954) (lf 7527091322972686172188) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124077) (lf 1157554856673509398) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 8707809035685718540300) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 1126007667170328644) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 2617434119) (lf 2617434119)) (node (lf 11678318759) (lf 9298077842039919706156) (lf 11678318759) (lf 11678318759)) (node (lf 4899528711) (lf 108862456283206) (lf 4899528711) (lf 4899528711)) (node (lf 136355549839528) (lf 6125057705276382412822) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 25840603766799) (lf 927848737165393964) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 7748326140072920563720) (lf 122609439662223) (lf 122609439662223)) (node (lf 8120868917) (lf 7305793443383040573466) (lf 8120868917) (lf 8120868917))) (node (node (lf 17044108140551) (lf 7379409281792660979736) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015642841239) (lf 801729253753634828) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 6051225687487578062860) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 9224254833649393369126) (lf 1056895) (lf 1056895))) (node (node (lf 10478020867438799962124) (lf 9298077833243826683932) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091037) (lf 88521021702170) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 6125012664882062114830) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 137447141654602) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3260781) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766217) (lf 9372026949020989390894) (lf 11342766217) (lf 11342766217)) (node (lf 119310502125765) (lf 17247879242) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873101) (lf 7231925400095752077334) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 1144052856904466556) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 8855419056655101018196) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 747672309900558344) (lf 14027432137) (lf 14027432137)) (node (lf 139654621708470) (lf 1062934181837635610) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 118208171548823) (lf 7600977376260437671960) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 738678859104550926) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 8707601870102859120652) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 7305793456577180106802) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798350) (lf 7527046288075924013086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 1157562554194542628) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 738668411596603406) (lf 778273) (lf 778273)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1319069) (lf 8855274911780210950174) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 1157532868319674418) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 8707745986390446866446) (lf 1712289) (lf 1712289))) (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068316686594672459788) (lf 8043618185729653817398) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928820162635) (lf 630578719588712456) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211023) (lf 8707809041183276679190) (lf 7584211023) (lf 7584211023))) (node (node (lf 1728659) (lf 8043555114444149587984) (lf 1728659) (lf 1728659)) (node (lf 837769598330101906) (lf 725157614459142152) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5973385299) (lf 8707754990291166740488) (lf 5973385299) (lf 5973385299)) (node (lf 140204578791611) (lf 882795694300626980) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7969822190145161576584) (lf 7379454319987958022172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107355) (lf 1157515274254319638) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855771) (lf 7748515293456293724172) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 891820483325509700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284316102788) (lf 9372080983420424912926) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857246212) (lf 141300398112836) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 909351) (lf 9224434964440348983310) (lf 909351) (lf 909351))) (node (node (lf 774704907479523460) (lf 3359103) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 6051207670890045292552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132188794928) (lf 747682205505208346) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14295670937) (lf 9371864802941729341456) (lf 14295670937) (lf 14295670937)) (node (lf 846777897163571364) (lf 1062938031873163272) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384979) (lf 6124958620587021942796) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606779068) (lf 7231925408891845099558) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107765) (lf 1157562553255018518) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 1125976880844750860) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 1126008766681661510) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 13745036271623) (lf 13745036271623)) (node (lf 22542605918217) (lf 8855419034664868462636) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664488512367419398) (lf 1157540566243360838) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846266603) (lf 7748371183765775745046) (lf 16846266603) (lf 16846266603))) (node (node (lf 81604190059559036492267526) (lf 981891933230809140) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780697969049742) (lf 9298239989218691383372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059751022734) (lf 6125057697579801018376) (lf 122059751022734) (lf 122059751022734)) (node (lf 204517216518196) (lf 9224254827052323602458) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 47830433718279) (lf 7379454317788934766616) (lf 47830433718279) (lf 47830433718279)) (node (lf 105015642742935) (lf 88520081883148) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 7305604284502109274124) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 891803993067012134) (lf 2105599) (lf 2105599))) (node (node (lf 12684861595) (lf 8043744272225569259548) (lf 12684861595) (lf 12684861595)) (node (lf 4228309023) (lf 801730904430362660) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 693632412906897422) (lf 14967070935) (lf 14967070935)) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524453) (lf 8043618184630142189620) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1157554860700041298) (lf 14564270279) (lf 14564270279)) (node (lf 130307900154029) (lf 8707664925995200561174) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82209907429036952849072140) (lf 7895891089861657165840) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9224119709167897591816) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 7231871364596804927524) (lf 2039929) (lf 2039929))) (node (node (lf 963857191877664914) (lf 9372080980121890029592) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622761) (lf 882794047180668942) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978075) (lf 7231871351402665394188) (lf 67626206978075) (lf 67626206978075)) (node (lf 3514795) (lf 882803390882021426) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031887) (lf 8043564129339985739806) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 882796795087323174) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 7305658328797149446158) (lf 1056857) (lf 1056857)) (lf 3326259)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 8043681222930297585694) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 141299190153266) (lf 2105505) (lf 2105505)) (node (lf 1876163) (lf 7748524301755060109326) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686309) (lf 9372080996614564446262) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710733) (lf 9224002615577585745928) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 6125057707475405668378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 7527082309176361648144) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 725164211529007112) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832804051) (lf 1062924286098489352) (lf 14832804051) (lf 14832804051)) (node (lf 9372081034555501134010) (lf 8707755005684329529380) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 882794047717539862) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967399051418) (lf 7748524300655548481548) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293463) (lf 9224263857341322543172) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546759) (lf 9371864816135868874792) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670172896167502018) (lf 1157540566109143108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 6567734527049943171094) (lf 16711983305) (lf 16711983305))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026184060967) (lf 8043708269816829296716) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556295) (lf 7305586267904576503816) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056435) (lf 9224119719063502241818) (lf 2056435) (lf 2056435))) (node (node (lf 14295670917) (lf 5829873772398985314328) (lf 14295670917) (lf 14295670917)) (node (lf 30239992635415) (lf 1125988426656464904) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384919) (lf 639588117866725388) (lf 14564384919) (lf 14564384919)) (node (lf 69827243663455) (lf 8707664934791293583398) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 837756402579759250) (lf 8043618171436002656284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107381) (lf 882794047985975322) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 6567716508253387145230) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 1062958371093446726) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318121824421) (lf 8043699246124900122670) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575234) (lf 1126008769299300422) (lf 117661167575234) (lf 117661167575234)) (node (lf 68727060930637) (lf 6567788570245471715350) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938927759) (lf 954875284275494988) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 738665110645800968) (lf 7583965261) (lf 7583965261)) (node (lf 16712097975) (lf 891797395997245466) (lf 16712097975) (lf 16712097975))) (node (node (lf 47832446984199) (lf 7527055291976643887128) (lf 47832446984199) (lf 47832446984199)) (node (lf 7010591510958326464662) (lf 1062938032141598732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048106303450790821912) (lf 693631315811188748) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162371) (lf 91266847686694) (lf 3162371) (lf 3162371))) (node (node (lf 14832345229) (lf 9371927859933582409756) (lf 14832345229) (lf 14832345229)) (node (lf 12819325111) (lf 1157533966891794468) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9224065669270903930894) (lf 14967038159) (lf 14967038159)) (lf 3522857))) (node (node (node (lf 756688309946753156) (lf 3457393) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 6789194545579406164104) (lf 9298077846437966217268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490495625) (lf 141303082762348) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 882787995303313430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015053) (lf 7379400270195359711248) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 9372026973210245202010) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 7748434226463977652232) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 747687705479266340) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 6862900449926877265948) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 78070291898382) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 8707610877302113878028) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178765) (lf 8707755013380910923826) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592719) (lf 7896017198347805163550) (lf 122608365592719) (lf 122608365592719)) (node (lf 466993) (lf 891803994342080550) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 747675610851360782) (lf 1827033) (lf 1827033)) (lf 3506487)))) (node (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 1315079681447600132) (lf 9298077834343338311710) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1728707) (lf 1157554858552557618) (lf 1728707) (lf 1728707)) (node (lf 133056612303042) (lf 945833992576909326) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 81000833945388945089052676) (lf 3342715) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 9371864826031473524794) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323533) (lf 7231763262812585050120) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 738675006250450970) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147957907) (lf 7896026197850478526480) (lf 12147957907) (lf 12147957907)) (node (lf 33538661834789) (lf 882794046778015752) (lf 33538661834789) (lf 33538661834789)) (node (lf 990910679573217476) (lf 945830695921139720) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372076526007534436538) (lf 1062939679261278244) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 50031738707979) (lf 8043591149838238384156) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001260109979) (lf 88520752971798) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869901) (lf 945832893065281548) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 1126007667170033732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 4764803079) (lf 4764803079)) (node (lf 3691307015) (lf 8043618180232095678508) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172895966150788) (lf 141300398407748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081577) (lf 7748326147769501958166) (lf 16712081577) (lf 16712081577))) (node (node (lf 25839664226315) (lf 878304192522305566) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328850567594819598) (lf 9298113888429124780108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197523471) (lf 6051225685288554807304) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315699) (lf 7748434236359582302234) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250788484) (lf 7895909108658213191704) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 101717107859607) (lf 725164211797442572) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 6051207673089068548108) (lf 14430134423) (lf 14430134423)) (node (lf 17114816703) (lf 882796791396335654) (lf 17114816703) (lf 17114816703))) (node (node (lf 981886983952621714) (lf 9371783744745506291740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685058205) (lf 88521021407258) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 7748308128972945932302) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 115456103563338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 8043708253324154880046) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 129753177489482) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868428) (lf 7748380190965030502422) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113260302041231) (lf 1080983770423492698) (lf 113260302041231) (lf 113260302041231)) (node (lf 7583703057) (lf 9371927887421373104206) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9224110701968642834440) (lf 14027448525) (lf 14027448525)) (node (lf 17114751191) (lf 84669777920026) (lf 17114751191) (lf 17114751191))) (node (node (lf 10256777044239291965446) (lf 9297969744653746339864) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639541) (lf 1157562552583929868) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 7231862344203410636812) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 9224317884044176670758) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870935) (lf 6862945487022662680606) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 1157540563961659428) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 7305649321597894688782) (lf 14966972575) (lf 14966972575)) (lf 3457327))) (node (node (node (lf 900812294652559497) (lf 3178869) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 15772115119) (lf 9371873829932193398836) (lf 15772115119) (lf 15772115119)) (node (lf 50032947060747) (lf 5239505895649074839560) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104127393965) (lf 7748524306153106620438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 6862900443329807499280) (lf 114908697043081) (lf 114908697043081)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505596499) (lf 7305793433487435923464) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243499579) (lf 801730898591891492) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774792) (lf 7822131141761518780444) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 33539064487963) (lf 945844441963970574) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072629275) (lf 7305712370893166362636) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211535) (lf 1062947375842672690) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 7527091324072197799966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 945847192018108454) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 801718803963985934) (lf 1810649) (lf 1810649)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 270361) (lf 7822257243650597011486) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 141298385141798) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 7305793436785970806798) (lf 2105561) (lf 2105561))) (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 9371927873127721943092) (lf 1417261) (lf 1417261)) (node (lf 1486237360290619402) (lf 6567671468958578475016) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9298226494919463764140) (lf 1062931982679883798) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237139) (lf 6715371526736136437776) (lf 1237139) (lf 1237139)) (node (lf 102816619585683) (lf 137449759055994) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 9224254817156718952456) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139105067229403) (lf 7305793448880598712356) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12416393353) (lf 9297870667660967264284) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091610) (lf 1125988427059118094) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356819) (lf 9224173754562449391628) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 9224317890641246437426) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 9298140884738121613342) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918762827780) (lf 891820489163980868) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906676901) (lf 945833994456023054) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 639585921259388936) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161132323242064) (lf 6567788572444494970906) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12147990681) (lf 9371783738148436525072) (lf 12147990681) (lf 12147990681)) (node (lf 12148170917) (lf 74775448338440) (lf 12148170917) (lf 12148170917)) (node (lf 47834326425623) (lf 5534662810227242549260) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 9224317882944665042980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404369013426501148682) (lf 7896026204447548293148) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124061) (lf 88520753266710) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 945832894944395276) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 945864778902487110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 12215189671) (lf 9371864818334892130348) (lf 12215189671) (lf 12215189671)) (node (lf 5839118407) (lf 108860308799558) (lf 5839118407) (lf 5839118407)) (node (lf 131956697792680) (lf 7231862349700968775702) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 43432789811215) (lf 981891932693938220) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 9298140910026889052236) (lf 11745419407) (lf 11745419407)) (node (lf 122059751022790) (lf 8707556831907562078216) (lf 122059751022790) (lf 122059751022790)) (node (lf 8389304373) (lf 882790194326568986) (lf 8389304373) (lf 8389304373))) (node (node (lf 30238650343447) (lf 7526983234382605828120) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 882794047046451212) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 6125012663782550487052) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 891803990651093030) (lf 1056893) (lf 1056893))) (node (node (lf 10478164998020239958042) (lf 9371864809538799108124) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 1125988427864424474) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 6567734522651896659982) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 1062964968163213394) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 9372080992216517935150) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512069) (lf 137449758998602) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 7305712376390724501526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 6715299469142098378768) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686383) (lf 9298140914424935563348) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 7748380183268449107976) (lf 16174948557) (lf 16174948557)) (node (lf 136355683942582) (lf 9224434971037418749978) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 118209782145171) (lf 8043699234030272217112) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 1157515273717448718) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 738667312084975628) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 882803388466102322) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550765582) (lf 8043555122140730982430) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 801732003941990438) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 9224110705267177717774) (lf 761945) (lf 761945)) (lf 3227955)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1319065) (lf 9150422816960100646942) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 891810593559330866) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 882783599672721422) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 42332338626565) (lf 3506553) (lf 42332338626565) (lf 42332338626565)) (node (lf 11068532865974057410572) (lf 9371900852629469298742) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132458688581) (lf 7748263089678137262088) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 945838392502534166) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 8043564121643404345360) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376620331187) (lf 1157503178686709768) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6241820755) (lf 891787500392595464) (lf 6241820755) (lf 6241820755)) (node (lf 140204578660539) (lf 9224254832549881741348) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 747686058896179222) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051474) (lf 8707745985290935238668) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211543) (lf 7748524331441874059332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682362613892) (lf 7379517376979811090472) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 945863679390810145) (lf 117111747322053) (lf 117111747322053)) (node (lf 581671) (lf 1125977980356378638) (lf 581671) (lf 581671))) (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304812884109) (lf 9372026955618059157562) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 6124994647185017716744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 7748380193164053757978) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147990661) (lf 8043708236831480463376) (lf 12147990661) (lf 12147990661)) (node (lf 1499191) (lf 1157554855733985288) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 6567680478356856487948) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513899808129212) (lf 7305712385186817523750) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102815008776339) (lf 7600896313666168111132) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094009373) (lf 738678859909857306) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 5682272792713718054926) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 8707809067571555745862) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920724715757726105608) (lf 9298140892434703007788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 118211393167559) (lf 1157554859894734918) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941739) (lf 8707601875600417259542) (lf 1941739) (lf 1941739))) (node (node (lf 81605370651179753903570950) (lf 981891933365026870) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719377) (lf 9372026965513663807564) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 6567779555349635563528) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 204517484953652) (lf 891797393581326362) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 47832447000599) (lf 7527028270378879615000) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292327) (lf 945844441829752844) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 693631313395269644) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 9224263840848648126502) (lf 2105597) (lf 2105597))) (node (node (lf 14832345243) (lf 8855419025868775440412) (lf 14832345243) (lf 14832345243)) (node (lf 8523341879) (lf 882795697723179044) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 7748326143371455447054) (lf 14967070927) (lf 14967070927)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342749833) (lf 9297996781644673400884) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125705) (lf 141301337931858) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091621) (lf 801723204426416150) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 7231925392399170682888) (lf 16174948497) (lf 16174948497)) (node (lf 1693423836756377656) (lf 7305658340891777351716) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 963870386017198226) (lf 6198817663272125448220) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 1157532865903755278) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905995) (lf 7305658327697637818380) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 9224254840246463135794) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076303) (lf 6862999530218191224862) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 1157532867514368038) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 747675608435441678) (lf 1056849) (lf 1056849)) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 1315079681447624741) (lf 7600977379558972555294) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 945853789087875122) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 8707754993589701623822) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3244411) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879686285) (lf 8043681238323460374586) (lf 11879686285) (lf 11879686285)) (node (lf 59928551661581) (lf 6051171642093026263048) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735119) (lf 6567779565245240213530) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 9297969740255699828752) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 738678858701897736) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 74774173270024) (lf 14295916741) (lf 14295916741)) (node (lf 9372081034555501002938) (lf 891802893555384356) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673615371) (lf 9297933718055750565916) (lf 32437673615371) (lf 32437673615371)) (node (lf 16845889723) (lf 1157532866440626198) (lf 16845889723) (lf 16845889723)) (node (lf 1126020867820241050) (lf 8707754992490189996044) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326231) (lf 945863679390859332) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1006706695) (lf 1006706695)) (node (lf 3691323431) (lf 9372026945722454507560) (lf 3691323431) (lf 3691323431)) (node (lf 7822338331541218279556) (lf 1062957275004371012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 7231817313704694988822) (lf 16711983273) (lf 16711983273))) (node (node (lf 7527046286980976582788) (lf 878288799225069596) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61027123585063) (lf 9298086866831360507980) (lf 61027123585063) (lf 61027123585063)) (node (lf 43435743043599) (lf 7748308125674411048968) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990867) (lf 7231925402294775332890) (lf 1990867) (lf 1990867))) (node (node (lf 810733705035399300) (lf 6862891440528599253016) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11437260579666835849238) (lf 725157614727577612) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122609976631447) (lf 7748272099076415275020) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243663423) (lf 801732000519438374) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 981871590655615122) (lf 8855274910680699322396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107373) (lf 882790198017556506) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 7231799294908138962958) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 9224434995226674561094) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164741) (lf 3473761) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716168335525) (lf 8855355985369596788782) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570228418) (lf 1157562556476244038) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727060930605) (lf 7231871356900223533078) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198713999) (lf 981896882039767116) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703085) (lf 8855392031758801862734) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 7748371176069194350600) (lf 5436448785) (lf 5436448785)) (node (lf 17114800343) (lf 9224263834251578359834) (lf 17114800343) (lf 17114800343))) (node (node (lf 10256632915856673923078) (lf 6715425574329711493144) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825655833) (lf 1157554856002420748) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 9224065668171392303116) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 1125991174495617062) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 9372026939125384740892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 90170758610980) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 6125057700878335901710) (lf 17114587351) (lf 17114587351)) (lf 3391789))) (node (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550791341) (lf 9371864822732938641460) (lf 12550791341) (lf 12550791341)) (node (lf 14027399305) (lf 1126029660020228204) (lf 14027399305) (lf 14027399305)) (node (lf 132507057627309) (lf 7748515298953851863062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 7526974222785304559632) (lf 114908697059469) (lf 114908697059469)) (node (lf 1378133375436881971) (lf 9298276025712291807322) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846528083) (lf 8707664918298619166728) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979483) (lf 9224119724561060380708) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330428900450345598984) (lf 7379409283991684235292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 88520216100878) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 747674511339733004) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244301) (lf 891810590136778802) (lf 3244301) (lf 3244301))) (node (node (lf 7010483411371519295630) (lf 8043591150937750011934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 1157533967026012198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 9224119712466432475150) (lf 1827025) (lf 1827025)) (lf 3522871)))) (node (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 97867340300338) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 1062927584633372686) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218149) (lf 8043708259921224646714) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629957) (lf 7305550239107557474312) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541343790) (lf 7748371185964799000602) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14295441555) (lf 7379535378184181071888) (lf 14295441555) (lf 14295441555)) (node (lf 4094074931) (lf 1157532865501102088) (lf 4094074931) (lf 4094074931)) (node (lf 1761367) (lf 9224317867551502254088) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 90167336058916) (lf 2072701) (lf 2072701))) (node (node (lf 10404224882845128286218) (lf 9297969746852769595420) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16845856923) (lf 141297311105046) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1062926485121744908) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 8707809066472044118084) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543626759) (lf 3227987) (lf 1543626759) (lf 1543626759)) (node (lf 10846928735012546469894) (lf 7822338316140471222316) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1630279) (lf 1126007669787672644) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 8707556839604143472662) (lf 16174882985) (lf 16174882985))) (node (node (lf 43431850270731) (lf 981891931754414110) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879702695) (lf 9371900864724097204300) (lf 11879702695) (lf 11879702695)) (node (lf 61029271330831) (lf 7231817306008113594376) (lf 61029271330831) (lf 61029271330831)) (node (lf 16309182643) (lf 8707664928194223816730) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519223940) (lf 8043483061248158040088) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639143) (lf 738678858970333196) (lf 12416639143) (lf 12416639143)) (node (lf 14967038151) (lf 7305586270103599759372) (lf 14967038151) (lf 14967038151)) (node (lf 17114587327) (lf 7748515307749944885286) (lf 17114587327) (lf 17114587327))) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 945844442769276954) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 8707538820807587446798) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 1126015363751493706) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 8855364992568851546158) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 141303082745930) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1639378441600868396) (lf 8707610882799672016918) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113261375783055) (lf 1135026965952036954) (lf 113261375783055) (lf 113261375783055)) (node (lf 91882494582086001678942224) (lf 9150666037728258162766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448521) (lf 6567788562548890320904) (lf 14027448521) (lf 14027448521)) (node (lf 16309215415) (lf 1125984577425850394) (lf 16309215415) (lf 16309215415))) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 725162012908371982) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 7305649320498383061004) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 1062940778907402278) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915351) (lf 7379454321087469649950) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 1157554857613033508) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 738668409180684302) (lf 17114587295) (lf 17114587295)) (lf 3211569))) (node (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 12483674284) (lf 9298113875234985246772) (lf 12483674284) (lf 12483674284)) (node (lf 1486237360290627659) (lf 5534653800828964536328) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298240007368016167116) (lf 8707754997987748134934) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6493974569610265067656) (lf 7379409277394614468624) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 882780298721918984) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936701104218) (lf 7748434241857140441124) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10268893321) (lf 7895918118056491204636) (lf 10268893321) (lf 10268893321)) (node (lf 34638576115739) (lf 1157540562485264398) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 801717704452358156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 97863917453362) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843072142) (lf 8043600158137004769310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 1157540564095877158) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 7748434229762512535566) (lf 1810641) (lf 1810641)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 270353) (lf 7896044219945569435678) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1125991177113255974) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 882783597256802318) (lf 1777825) (lf 1777825))) (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 59926672416805) (lf 9372026952319524274228) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7231754255613330292744) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 82470754664470) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269907) (lf 7379454313390888255504) (lf 1269907) (lf 1269907)) (node (lf 133602945163411) (lf 725156514947497992) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 891787497976676360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067229371) (lf 882795691884707876) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14563877001) (lf 9371657643955939688476) (lf 14563877001) (lf 14563877001)) (node (lf 12685107379) (lf 725164212468531222) (lf 12685107379) (lf 12685107379)) (node (lf 122610245066907) (lf 7305793435686459179020) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457297) (lf 1062947375977168946) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 810742502202318980) (lf 9371927861033094037534) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459208065542299652) (lf 1157533969039278148) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15369543845) (lf 9224317870850037137422) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 9150566947541339553850) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 9224011622776840503304) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111225898279995991998988336) (lf 7231871359099246788634) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12147957893) (lf 8043699229632225706000) (lf 12147957893) (lf 12147957893)) (node (lf 12416622757) (lf 945844441561317384) (lf 12416622757) (lf 12416622757)) (node (lf 12617996333166656798742) (lf 5682236762817187397644) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139105067049149) (lf 1062939679395774500) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 102815008792731) (lf 8043600157037493141532) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107771) (lf 141297311399958) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 9224317869750525509644) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 1062958370958950470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 4765048839) (lf 4765048839)) (node (lf 12215238823) (lf 8043708252224643252268) (lf 12215238823) (lf 12215238823)) (node (lf 5302181895) (lf 141300532330566) (lf 5302181895) (lf 5302181895)) (node (lf 136354744303784) (lf 7305649325995941199894) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 43433863553039) (lf 981891932828155950) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226767) (lf 9371927886321861476428) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378695822) (lf 693629116787933192) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 204517485248596) (lf 7748515301152875118618) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 47830836387863) (lf 8043492068447412797464) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388647) (lf 1157532865769537548) (lf 12282388647) (lf 12282388647)) (node (lf 8120901719) (lf 6567734521552385032204) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 7748524314949199642662) (lf 1056889) (lf 1056889))) (node (node (lf 10478164998020239958028) (lf 8043708243428550230044) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 1157562553523453978) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 7231817309306648477710) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 9224435001823744327762) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653541) (lf 9371765743541136310324) (lf 11879653541) (lf 11879653541)) (node (lf 110514274869385) (lf 141304022384714) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 801723202010497046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82208726765350394861289480) (lf 7379382255796850196496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879686313) (lf 9372026969911710318676) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 8707610875103090622472) (lf 14027432081) (lf 14027432081)) (node (lf 139654621479094) (lf 1125984577426145306) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 118209782210711) (lf 9298077831044803428376) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 747686058359308302) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 9224110704167666089996) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 7748515314347014651954) (lf 3449251) (lf 3449251))) (node (node (lf 87421577519247) (lf 7379481342685233922078) (lf 87421577519247) (lf 87421577519247)) (node (lf 9371806279240076607646) (lf 882796790993436705) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761937) (lf 6567788565847425204238) (lf 761937) (lf 761937)) (lf 3277107)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 1319057) (lf 9297996769550045495326) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1157533967831318578) (lf 1450145) (lf 1450145)) (node (lf 1925349) (lf 9224254820455253835790) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 9298140897932261146678) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 8707493781512778776584) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 9224317875248083648534) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 6715425569931664982032) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177462849682) (lf 725162012505718792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704933445) (lf 9224263824355973709832) (lf 5704933445) (lf 5704933445)) (node (lf 138004481663163) (lf 891802891139465252) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 32437673631771) (lf 6862963500321660567580) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325107) (lf 1157516373765963798) (lf 12819325107) (lf 12819325107)) (node (lf 999920078253867162) (lf 882782500161093644) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 8707755023276515573828) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3440973) (lf 1351813) (lf 1351813)) (node (lf 1026919682631049348) (lf 7896026211044618059816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 945863684692525124) (lf 125907571875973) (lf 125907571875973)) (node (lf 196819963920422) (lf 6051225692985136201750) (lf 196819963920422) (lf 196819963920422))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 9372026963314640552008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 6567716504954852261896) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 8707610884998695272474) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295474309) (lf 9372026932528314974224) (lf 14295474309) (lf 14295474309)) (node (lf 31339772796951) (lf 88519813742600) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384967) (lf 7231763265011608305676) (lf 14564384967) (lf 14564384967)) (node (lf 1153060608667254972) (lf 801731998103519270) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 120407194820755) (lf 7822257242551085383708) (lf 120407194820755) (lf 120407194820755)) (node (lf 8389107757) (lf 747686059164614682) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 6051207674188580175886) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 945864780781600838) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920724719606218145800) (lf 9372026947921477763116) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963883583378350274) (lf 108862456578118) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2056427) (lf 738672809643114518) (lf 2056427) (lf 2056427))) (node (node (lf 81605370723237347941498886) (lf 1144021519950659638) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 9298276018015710412876) (lf 7583703087) (lf 7583703087)) (node (lf 122059683840142) (lf 7231862342004387381256) (lf 122059683840142) (lf 122059683840142)) (node (lf 17114800371) (lf 7748524308352129875994) (lf 17114800371) (lf 17114800371))) (node (node (lf 30238650327047) (lf 7527046284777389129752) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292311) (lf 1157540562351046668) (lf 12819292311) (lf 12819292311)) (node (lf 5973286937) (lf 7748326142271943819276) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 945847186716442662) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 9150566931048665137180) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 1157532867380150308) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 8707556835206096961550) (lf 17114587355) (lf 17114587355)) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653513) (lf 7600977391653600460852) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 1126015366369067090) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 9224173760060007530518) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82209907429036952849055752) (lf 6715317483540607893520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686377) (lf 9150666044325327929434) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 7305712368694143107080) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2040025) (lf 747687703063347236) (lf 2040025) (lf 2040025))) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 891801246435426318) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 747674508923813900) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 891810587720859698) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 7379508364282998194206) (lf 105014031999119) (lf 105014031999119)) (node (lf 499769) (lf 891803990382395425) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 7748380186566983991310) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 1315075283132653572) (lf 7896125284738862252062) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1614019) (lf 1157540564901183538) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 891790798927478798) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3277179) (lf 42334217805837) (lf 42334217805837)) (node (lf 15906250925) (lf 8043699252721969889338) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947084) (lf 6124958618387998687240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 7231862351899992031258) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161436819) (lf 7379517363785671557136) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579237) (lf 747686057956655112) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368581) (lf 1125974681821200392) (lf 14564368581) (lf 14564368581)) (node (lf 9372081034554964132026) (lf 9224263839749136498724) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859659787) (lf 7379481341585722294300) (lf 50029859659787) (lf 50029859659787)) (node (lf 12550824091) (lf 891801246972297238) (lf 12550824091) (lf 12550824091)) (node (lf 1126021967331868826) (lf 891789699415851020) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375385) (lf 1062957271447322692) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 2751782919) (lf 9372080988917983051816) (lf 2751782919) (lf 2751782919)) (node (lf 8412634141899923931268) (lf 1157554859760517188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369576617) (lf 7305604289999667413014) (lf 15369576617) (lf 15369576617))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 8043735291414593568844) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534031) (lf 675614718278418440) (lf 52232104534031) (lf 52232104534031)) (node (lf 1990835) (lf 7305712378589747757082) (lf 1990835) (lf 1990835))) (node (node (lf 954848893111255172) (lf 7379400274593406222360) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 101717107957911) (lf 1157503178955145228) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 8707502790911056789516) (lf 14430134471) (lf 14430134471)) (node (lf 14093889002893577273406) (lf 9224173768856100552742) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 981886983952629915) (lf 9150422815860589019164) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 891801247240732698) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7305586271203111387150) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1126008766681956422) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 9298077843139431333934) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 115459526115402) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 7305658333195195957270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198828687) (lf 1144026468625399884) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288670225) (lf 9150566958536455831630) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 8707601867903835865096) (lf 5436416017) (lf 5436416017)) (node (lf 17114800311) (lf 945840589646675994) (lf 17114800311) (lf 17114800311))) (node (node (lf 10256777031044749778950) (lf 7822230218754297856024) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639543) (lf 88520082178060) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 6125057699778824273932) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 8707809049979369701414) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 141298250629156) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 6567779558648170446862) (lf 14967038111) (lf 14967038111)) (lf 3522861))) (node (node (node (lf 900812294115631236) (lf 3506545) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15772016813) (lf 8043708256622689763380) (lf 15772016813) (lf 15772016813)) (node (lf 14564270217) (lf 1157562559026380908) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590605) (lf 882787997719232534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015049) (lf 8043483056850111528976) (lf 97316511015049) (lf 97316511015049)) (node (lf 168228903354419) (lf 9372081016405773746266) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237144659) (lf 801715507845021704) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 7231925407792333471780) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774806) (lf 7526983236581629083676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9150418326558640242840) (lf 78073983221774) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 9224119711366920847372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 9224263847445717893170) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 6863008537417445982238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 91270270238758) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 7231925395697705566222) (lf 2105567) (lf 2105567)) (lf 3359035)))) (node (node (node (node (lf 4630814725) (lf 3490121) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 8043744273325080887326) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 141299190448178) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 78072708153358) (lf 1876165) (lf 1876165))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992653) (lf 9298086856935755857978) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 639585918843469832) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 8707601877799440515098) (lf 1974385) (lf 1974385))) (node (node (lf 12147990675) (lf 7527109330774125920272) (lf 12147990675) (lf 12147990675)) (node (lf 3557187621) (lf 891801246032773128) (lf 3557187621) (lf 3557187621)) (node (lf 48934106587207) (lf 1062924286232985608) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615725) (lf 1125990074983989284) (lf 8389615725) (lf 8389615725))) (node (node (lf 10404368998033204142090) (lf 6863008536317934354460) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9224227824150620029082) (lf 945844442500841494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 76973196525580) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 945863681269973060) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 2617368583) (lf 2617368583)) (node (lf 100617059377319) (lf 8043699245025388494892) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302198343) (lf 1157562556342026308) (lf 5302198343) (lf 5302198343)) (node (lf 16711753897) (lf 693636813369327638) (lf 16711753897) (lf 16711753897))) (node (node (lf 17043571204103) (lf 927848736896958504) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702671) (lf 9298122895628379537484) (lf 11879702671) (lf 11879702671)) (node (lf 100949364644900102929432590) (lf 7305604282303086018568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599317) (lf 801725403449671706) (lf 8389599317) (lf 8389599317))) (node (node (lf 954862087519273092) (lf 6641539518842936737816) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416639127) (lf 1157515273583230988) (lf 12416639127) (lf 12416639127)) (node (lf 14430036119) (lf 7748308127873434304524) (lf 14430036119) (lf 14430036119)) (node (lf 1153061709118423230) (lf 8707745999584586399782) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 33537051025421) (lf 8043699236229295472668) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 1157540563290570778) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 675618016813301774) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 129749754937418) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 9298140893534214635566) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039078920) (lf 10805428298) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1639371844329504812) (lf 747680008897871894) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354318991) (lf 1144034165206794330) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702701) (lf 9298239990318203011150) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 7231871349203642138632) (lf 16174948559) (lf 16174948559)) (node (lf 17114521783) (lf 8707809043382299934746) (lf 17114521783) (lf 17114521783))) (node (node (lf 118207768879251) (lf 7527091320773662916632) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 1157507577135939598) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 738667309669056524) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 9224434977634488516646) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 8043537107742221467678) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 90170758905892) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 7748371179367729233934) (lf 778333) (lf 778333)) (lf 3326257))) (node (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 15704899756) (lf 8855419039062914973748) (lf 15704899756) (lf 15704899756)) (node (lf 12175256455500821782538) (lf 5682227753418909384712) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9298240007368016167084) (lf 891795196973989910) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674638256168252850316) (lf 7526983229984559317008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617462112403) (lf 88520082333708) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605092909203) (lf 7748515291257270468616) (lf 133605092909203) (lf 133605092909203)) (node (lf 1702428837122097210) (lf 8707664933691781955620) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12416393367) (lf 8043492070646436053020) (lf 12416393367) (lf 12416393367)) (node (lf 67624193450011) (lf 1157554856136638478) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139091) (lf 7748434228663000907788) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260687) (lf 1125997771565383730) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 7379535385880762466334) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 1062940782329954342) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 8707664921597154050062) (lf 2105565) (lf 2105565)) (lf 3408193))))) (node (node (node (node (node (lf 141837671120900) (lf 3547567) (lf 141837671120900) (lf 141837671120900)) (node (lf 1319071) (lf 8043618172535514284062) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 882803394304573490) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 7748515294555805351950) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9372080995515052818484) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 7305541231908302716936) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 1125982378402594838) (lf 8523751535) (lf 8523751535))) (node (node (lf 1466515) (lf 7379472327789397770256) (lf 1466515) (lf 1466515)) (node (lf 133603213598867) (lf 1157502079175065608) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 7748524298456525225992) (lf 1744981) (lf 1744981)) (node (lf 140204578791643) (lf 7748515306650433257508) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14564139161) (lf 6862945485923151052828) (lf 14564139161) (lf 14564139161)) (node (lf 138001394393267) (lf 738678859641421846) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356763) (lf 882782497745174540) (lf 138003676356763) (lf 138003676356763)) (node (lf 3490065) (lf 1125997771565678642) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155205) (lf 3293515) (lf 1155205) (lf 1155205)) (node (lf 1026919682631073957) (lf 9372026940224896368670) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459212463588810756) (lf 107762944655428) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 909383) (lf 1062927584767868942) (lf 909383) (lf 909383))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 9298140900131284402234) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815628) (lf 5682272789415183171592) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13577380161132323012656) (lf 7305658335394219212826) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295441541) (lf 9298077826646756917264) (lf 14295441541) (lf 14295441541)) (node (lf 12685058213) (lf 1157540562082611208) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748167) (lf 6051171644292049518604) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910140) (lf 1125990074984284196) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120407194837147) (lf 7379535384781250838556) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 1125988427595989014) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1062926485256241164) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 108859033731142) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8043735273822407524396) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 945864784204152902) (lf 5839052807) (lf 5839052807)) (node (lf 136355549610152) (lf 738672807227195414) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43433863667727) (lf 927848737702264884) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 9150666036628746534988) (lf 105015105872015) (lf 105015105872015)) (node (lf 114363102445710) (lf 9224065665972369047560) (lf 114363102445710) (lf 114363102445710)) (node (lf 204517485248564) (lf 882790196742488090) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 30238247673863) (lf 6715371531134182948888) (lf 30238247673863) (lf 30238247673863)) (node (lf 12282388631) (lf 891801246301208588) (lf 12282388631) (lf 12282388631)) (node (lf 5973401625) (lf 7231817308207136849932) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 8707755006783841157158) (lf 1056881) (lf 1056881))) (node (node (lf 10537361549) (lf 8043735265026314502172) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 747687708901818404) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 7305604285601620901902) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 1126015363751723090) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 7600896326860307644468) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 1062964971585765458) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639725) (lf 7748434234160559046678) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907356971112272592904) (lf 7526956208386795044880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879686289) (lf 9372081013107238862932) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 747672312316477448) (lf 16174948553) (lf 16174948553)) (node (lf 139654218825910) (lf 6567788577942053109796) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 819742003801809042) (lf 9372026936926361485336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 801729253887852558) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 6567788564747913576460) (lf 67626206978123) (lf 67626206978123)) (node (lf 3482023) (lf 8707746006181656166450) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031895) (lf 7527055295275178770462) (lf 105014032031895) (lf 105014032031895)) (node (lf 516157) (lf 882796797234806822) (lf 516157) (lf 516157)) (node (lf 729169) (lf 7231871352502177021966) (lf 729169) (lf 729169)) (lf 3309875)))) (node (node (node (node (lf 13020315780) (lf 3260741) (lf 13020315780) (lf 13020315780)) (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 97867340005426) (lf 2105521) (lf 2105521)) (node (lf 1990885) (lf 891790796511559694) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 9372062982216054931510) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 630578722004631560) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 1125982378402889750) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 7379508356586416799760) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376486105234) (lf 1157507576733286408) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14564368595) (lf 945830694042025992) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034555501134042) (lf 7748524313849688014884) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 50029859676187) (lf 7527046286976412385308) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 801729254424723478) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029675162) (lf 891789696999931916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 891820485741428804) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3457357) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 8043618178033072422952) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 945863682545041476) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 6125012669280108625942) (lf 16175112361) (lf 16175112361))) (node (node (lf 918828892453732493) (lf 3506559) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 9372081006510169096264) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 7231799291609604079624) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011597390000) (lf 747682207921127450) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295670941) (lf 9372080975723843518480) (lf 14295670941) (lf 14295670941)) (node (lf 34638307680279) (lf 141296371875848) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 7305550241306580729868) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7748434242956652068902) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 7896044218846057807900) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 801729254693158938) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 6124994650483552600078) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 9224317901636362715206) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (node (lf 10920724719606218129416) (lf 9372080991117006307372) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113263121064130) (lf 141300532625478) (lf 113263121064130) (lf 113263121064130)) (node (lf 1941613) (lf 9224110709665224228886) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 981891933633462330) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288703017) (lf 9372062994310682837068) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 7305649318299359805448) (lf 5436448841) (lf 5436448841)) (node (lf 16712098007) (lf 8707755000186771390490) (lf 16712098007) (lf 16712098007))) (node (node (lf 47832447049751) (lf 7379481339386699038744) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282290327) (lf 1062926485121409036) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 8707556834106585333772) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 1062940778772906022) (lf 2105585) (lf 2105585))) (node (node (lf 12684861581) (lf 9298140883638609985564) (lf 12684861581) (lf 12684861581)) (node (lf 8523341855) (lf 891802896977936420) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 693632415322816526) (lf 14967070879) (lf 14967070879)) (lf 3506473))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524425) (lf 8855355988668131672116) (lf 12416524425) (lf 12416524425)) (node (lf 14027399365) (lf 1157562557281550418) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091597) (lf 7305793441184017317910) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 6862891436130552741904) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 9298239996915272777818) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 801715505429102600) (lf 1728595) (lf 1728595)) (node (lf 2039993) (lf 7748380198661611896868) (lf 2039993) (lf 2039993))) (node (node (lf 963870386419851410) (lf 6420178592157042720796) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416524441) (lf 1157533965415399438) (lf 12416524441) (lf 12416524441)) (node (lf 52232909840411) (lf 7748380185467472363532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7748524321546269409330) (lf 3326217) (lf 3326217))) (node (node (lf 122606218043535) (lf 7600869293167915466782) (lf 122606218043535) (lf 122606218043535)) (node (lf 499761) (lf 891803996489564198) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 8707610878401625505806) (lf 1827037) (lf 1827037)) (lf 3473719)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 1315079681179164676) (lf 8043699237328807100446) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1630403) (lf 1062947379399721010) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 9224263827654508593166) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3309947) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992677) (lf 9298077849736501100602) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 6567680476157833232392) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 7305649328194964455450) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537345171) (lf 7527091316375616405520) (lf 10537345171) (lf 10537345171)) (node (lf 3825639475) (lf 801729253485199368) (lf 3825639475) (lf 3825639475)) (node (lf 14832804037) (lf 8707809033486695284744) (lf 14832804037) (lf 14832804037)) (node (lf 9298289549712696230074) (lf 945846087204814884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 8043564128240474112028) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856947) (lf 1157533965952270358) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 9224263826554996965388) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 107759522103364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (node (lf 3691372583) (lf 7527082324569524437036) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 107762944950340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081609) (lf 693636810953408534) (lf 16712081609) (lf 16712081609))) (node (node (lf 17043571204107) (lf 981891931620196380) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142112670088899641358) (lf 8855392030659290234956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 61028197556239) (lf 9224047651573859532808) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 801725401033752602) (lf 16846315731) (lf 16846315731))) (node (node (lf 954862087519273106) (lf 7526974227183351070744) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416639155) (lf 725162012774154252) (lf 12416639155) (lf 12416639155)) (node (lf 118211661586583) (lf 639588120282644492) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002892771967038) (lf 7305793449980110340134) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 981886983818403986) (lf 9297996768450533867548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685058221) (lf 1157533966220705818) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 675618014397382670) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 1062964968028782666) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766245) (lf 9371864819434403758126) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 141301337702474) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 747680006481952790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115996815) (lf 981897981551394894) (lf 95668115996815) (lf 95668115996815)) (node (lf 7583703081) (lf 9298140911126400680014) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 738665113061720072) (lf 7583965201) (lf 7583965201)) (node (lf 16711868599) (lf 1062934181703139354) (lf 16711868599) (lf 16711868599))) (node (node (lf 10256777044238889312262) (lf 7896017195049270280216) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639449) (lf 1125988426924900364) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 6567779557548658819084) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 945847188595556390) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 6715371534432717832222) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 945846092506480676) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 7231862345302922264590) (lf 17114587343) (lf 17114587343)) (lf 3359023))) (node (node (node (lf 900812294652502148) (lf 3539313) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15772115117) (lf 9298086853637220974644) (lf 15772115117) (lf 15772115117)) (node (lf 7969930299079227113608) (lf 141304022384750) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127590573) (lf 891795194558070806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316510998665) (lf 6346391609265000529936) (lf 97316510998665) (lf 97316510998665)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505580115) (lf 9224173752363426136072) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 7305712384087305895972) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 7600770212876601507868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 141296774234126) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 7231925394598193938444) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326221) (lf 945853783786209330) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 7379517371482252951582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 141298384846886) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 7305712371992677990414) (lf 1826977) (lf 1826977)) (lf 3391803)))) (node (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 8855419026968287068190) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336097181701) (lf 1125997774183022642) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876133) (lf 1125977980356083726) (lf 1876133) (lf 1876133))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 9371873833230728282170) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 7748272096877392019464) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946257) (lf 738675008666370074) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295474323) (lf 8043618164838932889616) (lf 14295474323) (lf 14295474323)) (node (lf 12416622771) (lf 74771757015048) (lf 12416622771) (lf 12416622771)) (node (lf 48934106587159) (lf 9224434961141814099976) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615709) (lf 8707809048879858073636) (lf 8389615709) (lf 8389615709))) (node (node (lf 10404369013426501156891) (lf 7379517370382741323804) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1062938032812687382) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1125976880844455948) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 9224317900536851087428) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 4764852231) (lf 4764852231)) (node (lf 100067236446375) (lf 9150503889449974857772) (lf 100067236446375) (lf 100067236446375)) (node (lf 5839069255) (lf 108856617779233) (lf 5839069255) (lf 5839069255)) (node (lf 136355549839560) (lf 9224065673668950442006) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 25839664226311) (lf 981891932425502760) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524477583) (lf 8855419052257054507084) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 693629114372014088) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389599285) (lf 9224173762259030786074) (lf 8389599285) (lf 8389599285))) (node (node (lf 1237015) (lf 6862900447727854010392) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 747686058225090572) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 8707538819708075819020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 882796793812254758) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 8855355975473992138780) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 1062938033081122842) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 6051225688587089690638) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 1126029657402867786) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524455) (lf 9371927869829187059758) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 8657944650) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441399271468) (lf 9224119716864478986262) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113261375897743) (lf 1144046259834699888) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879702697) (lf 9372081009808703979598) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 7305658325498614562824) (lf 14027448465) (lf 14027448465)) (node (lf 139654621708502) (lf 945840591525789722) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 100615985504407) (lf 8043618169236979400728) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 725164211931660302) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 7748371178268217606156) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 1125991174495911974) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431771) (lf 6862963501421172195358) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 141298250924068) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 8707601871202370748430) (lf 778329) (lf 778329)) (lf 3162419))) (node (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 15704998060) (lf 9150566944242804670516) (lf 15704998060) (lf 15704998060)) (node (lf 1486230763086635018) (lf 6051162634893771505672) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8855504637150434525356) (lf 9224263832052555104278) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252850312) (lf 7895918111459421437968) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945179827) (lf 88521021857818) (lf 133602945179827) (lf 133602945179827)) (node (lf 8043744303020015894674) (lf 8707745983091911983112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1702429936633724986) (lf 801730901007810596) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14563877015) (lf 8855148809891132719132) (lf 14563877015) (lf 14563877015)) (node (lf 67623924949019) (lf 88520216395790) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439131) (lf 8707664920497642422284) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 8707809056576439468082) (lf 3293455) (lf 3293455))) (node (node (lf 270367) (lf 7527109338470707314718) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 1157554857747251238) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 801718806379905038) (lf 1810593) (lf 1810593)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p35779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f220ec74b0e921d3457d8ae70a92134439f86070c0630d420e8aaf08ee427c31a8a3505ae0d74354888510dd427e62587d3213d432e0bc8a9903893fc627a8ff105e9432608190c58042003a857c40f080a02ac1564acf82f6040c0b54a738e9e1d2c3a48a73159e2be2854c40f080a0ab45398acaa12342a4213501d824e003a5bec125001d2cae29f86de959f19545274acb8e961d243a78af90c0e1044207840502020ab44978a4f012219545a94a738e9e1d245394abb8e9e1d343234a738ca2195c5264a438e9e1d34303860308ee18fa095c39d050102ce059874d0e922b3c3a58ad1081610140958329219128c620584050651270e2388434925310a446ad0a9042d1f4e3a7874d04c21902095c12b0e92235480a478984c20b4e1618240825702cc86287490e962b443a78acb081e10140958027055a290c32980211655088e3b587888257009c023840b081e02cc3a4812b146209c4862874b15a21d3c56586070bfa104420282ad0202290c494865316a6023407189c316fa074c161827b034a035a095c047016643143a4874b15a21d3c56586070822103c2028027055a040452189290ca62f6c5a98211011a29cc09589c2816702cc0148abb21220b4c55d874d0e9e088a169cabb016600a4841428f85a6194c1d6828f0d5240743e94abb816600a43a4874d159e1d2c56886bf0d7a29cc55d821b025e02c2110c6070822103c036810081671d343a48acf0e962b448658a73044202cc4e1812f0d7a2aea110c61f215d02ce3a490cb14e643143a58ad10e9e2b2c3038411081e086c110826b148604040598928a19b187c3a7874d04ae1902865c7490e962b443a686bf159d432635f8a728447088c32050c7884a2b16854821495331eb444f879690e31d9c438468595321bdc56246818d0a183434050c58c36425a861c01f055902ce0dd82830ca602340598b52a1831d343a486e0903721cc40d4a8f8d6a1b82545c01f001d2996011800e919b1d24545874d151e1d2c54888cd0d7e2994090c121026304c400750bf8ed61f4285ec02f087142ee08490b9804e003a85bc10b001d42d600b8424a14f429c0074a8b8e921d345478a8b0e961af454850b385b2135c354489d913e2272858c01d215a10a2857c74d0e9e1902856c81321571d8410c50a98f82204642588108f3f1dac3cf406780ce003a853c5fd0822101408281d2a14b1ae41cc811106212bb6041847e95831d3c3a68ac10ca22bb2851c4f9107b001c41e88670ead42860f281b2a13f18ac5ff509d8a6e114a84dc113001d42662b984f6a12f1d3c3a5864b0cf542563a485d70c15424e172821b04e1264e84983a50742264a849c98d075a26da840c4e12101412682481c4a123187c114508f8bda2214428508d8bda1cd4454884ca1170fcc3ff88858eca22143755089847a0b22843c209076a0f4420950858c4a08aa841c61f045542062158476a0ff0414007507d96862d14209507b885616c425147fd8ffa0fca83cc0010a46112283bc105036141d620a8436a0e7041409950718d6a0c3a837c8a90f5541b63b58858a0d708f41a850698eca2212824c5ed0f5a227c42741c1a0920702144c3f305121ff442ac89f0fa51da63b488550bd920c642b8830a0cf0fcc39b87fb115322ac454478b91221e2a832c24504e1418e79185751e3941860838328a0bf0f441e98244a0bb13dc82dc1a310761e8e44087a2a0b32f345e58412a0af187421b482190421e2a33fc6490cfd2cf659e8b3b08254156105903f0c06104a829c21b076e0ca2828c649209f186c30c504d876e0b9420941f3840e07ca825c6490c3141263d983f30ed2200a823c417001d411619282530455407e20a901ea087157c81f5041864604ca81fc20b031140f62598f8aa07710540075039840e0f540f948219122208281bc011001d40d627b9033890240c6411883aa05f193430c5025875e4092816c8810ef540ae20c800ea04f193481350298212003a3fac8ab0fe9409e1cb8280889b105c22647378e821cda812c7430b4e0fcc0e287fd2047227c3d6502187e621c44398800a03f144c28147598006068c3d28759104a120a80ec89f10d9406e41d88939102224a80cc2990151405e35a8618a02b041c0074835915620d2229c41708a520fe27b875d907e1b2c3ae887ca0271ad4188485d911e21723c7c8670f1d295e3a7874b0e92298c530865114ad404600f84aa9fdb1acc7f6481590962052807cfe309051d563aa8006a01b3f843d1475b800e1d743ad500b83ae068c06787a10ef322443bc5009805a003a411c88110451f0e00e82188ec31d843e150078c9a40163588618a007202441b4ff98e9e1d2c7fc4fcf800e3f3c10c50018d7e1af47ffc2f71fe213da7fec84b107d3fee433883c9ff30a6c33e4ff788c618fa7fac103001d3fce27c82f91fe320fc42587e69fdf00ac0074fed8e9a1d2420583fd0dbe1b8429c83509fcf04247f34feb8fbe1ee644787b89fd30c7417b4771911e1dc27f3c02f0a2604ea3f2c8670fc93f962408fe3800e208c7f0c8810ea93f7e00e82149fbb3f6421248279096209a7edc48d09013f6640f8809911e20227ebc74d0e9214d436f4fd581de036a7e9c2171fa3001c7e7c7b9111e1d427e6c6df068e14fa7e5c6550cae2bba7e4c62b0c52313a3e3c8910f8d) (ReplayFast.packedGroup 6 0x193c85384ab13aa023c568428986ba093a051c06b08da01be3a7874d21b501b63598fd680d71d3c3a4874b0c0e103c208806b01fe24bc037806d0c3a1d3414486410bea132c348823d0146433c37240a38e921d2c0518aa8851301b4207806b0c3a1d3c3a6840b04e21902037c7490e96181c207841100d603fc49790cd146501b6036860700d61d3c3a6860308ee436c03740a380da01ac017802d00df181c3a587490bfa290c30d84ab15962b42036c74b0e92238420885f507fa01bc0368a2880df1d2c3a48607081e104403580ff125e17d42628adf01862ddc5b784b1170101b615981f880d71d2c3a4874d15f629cc4dc8a7305ae11c426887490e9601ac4978205008e01b442b878701d603b41448877100e1f443ce874d15f6028c51a806f12d2153c0bc4289810e03943a587490e7e181c2fe86a70d522ab432789d11849028e12380870e9e1d343a587490c0e17f42078405049e083c320861b09560ab45688091149d01b63a4874b00d624bc53982d7008e1d3457d87cf146608bc1308a3506ba0932035ca7308e20b5c023874b0e921d3457d88e10822181c207806501fa01b40358087146a25a41ae82030a9e028c55d8ae7083a293c05089d5001e179c0bc83a70f3a2a1c42b82890f9e083c127441d8e921d2c56880e50e9e0a0c32a868108392aee3a4874b11c2180c2fe90290a31028e3a587490e9a2bec2a7808711c2180c2fe80a50146003c52789d50756179c5c98ae68bcf16843b244d1808e1d2c3a4874d15f603942088607081e179c2f284d709a224bc56880fd00da01ac05280a3010e28d44b48a4f13aa0d741d5876485af03943a5874905ae0b6451a806d125d2ab63a587490c0e17d425c8aac9467181c2fa840f07fa28ca539ca730e961d2447090c8955b132c56f4a738e961d24470874f0e9a0084323826114e6003a555c74b0e922aa6470800e950b0d4435a86de94e71d343a4840b07fa041c86783510dc928ce26582c90d231d2c3a48adf01ca298c348874b0e922b7c53180c5170128c642b8786944f0b6426b80e893a71d343a486de93a3124c2558ad093730d741af8a3500de25a24c2c2c301bd23363a7874b119a02ca232c417004a119421a4967820a40223d9c8570f651c3638689d11372065c4c2470d8e1a283c0c78aa8925b105c30c47b7885612aa3b5c76b0f6d1d8e81086a88e1b06440c68a2482bb0dfc7f9413188ca01ca072c7490e9e03944e9874b15f21d3457b86bd0d7e437a072c0e50e961d243a78af90e9a2bdc3038411081e102c20283fd026204fc0ae810120aa24b44b3870d0166023c583805700aa2ab451986bf150a1d8c466c68114e62d4a3b1c40f080a086c31a909705591c363a4874d0e9e2bdc20783fd080a102c098813f02ba41544b3835f0a9e181c20880e5020224b43a58af9075e169c35e8ae50e1a41ec55680570ec505763a4874f008e2c3c572815d12ce1d2c57c85a7075e1c343a68af70a9e2aea3b1c20114611c36098813f0e9e1d242fe85f508220ff40c581f7144e06340c78aab15e216443868763119915262a48abb84020d7c518c1791532070a46fc02f001d23360ae89668ec71d243a783fd0bea04c409f841103ee289c3a58af911be1d3457b86030bfa05140a18ae9119a13ec36d86190d7e1464542862505f628c2098c7630e961d243a78af911be1d3457b86bf150a1af4144813115c91d8e3b180230c0617f45c48abb21ba2e4e084851895771d8c2388aba97131d2c3a4874f15f21d3486c8af6886f189421b4abb8ec609ac55d4b0f8e921d3c3a58af90e9a1af457b4a4d875e1eb62d38b8c8ec7187c3a4874f0c0e103c20880e5020224b45c487630f5a1d2c57c83af0b4e1d3457b8641171a0234526821b161d2e3610081c497131d243a782010e9a2bdc3cb815d12ce153c1af817481cb1d2c3a4874f15f21d3457b80e5161f1afc5424a8f8406169c86a4a618e9a1d241a28a8e81cb009c07287490e9e237c8668289001d1f3643987cc8ecb080c86543ad910e1e62159c02720fd056e3ff83f281cb1d243a780e5004e237c7fa40e5804e1d243a7815b12ce237c072800f0e9e1d242fa841108160ff4082810703ee0d44513814311990a26205840520c1039620783fd01ca0a2416442b18c3a18fa144c76502b60a2400f80ef08da01ca144c7650e9e1d3458782890c3e18fc7fc846317110a263a7874d0c1a192c7fb8b8881cb2e343a4874d0e9e2bdc0ad896706be080c043874b15f21cfc5308ba5056a0acc1588b5d01ca2c3c1078299149a0eb41444b8997362e8430385fd1726128424680b28ecb2e343158b9681cb02d43a4874d0e9e2bdc0ad896706be153c1018087008e03bc0bb892d0f320b2c3b2878301c92c3e5878b8d0e9e1d24207840b04e22e241248a32a1c7080c0bc80ed21c31e644438782a1bf2b940978a84a1b7187c31f415ba1b6056c01390dd8e9e1d2446f800e82bb1d2c3a4874f15f21d3457b86bd0d7e2b940948a8482b71d243a6815d02b61b923f9c88d06661dac3f947eb91561faa86dc40f081610141fe9055003e1d3c3a488df001e1d2c3a4874f15f21d3457b811b21b31af457250d790ae1e7286ac3af0389434e0848500a1a317b43c2c799110e21423b3c7670f092df608c8b7ca19f180c2fa8109020614fa84fc4150c42)) (q (ReplayFast.packedGroup 6 0x19e03381ab16de31245318c0d18a61d343a586070bfa17d42618c450b1615cc519888315aa2b5c1bb9000835708843a687490c0617d446681ab069e184c595422180ce058e627862917e5019e3a687490c0617d411086130dbe1b8429f81630e9a1d3c30686410c7e1854303860300ce003c017847684432a1c54e90cd0bfa17d42c586070356132c5318627080a102c1948c1d18d631845c08bdf0ae612cc18e8a748357298c3a7874d0e92181c30185f5080a0ff416188cd00de09041a7839d04c214fc36f860f0c2e18fc52184c3058609044c280db03563fbc1104a9f86560be254ecfc91539298e3a687490c0617d45314a9d8c4e300a548c64b054209fa3abc757000d2336161824491171d2c3a485c49107220c466888a950f189c63b488b8e961d244454a73803e42da109c31d04251dfe425877e94c71ad47e686e0946b1d2c3a486b91469293e38e86c4912b219c44a4a33949e28cc6274a4f896e12e46224a35872e1c42519c4b318c127562fe85f50b222746089858a938713e4042883c937319440594969810a15e4241490b8dfe406c27c48e1821607940dc48cd8df21bdc02d488b91062b6437a8ad6910b2b0457948838e961d2454d8a9f0de62a72437c74b01662a5c3798a94908728e437a8a4a8fa32d642488c748f3b1e7448080c712151e7606180c513d11e665618abf0ca628f23bdc1d70076033c0038fe10ef51e5602b82d1011a438a3c3c2e701f91e160c181388d830d0418883d502cd1a9e27582ef01fd179e27085ab0c1516ce3a386a682c3082c0b081fa89a313a407e42d78b661ca2166c3af0e4504f6012861d138504de09e8009026d0ac63108438843b00b484141c5840a023c2d281c4831308041d5808d0389049e003900d033501ae1af854f0bda1e140ba405b8e921d2c035896900b61d3457d88e100422df40078a8702361e52035c05b008e1d2c3a4874d15f61cfc101835f0a9e05e43ce885711161baa02dc74b0e921d3457d84110c0e103c02d8101125e08140c4813f024e25a41af854f00d6221c3cc8174824f06243a4874b0e9a2bec4708b7d02062a1c00781270f2906263a4874b0822102c301818912d21d3457d873f0a9e0d7c442806b8e921d2c303840f0822016c080892f0562039426b82d9040a01ac05a873f0bfa1e0c43780eb144e42cc02a864f146a12ac56884d12152087416b405b80d60ac43a587490e9a2bec470873f0822181c30185f508160ff401382b3001e041c0818109031207dc2f389691452080c1af854f00b62abc23b86eb1116215c3ce8175028605145488aeb06a20ade225898480b71d2c3a4874d15f6153c1af820300d602d4072873f08160ff402d86eb146a220c44588ab10ae1f5c3ce817502862a44835835114c608bc16683cd056d1716358871089a31d243a58ad1149e024446642b1805e1d2c3a488e1001e049430e87490e9e1d34205840507fa041c0818105219e274c37286410c261ac4835812a80df0b0c140406b80d601bc092c74f0e9a118c158406f80d61d2c3a484110c0e103c037892f01fe011c236878680df134408481251556141c03785c516c62dac00e874b0e9200840138127025a2c2c59a896913aa015c02a808d0d232b1421341258b8a01bc268810900d61d2c3a4874d15f6238420885f5081e102c20283fd15ce1b0454383290d76140429b81fb16ba28a43e88021024a2c2c4b4805700aa050c5578a351522112c138823d0d211f462688109155513462e28b6b0e961d2430185fd09a22dea2e2c06b0e921d34208860308161714236884303121f440b0815f0dc91f4603585c508da10443a4874b0c0e103c07f892f07fa28a40608a6305921d2c3a48a290b8a01ac303840f082211b407f892f01862b7c225806f0816180c4218189020605bc470840506860ca4543901d0e921d2c3e848438e921d2c303840f082201ac2e2846d01fe24bc231806f0c0617f4205840512d226e42f3851900aa210c51a832914c209c24dcc06b0c0e17d44dc84c9213926e63a4874b0c0e103c208806b0b8a11b407f892f0bea0ff40fd8a2901862b7c225865490871d243a58a870fa31d3457d87958d822b9a2e2c5c50f0f1d343a7806b0c7e1874307874b0e92238422886470f0e14d43a5874911c2102c1fe85e721820084130901506a11e1e3a6874f00d618fc30e874b0e92238422881030a6e43142f345c58e961d24557806b0e9a23843a784110c0e180c2fe840f0816011c07f892f01c6015c4b4818908a218fc29b861d0a322b9c2e28b450a1a2d322e2c1030e961d2447090b880df1d243a5806f11c2028e0168ff480df01bc3a4874b0c0e103c20880a301fe24bc102802d00d610ec47086030bea102c1fe818903f625a4514805700aa2abc51a85c508962b7c34880c316ba050c548901520d517163a587490e9a2bec2a7835f15d605142e281750f2a107645588430a4901be051806b0e961d243a68afb0822180c205806f031225a42a7835f083901be3c3846300dd1e1e2f385370bce195635989d28bcf2c6c3a587490c0617f459384d18a321434573441d81ca1d243a58607081e104405180ff125e135c16c820502f2438c3ce885710ea03943a4874b0c0e103c20880a301fe24bc26b82d9005a01ac39f86a900de118c16bc0870e961d2447086070bfa) (q (ReplayFast.packedGroup 6 0x13da869c4e50f0d433e0828eae8843108422a84512197146c7f550c18c3e09ac2368642a17b13d485ac4550a361142859c257048142a626c84c8a14f121421c5097822a0c42849c01719914196832823e97a311c45e8507b8a6e427422884db20f5420e00b80350ea93f3601c8fcca1031234214507b88a23fe42348582a0db00d4835c7551fc2208c54e506185f2415e3f28756a0a7165c214504d87761cb2824c115061d411630e8463086940a62b18503204b141c5b5cb6b0851144608485110a0540862128a9d953a11fa2c1c57d0b06182a80cc1090a05403601584349ff31adc2824ff781e202a27f6c25f04813fae27a883b106e208c404847f153a10827f0cb6b08493f5e12f833904853f360198dd889bb1374357443188aa10c27e4c48318a740c427b4c4f8fca0be2624c4f5006620f2612c25b048130760198db2955b15d45564c0d88a6114425684551fba11fa22fc45f089d1c56231844e8e271c54309871297e700bc2194ad584922b525e8c0250ffd2ede00a8aa8974b146c5c94ba18f1605625cdcffb09f12e5e35c8b889727118c2284b89882a187430c4b8182f6008403b4b7b9fb211fa5bbc01d002a33725b7c31d05e92dae404800696c70c4c1164b5d81de01d25a2c32b166b091c1214b2b84aa0892593c0330ebd2c3e0ab878f0ead2c2e0bd8070960f00cc3ad4afb8eb62be63f382f4910f18944434af789ca03fa579c32704592bc6380861895d71b0c32f4ae984a20902573c84d0fbd2b9624690b495bf038c04d4ad5802a0852565c32b04892b162418ac18a362aee2568452955f15d42278451095a146c556c48320622162555c4ad1046120a554c0350eb52a7622a84ad089d2a1e01980e300261d543b9809a94ef0c7453ac2f514e33fac10c4a6d901a213c32f4a6380320852521c50d09e9227e0bd8134912318940188438911f04441874887806208b2440c4f5200610a243dc105038e06da43cc417216d21ce248847e90cf0be442fc7e91051216e2b184ad090521662ba84f890af21c44234201840241220e0c20103811e5626a879480d7080c03545498b421522147c743051d214e10090248d830434360478580421e12166c7430599212e10090d4903b0da4826480786c641aa375c7450dd5070e10081c28e6b1d0439a40e7840a039a076c20501d903a610280e88d471d1c35146a98e8e1aa20bcc20302f105d6101817482e7080c0b94177840605da391c7430e451a963a386a48fab201c3ea47b5900e1ed23fcc85710391d463fc87508ebf1fe43af47e98ff21fa23d4c7f90f511e4e3fc87928eef1fe43bb476f8ff21dba3d3c84b0f4d1e4642587908eeb212c3ba482f90e620ba3ecc8730fb118b6443862c9033221c40c47ed910e1fb2424c89f10911fde44f87f690a3219c43d47a590ce1e92427c88110bd1dce440877285b7224416d476d91221db22a8c88f0aa1213644788788c5b216c31645ed90b217b2423c8530bd9200e42885ec9003213c2f647dd909a17b22a8c8470aa10fce40183f28fb720041f942db8fb60b6a3a8c7dd05b5001e3a880068ebf1d7c00347538ea6001a51ac4151fdd07860ff81e081d7081407541e383fe078a0b0c5d502c10b5e3a582d68f0f08343c344d1841a134221bc031086d0ac620a82b0944f08145134a338e8e42ca4f7c415217922ae20c90d29117156c840488386d2424a402c02920311ffe20a90568ff70da482947d7805a4112080c20d020103ee10680fa81ff083407f4435882a10d207ec20d01f9074e10481d283f7081c0fd41f7840e07da357c74f0d5d10ce20a84328873105421c45018832140227fc41909fd10c620a843088a3105c228444f882e113a281c4190a05141620c85048e5b1d2c39641f5840e07d20fcc20703f11cf63a4873c8e571d2c39547298e961ca2393c74b0e4d1a9e10686a6827b105409e47d3849a0fcc3ff87cb910e1f2a32ac3f30bda41b440244cd8ff60fca263c3f3100e2012208c0ef0159058e26685f3098d019e20886070bea102c20283fd00ce106435986550a72058c3268a35111618647f6839b0c3e07dc2618329130a1f4c5cb8c0d176e2f445b781d7063a28cc4f747d38c4e181c2fa806702c61acc32684c3146a3fb41fe86550a721044445839b03ee261420c86190c3617f430e84a1080a102c30f8329183a31845c08bdf18e230e418e8a330fad0886141865a82c722ac62980670caa14e43a687490d661b843a7874b0c0e17d420584050986058c8668a6117a23034110860d0c9619043e98883189608f41948a43063a1c745b78a3314ed0886455816314c230348668bd1188a314c03386b308321d2c30385fd0816101430c83290c361874110831d18961284612848d14e1058e45581628ef702043bd48ab8e9a1d2403386b30dc2195429c874f0c0e17d42618a9d219a2984455860d0c9619043e98883047a290c313840508160ca430385f509861d2c63b8c1d17022f7c638831d14661c7453b4a438832104430385f5081e0ff44c280db03ee04040898fee91572a7453090cd00ce1acc20c86190c36187431385fd0c0e1284202840b06521d2c63b8c1d18c22f7c6388c39063a123438e8a7091071f4c52147d7891a29b2110c61b0e3a312a0d5c8ab0fad019e3a587490bfa17d4033864d0d62222c387839b0b19) (ReplayFast.packedGroup 6 0x49461a860709421d3c3a586030a32143455a8ae315c2123c243821f051e0a645234adb806208a253dc67b18d212346184a5b890612b48a2845294af0cc417a4a3f947e2b6c33d8c5b0e96180c2fe840b080a43340928bd51852295c0368a610d62315c28c8c1118ca0ca438e831d0a1a29ea52bc6070bfa19ec09284a100b61d3c3a6863f0c82318456d8c5b0e9244b437086df047a112c52b869314b52c6e3269128950b1d343a4840b07fa2a143724adb95b62fda56ecaa7031a273a56dc62918c12b4e29b850494df042480f4a538cf6452463a486f8ca62ada3ccc74b01662b0c37a886e8cb71d3c3a58798843f103c205840507fa196c248907d091a196a02dc05b0c6a087a32dc67b186a123c5a943998686059a10fc05b048e196c63083990506087c5ea806708a2146c30e8c291fbe1f043df8ffd0fca294a1ccc0670cb6318430683990c522fda208c01f0821294e0368a4317f528fe6228c608cb72b4c30e860d0c0e17d4033844f0992196c13e82c3147e2fac30385fd0cf61874250848d01661a1c56d4a3f8c3e016c30385fd0cf6187425082470e96180c5ef8c39091a2b6c51f8c6b00da29bc28685191571196e30385f50c3e016c033844f099212b456985fd0cf6187425082470c22183c306874b0e92103c205828314a609c432d8bdf18723f7c24687c10f7a209c427847b0cbe158c38e911c94a719ec202840f055a03bc00f90af001e045c039465b80ce091c130914f0c3e1874207840b080a0ff4529905916360054896840b080a103c1fe9059042a1ef442786070bfa19ec2508a570cb61c7489d8c3c94a7181c2fe867b0c3a12842468a5295b7181c2fe867b0c3a1284308874f0e96274c564812122f1294e059874f225a1a1c5294ad38c3e187402d82470c1a19ec30385f518e22f6c61a8ad305063f7c03387bf089e1f94264862917fe298403788cd00da2fec60c837706564572569c67b18e2181c30685f500ce113c264827d0586457a537c01d0d7e1af44944a3f8e9a1d2c5668653147d274e3a7874d0e962b2456386bf14dd0e66227914f04f903962ba84f680b7274c1cc805b0d0e0e6407280670c1e1d3c3a6874b0e922b748ba86de87330394033839913a6183c3a7874d0c3a191c8be874f0e9a1d2430185fd0dbe01b4225851915b61af4569517d8c0e17f433d84a10ca21a1c05951619046312e042848281cb187407249b9803a1092072c6070bfa19ec250839913a6312c4dc80e498971a4c02d49b98d1a26e2072c69301c90e6633d89d3189619ec30f8bdb0cf6316c307874f0e9a1d2436f86e100da146c1958c69073231d42b984f9106e202430e8647186a115400e870f8a1a109a1ccc67b18d2183c306874b0e921c3c38883990ac60ddc8b0517b8fca0bd289dc7490e961834307871106ee1c3c2b1874d0dbe1b84036851b065630c41cc913aa2f31d3c3a68ac70d7a2ada8bbc1c70161274e30e8c390e9e1d3432384550c3e2f7c00e8c610cf631c42468425101e3fec30789d30a36019c5218c6aa2eb112c32351738cf631c28b8c02722df18447fa516d8f72086280ac027202945ae2bb815ca2d30c4c8b3c027038e041409d4bfb8e9a1d2430786e1065618a45fd861f05ea0c745ec5165909e197232dc6870cb5458e072865100b54576307915d0cf60be43f38ffd0c3a13d42868c34a2c33fcc60c515f8c522ffa8aec74d0e92146c36f500b810200ec805515b80da019a8acca0513ea052c49f4a0f8de6283a8abc0811fc1312e3138c4aa2ab01c431a807298d701b463543998d721d2c3a485fd0bea0e62557c085155d454e14c80290451454619588cca29f181c2fa82c309914536011825500ed431e01190c6a297105c817514998ca123461e51478ed617b28a2c51b09f1450e00e8428a18f0954114467ba25619ea800c01d218d19ee3a7874b0c0e17f4325861b0cfa449433d4a83a00613d253fc74d0e961d2453f8a8120022a0a8a0c01d1fb90e66388870f0732163289fc39b152144f61958b6ea15b42b42124c15803a24a25cdcb9b101d2fee60a8a6117f544ee7f98c08a27302043ad51379ffa204489b44f38a1a13ca89bc50d084e42d4279504f8c96413a89ac64b054209f2899c1150a09296e3438a5aa263188c30c4891890a141c448512f8ae613e2896c6950d160392895c12500cd44a61cd828097d718a45f54adf80f62b7a543c07b150d449e1ca8280a24b0a842515123895a11ea800c6f5200144863dc8a62988b189c622511f84aa090288ec70f18ed446e16c84d7223321d4354511783a60ee409c51158b521642889c0d5221944460188434a21f0b8c357510d87be07e2885c55b0aa61132884c6b70b12441e0898502a20b1154321510381be0364880c2e102012b2e1578acaa1ff12c423f50fd88aa114287dc777105143e62b181bb036d43de24684290902141c2b18502a1eb0cac12150f384ae090a860c61f04d611b48608229089e0ba426e50f1803641aa877c61f0c3143b601d906aa137106484d419d8eae1e940ce50eb876e0b74209504d8e321c442d6904c969b2d345a58412977b2ef45dd8412a1d3143436550e7892212346bb50e5892212346b450cb8a1a1086210880d104611fc25690cb08a5437e17486aea1bb1c842cd8654a1b7208c24050d9820a3a9a86ac5070ac6)))) (q (q (ReplayFast.packedGroup 6 0xe6250cc20704120e540d849e384aa01c24efc20d040e26fa4eac02d0412082c083904093a7263c21449bf8586035a4c7d00309ed259e3158c0a927318a460d4911841a081c06b48d5805e04d2444c2090416041c09a48858d761402437c5d503e91a4600e8690903b0404170827c8fa31b448284799821e14e435985008e9f2154145474d8c6a18623a5c1cf0e93009c099473f8a7a114a398ca9902e91a7e30f82268cf71274806460b84fa0f4c13f4607816202ac17380fe8c0704ec09a836b207d17f601d87790f16033c56081588beb097c19d824280b7016c87545e780b641ea2c1c05b0b05159e02d85e68a8b016c40e441380b6421a205c05b0c15101602d8412852b0a5413e43fd80b609f41208245052a0d8c209430595ba288a147c18f136d087e408887c83c30c4c36541258fd20bda059c01d11aa109a033c2470455016e14781e1024a016c5d48067082e3fd202dc28f00b501b62e383cf2119016e059848500da15140f08067082e28fc02d867b0e9a1d2c2fe85f514a61f4401584390566144c5e2859118de15d444240b3851e01b42a281e10cf61d3c3a686070bfa44ac25080b3158e1a1c63b412b8a1a2202036c06d024b456c147854503c228fc33d874f0e96181c30185fd0bea31bc2c5912b0942146461e8a530a1a2ae455b8ab50ca615d451d821f1789029e4bd8143127101b6033806d014d048635b902e814f019c20b805b200e019c20b80a7027e078463782b300ce105c00781e1147e2f14042857502424514033874d0e9210141fe84530dbe2a143728613060a453c095412180ce28fc0f0883b104612040928a52814f019c20b805b200e029c33d86070bfa129c2b3812103c228fc3e889d508162f14398869f0e6726f450b818d15291cc60f08bc513aa15140338417147e016c20283fd073a04541838c6f0c3215d413b8a3c8d7b044c2c481b28d1f25b44f1819113bd029e14781e1147e016c2fe85f5080a102c5e281d30b221a3c05385670212047c63789ef0aea294c61e850d15691a3e2fe85f5081616440f08bc50d1e159c0f08a3f00b61d2c084811d020e31bc1168c210aea2f8418e8a808d1f1a3c2fe85f5081616440f08bc50a8a28fc32985670212047c63785750d7a291a347c5fd0bea102c2c881e1178a078451f874f0e961a3c57785670d3f15d40848c6e8d1f078451f874f0ace042408e8c6f0aea1afc53e412180ce0494090440f81de01ca090c13f0bea0ff40fb8121081704142b341218c0e17f433d84a1024204fc2fa83fd03ee07842058a530a8a078403384170e96009c4b3821f16b22f841438a40881704fc2fa83fd03ee087c0d2c64d073609fa090c121075e0692090c1210349087e03384170cf6103c202802712ce0ab20d2c13f0bea0ff40fb874b0e921a3c10f81a5034e1c4a10fc40b0ace1a7c2a28a3f0cf61d3c2078405005a009c017821f055a26fc329898e8d3f19ec30385fd094e28d4250468f80ce01b435f86bd00ce04fc2fa83fd03ee102c2b384170cf617f420784050b161a7c3f38731036e04b40138967055a1a3a398c1e106ee0bdc1ca8c208d3f00442a281e1147e2044840802f1879102e09f85f507fa04140fb4121827e17d41fe81f700ce105c207840b080a048482a865b804241fa090c13f0bea0ff40fb81fb016a196c33d86070bfa129c2d381bb0316019c20b8a3f081e10144b381c3055a1ec43b386bd0d7e1a3c0909073004200bc080821f1222274c51b808d144d0486033841702411a3e33d86070bfa129c2a28a3f00b61d3c4f7821f10de28ea32dc13f0bea0ff40fb8067082e0aca2b3d04700cd0a3e358828f00cd151633d806703c231d4358828f80b6452a0f0c0670de217f42fa8ae3147e019c33d81e1051e15cc0368c68851f19ec03381e10816101414790cd17b601b45308c690f323062147c06700b61d3c3a6863f08da1904207840b04e20784033806d051d078630385fd0cf6019c09284a100b61d3c3a6863f08da103c20586410de228fc2fa8a4904e2078410f806d0b1629ec2b982991479078644486070bfa19ec033812509421bc42fa81e115c6196a0f0ca491112181c2fe867b00ce049425080b30e661cc402d874f0e9a18fc51f874b0e7e103c1fe85670af21bcc5648acd0d1e1a7c3468a5515660b2406a844b016a286455e81ff03c215148a34a499112181c2fe867b00ce049425080b30e9e1bc451f85f5219a29fc5e6806d091a162c5ec85730d0e2afa059d163016528f63a7874b15c228f45258651149129fe5a990cd1112181c2fe867b00ce04942508a3f08161014597865b091a01b45308a7b18121e66194831d14fd196e3a780b30cb61e6455f82730d1e29425a9c8890c0e17f433d8067024a12843a78a3f0e9615cc0368a7b01661bcc3438ac8965f17f403386f10bea2b8e036858a95c30a0c3a7874b1f96196a444c6070bfa19ec03381250942016c3a7874d0c7e115432082470de228fc2fa917311122b842468bdf18d6400427785730506162c32d4ae180ce049461c4889947e019c092805b0e9e1d3431f846d0c82091c22a86070bfa19ec2509173219a1d3c3a6874b18722cbc601871d091a005c01b8ae515922b34405876d00be01741af854f09ae0b6437585b310e22222147c20f147e19ec63485730bfa1bc42fa858b00ce) (ReplayFast.packedGroup 6 0x60c03849ed801202aa05dc5ff0bee02ec277858d0b1627961048207073641da4edc28714c5267e10682070c56189c4df8c00932b081c10589898a7a05a24adc95b00f6020459c495b966601f45af494f86ee0bda4a4c329026d25060018bde926b1c7441f491b840e082c0858915869e059a487c6291899241e29183311fe5241630485ff1712186430d84aa91f718ac5fc48f182222862472c53508a5202e626862917dd017e02f8b148edb2ed422c8b10817702ec106820704121db462a8b7300f602045a48bb9100a044c5e981b114320ddc6078027041a082410580a905061eec18990728f77000c3dd47c5841a08241cc47bb94e20bda3b6c0bb041a082403f808501062d7c5998b79022610643b6839900fe020c59986090bfe3fbc250476d810601fc599820d04120a8401380a88e6318a45bf4399804e02aa05dc20d040e03642fb860913be130c20b823d010a02ec1598bad0c522f0205dc07f017508f65fa862918b907064ca8b3e817f0074856404d804e013205cc3ad02b502de1f383e90e622e3202fc629165901761418218809b0834103804d11f608244b987c500ba27dc05b81c113b608f44f280d7166602fc05c802f168600442048403081a0fec0168b3d0412082c3af800710264102026c0b700120834103820b00be050459b816707321f140108b05006601345998905047a035a1ccc0090416081c05b805f02822cdc0b3820d017a01245998b0501ae01e411e80bb967e18a45aa405f816e00bc5a180090022008458288f10f8a017405d822f0eda07043dd83991682017c83047bb87f610342048403005a2cf40108b0500220824105805f176e1d7c3e08813203d1db60108b0511e20174016820d122a246c3b6890f0f760bec5a047bb841a243c204840305e20ca23b6c021160a1f140178b43005a0044104820b062604dc283876d0ede109a3b6c3fb081a10242018b3d041a091c120821104e6241a0e0c20d0416091c02a8079160902de0178b430012083410382090416239449a8941016e1f1402e899f1682256c4a7823d00f22524582804b01760d3c59b81c10a3611445a3852316961acc2808507189e004440784268d2312b406c41c18022017c58740bb8012081c1048377031a06c459c40b78f8a0174105834512b501763e28009040e082c1958167166e02dc12282af166a017205bc207041605340a3894080bb00b402e80211609017e05b89df166501760178b4307f610342048403167a002410582070656059c59b87c5002208243dd876d00be01740a183530382085c4f687c1176e277c59980bb0ef62ce40d883950651070600880090416081c1958167166e2bf41048313074e04dc2838691084e0b44409875f13be2ccc05d877b167207040d88395065e2d023ddc20904161eec405901e8f8b00bc5a18009002210241068207080610341fd820b167e262403c8b05006e00b459e8249120a276c4a4899f0f8a08ec195814302ce2cda3e2c20904161f243e2881120831ee480fc427042e141c1898136933f0834103899e945708341058a2b12b6015448a47098e121cf24cfc2af0182035c59949958c562d1a4c4c409081a00b4010827091e3011c204820d0412103410588f1126a01544c48995133e08f40168270933f082c1048935040e25cc0048167133e050c59b49958412081c4b9820d11e2035c4ca80c1166503f626f80fca01b0da41b08242a00700a4154822c9f970c8c10e4c778aee13e263ac46d089d31c6038807709d21e1a474c8ff028623a2529c03f0966294c3aa4c6f80ee01c42aa84e9081531ae17582df01b531a61af854f02ee43840754c65890e122c4014c618bb607ea62dc57709ed315e2ad855308a10a9e2f785fb09910a8e15182a70809311627a8c3da006109a16bc3bb05ad30e616380d707b6091261ac349048930c629184f49853141c09a4c2189d203fa60dc2550046187c859822b218e306612183d906c2016a608c02318220d941214c1180e213448a64bcd979a302660484b709723db2604cf7b09663dca601c3e30bb607e234fc2bb04e61a7a5ffc27f05020a5c1488bfb858210125e6cdff1bee12c46fc436784ae0d9c121469f84ae09f413f90f30d3e0b041b08bcc97c30a645f04bf78c3e008c1358229053643025f5c61f200d2f8613e827f0c162b3207ec2e101a603f25efc50d13a52f6e1ec83d10501159e2e4856697b3123c2124bd58536188c3414b2f8baa4432566c0290532454c5668b2f04592f361d88404978b15cc7e44ba9855e09f25a9c27f04fa08a41168b2b07622d4a597c3b1165d2d66326839b0e2d2d4e1e98b2f85be1012595c22d06d208a2571c77710c92b86011826704552b3614c802922a60da41164ac98baa07e2254c02304aa12a23b7c76f00b92b1e0e780b0958316c420544a984520edc11544a5895217ec2524abd80462caa55cc5d70e791dbe3b78812956f11642124a818ae62a02524ca4900dd2ad614083b304f92ace130824095330ec409b45678aaa159a542c4b709052a062418a7fa06213e253ec64b0c3129ee14f8a61871609fa52ac80d14a7208c5764a4b85022926120827d07a20d8c51f4a47850209f451fc2e50766101251ec363080928ee12b8644946f2e1c58689e3841a082c4f14399967e0e6459b49e38046278a1ccc2070416)) (q (ReplayFast.packedGroup 6 0x282431b89fc83bf01b4103820902b625c42ce820d11f224cc0fe8769100217b445287cf20461e7c0ef8a090c7218dc4ec89fd06b645ca0efc06d040e08240ad89710b3a083447c89331086100c30485ff0d3a0b64396828f059a194432989ff0d1e077c501824f13d60d5c5479173010e1edc4fe424f840e08244b883af049e021c3d6424f880618242ff840d055a12ac30f821b0856190a0efc207041a23e4104897108061034361884b13d6021c156820f0436276402a835b049d056e20185ff0e5a0834104806d031e23bc8b089b309ae0b6410381df0e1a1d040ad85c11266210c0fe828f0e26166c63986530ca226344d4828922b60d7c2a787210ca90a26106820911de4044598805700aa269c31e898683bf0824036818f0c1210340ef86af1365077e0ad806d031e0a248ad81df00da24cc1068209031e23bc26b85c103fa419a144c20d0412063c47784d705b21d1c2e08933040e07f420185ff04161b54369899d02da26bc0a18353173e151c39690dd051d077e10484030bfe166c39689b682b7082410383cf22e901b61448609081a01b43578aa280db082c144895f00da2a943e582091362083448f8207140e07f420185ff22fa01ae16c854f06be0ebc03581df03b60fcc86b817480d70ebc2d384d705b2153c1af865503b201aa036c7cb0512082c4af82091362083448f8207140e210c0fe84030bfe056c1ad8353145e2a2431c86d515461c3426b872d0c7a2b7454985a70a9a01b23e5c289040e281c10484030bfe1d0c8be415b851246048bf888d0416257c10489b1041a247c1038a07108607f420185ff081a0fcc3fe815b1462288444e87cb152645e451780550e5a2b7431b85a7059a093c551820f09ae194c0768a39010e0ab28bcc289230245fc4469178a303081c5038209079e0f2438686d5151145fe10482891362081c50384030bfe0ebc8bec72d15b945e6105895f041a247c0fe83f3144218f45494a21a1ae15348b9488d841a247c16a82d9145e18e455142899086083410381fd04122514446818d0746240414485df0bd2151c2a6854f143a2844510879b0da61c344579163098e0b5416c89dd0c76287a8b1c20706b618f44ee48af91621cd23cdc20704120f0c1e389fb07031b543864289840e22340c6820d12020e8c4a281fd04120e044ee805505aa0d6c457870d22c2287c3a384d701720f0c4fd86d51442438c1ad82d500aa081c1048403081a021c046868f02f20ab43cd820f0f9a0a2205cc35b017122be4a2835b041a081c0c68901074607f43a083c701710e06103888d031a08344808945108607f410484030bfe458c1c083e906a60d7c4fd8a210c72287c26b86d50e1a1b5c50e85c30e6a22bc3b4872d211d0e06103820907020f1c8bac70d139b2734861c5f707f61cf44f9c6b122bd0e06446818d041a081c4808609081a0e0416c90c2870322340c69163041a081c48083a3128a07f40ad83ad22e628441c0863d14410e06446818d040e2514106890103fa458c1d1815b075a45cc508863b143e13343fa84c7114e100c2ff872d111a0e8c0c68843040e08248478a23059a1afc32989f30d1e1fec1788380a2e7015c0bc5163840e1d1c3a28a1f0c722882861c6af143d273e104820b0a0e04da05cc05505aa02e40bc488d841222344e789cd8bfe100c396488d840e08244be83c5128a0e9486189cd06be153c44651618c121034357488d8e86082410688f503fa1824375888d098e0b4416c899121be272a861c71b128a4584389884318e6082410688f5040e458c4e586510ca61ccc4c890111662015c02a89bb0c7a262a808c20d0c1217fc10590c30c7a11c48088070a1870834201840d041601e4039826b2185458e104820d11ea082c31c8637131601e402a8b30a2c31c6c103820912fa2514421820b0d9a1b5436989a502da050c5d3915f8c9a1c5a421c5f707f61bc439e8842a2bb083410388f905b228228adc2070412282c0c789b4851f081c104828e9267081c104820b1266063c49f514f939a0634510508f831a169c5114945840e08241058945031a24ea833c74506be153c84748438bfe100c378872b041a081c10486090e1a45348a5891f229e419c16882d91086437c5515067841226c42ff84030de21cac55385a7075e081c50385c7079e1d040fe9067040e281c2e3820b12be083448f874103fa0d6c1af8a2f154a18e455184d70c7a16cc54988750a9a1da28a7c20704121c342ff84030de21cac8a6914b0c12103435786871545453610382090df21bd4182514b840e0824379828f851e28328a4c20d0412100c20682ad005602aa8a3cbb9167212445df514585ba0ab289dc44f08a6115428d8c44a25b458441d512b8b9214fa894c20303fe148c0aa511d8b5e074a0b2c1650baa07da875c2e7020143862af8518a19b02043af50af808a1d7a556c085155942b622884db08a5428600081d702a5421e35886490e31416e63b857720b541f6312851313dd2ade00b8ab6a0f700cc25b900e947b20a42414309872a00b41918309061e184c307912704fe08ac16e83d9052e28f283bc7e310760bdc27b905986264156283813aa0830024850501f858a0af4202501b82220c3c1b0831098bb0864627c2f7189b0a0c59ac37704fd10de20a8436961f13dc80d86fc94330b14077840513ef) (q (ReplayFast.packedGroup 6 0x1eb42a7835f10a6076405b406b841a247c1d38a3905a201ac5518743037a082c4af81b503fa460431c8637145e2a4c1ad8a2107e50e9e0de820d123e082c4af8207140e06d403683af060a1d0c2d383a707e20b5416c8a2f154618e433987ad152a153c269808f171a08043d781db075a05d21d3c3af060a083448f8207140e01b42fb860900d62a8c3398a9509a6023c3d8876701d202d406183a68f63083448f806d075e0c140358aa30ce62a540de87b1038901ae2d38743037a083448f820b12be081c50381b500da193c0fe820900d6135c3d69181146621d443b88711462131c4308353145e1a1431e86d515261c342a685c7108d0ebe0de820d123e01b4338867915462a5404785a5075e1ec45c643af841a247c26b82d900da193c2fb86090ece20bc4388a27092a1a9405a84b7074f132454d41bd836a083448f820b12be233c03684030bfe0fbc1d581bd074e0ebc51c8a69154e19c43338aa311a2015402b8a2f15261fec39486b90e992346106891f09ae01b432780ed146244623b1c2d909ae1d8a446c209041a23d44d881b500da0b4416c89910ce2219242bc4d710ae28ca432c2070412272c0c68a1e90c301541ad80ed037a131a3d6c1b50f5a2a92182c1b5040e08241824843878e1cd23d6c2070412453a342c1b5040e082454489f5031e26720dac06d040e08240da87ad16721a1432486b10e2e212c10682090016210a425c6b120a11d7618e875d09e9210e054867901551fd6103820b001205a23d6c6850c1217fc04387ad094610543fa47ad840e08240da8bb90d0a1eb435888428f5b18142ff841508322ec428c848f0f5a2342421c68520a201b23fac6b100da192438b87190ceb192433a8af08f971ac438b47ad8812100c20683fb0a0e14345de86b720311b1e10682091212023c4c84685840e08240da806d0c962f042fb83fb0e7a1a143d686090d8e13223d6c207041206d40368a9116722f0c1068bb90f9612dc3d647cb80da0834104892b15b22a6c4e286f5011a023c56b8a450cf22ac2342c207041206d43428b5f040e08240da806d0c962f04363c06f0c522eb2342c207041206d45e185f707f61cf45e087cb00da2a4459c8409041a100c2ff840d016a0b243638baf0e521a140718b1113c62eac194831d177202d42fb8609096e132453c86f914cd1f2e03687b78c960a023b6c20d040e286c49580c114b11c8601d900e8def1acc29a85048d8f1ad41a2810706211a1634286f70de6248a342c9210df224ba329c0d716bd0786106820b04d601c20e1c20d041611c4039404d97621814304876d08ee01320adc26b045101b60ad81e1040e08240da806d0b7a083420185ff050602bc59c81c3011a26f44d486530de21bdc39589c08ca7081c10481b500da0a0c5e1864d04fd070e1038209036a01b40f0820d0b7a247449281c3041a100c2ff86f10dee1cac49341c3840e08240da806d0ca6100c2ff86c682b707843298207041206d40368bbf177216f40ad820d0d0a2eac4028b3900fe1c845e1915f0e36197c4318827090211fc3db88f3123a16741e281c28f6f12b4106820701861eb606c8b5e8e43081c10481b500da07842de85f7080617fc1fd86f10e561c8439e85498a922b0c37c8ad08e431bc42fb83fb152e1cf42a446c797861cb48af41c38746070c1c187f50f551a160f08653040e08240da806d177e16f40ad8aff041a07f420185ff0416083c396915f17861c7432f8a971382249c4b28a4110c621941e283a3229220443b08bb113723f7c2a680b88a931a1437986f51529129e2fb83fb0e79078610486090bfe129c250802b041a02a41418207036a01b45df88050ca616f4201820b0e5a457c5e1871d0cbe2194430876110a2152444481070a0e078409945499756102410682090806082c5d78329063a266c535895912260e8c10986cb0d8e01542a4469d94fe1202346c28304fd194e1038209036a01b45dc8bc10c1210343578bbf0bee102420185ff07f61ac4359872b17861cf45de871d0ae62bbc3438af482b717fc201872d02b516f65dc8bbf041a08242429147091a02bc40291491761056e4f9815a8b670d7c2a7908a82b701b41038209036a17dc1fd8bc302b6152e39e81df83be1bdc37a8a2483bf283c503415b840e08240da806d178617fc201872b0bee0fec5118a0d0df21cf4514406d83be0824036815b032e0834103819111d645844bf84d70e8e082c4988843080618242ff872d1306166c4e6870d0e260f1c639865112ea12ac2a5854d12f225cc21584a0895707f4846435791521cd2144c209040e082c49885470a9e25ec369898083bf01b40ad81970412081c0c885bb0ade15b42de897b051225da0adc20d040e1824206815b11f2077c26b86af1411077e036893303be456c103820902b625c42ce81fd06ae419a1e7c79f02f10d5e036820702b616ec2b7856d0b7a281450082898bee1824261853518a9077e1e7820702b601b4104828906ae077c2dd85bf140a1b4c38643cf840e056c20185ff0e861cb45064357840e056c104806d1266152c2a3854d140628144fe86d30e1a0d5c31b915d040e2824144820d11f217dc304863d13b201540768a3110ea16cc3468a010896130a1abc207041a23e410489710c1217fc043808f0f6e27fa144c207041a23e4127c4d709aa) (ReplayFast.packedGroup 6 0x1e44b98b2d0a9a135414487cf049a0bfc0758783075a05e217fc22f040e082420683fb016a0ad4164896e85130824106820711d6135410589310a9a17dc3048a310ff203ac22d80b5087612e42658976837f081c1058209036a01ac0cb8931041a23ac02a806d0c9e28cc4358875115206fc144870d0df2210a0dfd0d706b605e2074c1b500d60624036864f01d218f40df820d040e07f4104893311de25c44d989a7032a17043a382d909ae28cc2a6805710ea28c43fc876901d603b422e85990b2e02f4165c01b16d506fe03581b500da193c106820703fa08241058199032e23ac498897f12e61d1c16c84d71466153402b887510e228c43fc80eb01da116c22e803f00361d7c40981bd108e166482941bd80d606d410382090b7e16ec38686d312f50626103820922b6065c4c040e9841203a431c89b481d301ac0da82070412065c31c898080d706d4106820900d626c447a818905aa0b644c58865037a01b40358189036a08244d8820d11ea0b6443281bf111a0c1416889910cda198c16a898b0596265c1f8820712fa082c49d88b707f6153c0748177027e050c4d288070d7e266417f861881d301ac0c4888d060a082410688f505a2264403681b513620b644328673137a168c1f7864f0f2e2274074872286af075c0ee90d102ed06fe104820d11ea0b544c5820b1276015c31d89ba8313081c104806b12fa083447a8189016a030c4e2818d8bee18242644189837e100c2ff81890de21ca20c4c20b041201ac49d81bf041a23d40c480551316015c4dd88b700da063432483570e021d321abd08700d9063620185ff0e510626104820d00d623d40c680eb0f0222a451889b1040e25f41e2820b127606d40c487ad18d2050c0a281db134a272439a86dd0e1906260df820900d626c4103897d078a22dc03681fd06ae0df41f983a11322199c33b81890d9a18621bec20900d626c445b81b500da081c3a387411606219438686490e0219ac30c435784160824035893b06a6269436a8188837f0634104806b136206d4103897d03260f1410688f5060a06fc2ee85a30b3e1ccc4e380e921861c34389837d074603ac1ab87808747082c104893b041a23d402b804f009226ec7f0842b18750df6104806b040e25f410688f50182265c05a81b521861c340df80e90bba26c418283a50e860f14105893b03fa10341fd87351162131c1ad8353131642244d241bf860a06fc074c6f10bee0fec1038209036a0c1403580e9136106fe104806b13620e943a1820712fa0f14105893b036a01b432781fd0e46226c45388a9098e0d4c1af89a50f5a1b5438685c70e690636104806b1362081c4be83c5041624ec10688f5036a01b432781fd0bd6179426984d70e662194339866f060a264c0c68723114e131c1ad835f131606f631c87ac831b06d42fb820704120fec37880e98dea02e639e870c80d706d4036864f040e01ac4a2818d037e0e9c05c83e906fa1e6c3d6854f01d20c1484782cd11420eb40bc81b500d60634103820d120225140df83a701720fa4036864f06fa03a48478305059a22945108a11114621c402a89dd0c7628cc43240e9836a01ac4a2818d037e0e9c05c879b0f5a153c1038209078e1c341068901074601b432785f703fa18241d7886509ae12ec3478679142e023c2d2854710ea28c4418876901d2125425a80b50379151e10682071202135c35444bb89ae0234145885510da1aa21d7c207117617dc1fd866b200e1cf21d3c20d040e06d4035818d120201b410487470e862194511866f0ce2285c057808f15f906fe1068207036a01ac0c6890100da17dc10483fb05a20b6434788650cc619c40df81c58f961cf20dfc20d040e06d4035818d12020b64432806d04120b443478673142e19c484783050746193c0ef82cd114a1ecc0e240b9840e06d4035818d074625140fe8209080617fc05c85df0a8e153c2a68a1d0f5a284436991630e1a131c45786f10e52453205cc207036a01ac0c6894500da193c10480b906a60d7c4fd87ad0daa1c340c48305211e4534166889b11521cd42e186d71439062603684030bfe05d684387288173083410381b500d6063448083a3128a01b432781fd04121f6c3fe83f310e228840c480b902ea06fc32a908f0b4a1ccc337876310c906fe0da806b031a081c4ee8a1100da193c0df86a50c7621920dfc0b5040e06d4035818d0bee182425d81bd8992286a0bac1fd00d60e8c3fe8189098e229c3ed8767041a081c0da818d120201b432785f704120fec0ba80e90bba0234047868f0e6619e418287230de2152a0c4c20d040e06d4035818d12020e8c036864f0412134c26b873310ca19cc347808d0e9d05d63ed86550ece06fc07440b790961cf2035c20b12be233c03684030bfe01ac5538729016e0d4c1af86850fa21eb205bc20d123e0e9c51c82d1037a082c4af81b503fa02dc2f485e30a9e06243d687b323020fca05bc06d080617fc0358aa70e521924106891f074e28e404682d10416257c46781b50c0a081c1048795152602dc2f285a50b42438c3998aa100aa10ac51785190d6e1d3205bc20d123e082c4af83a714721e54549808d05a206f41038a07036a07f40c487650f5e1ecc02a83ad145e05d431e81d90f5a1d141f9406b841a247c1d38a39011a0b44105895f040e281c0da85a700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15221afc25518210d6e13c869e86af0f4c566430994960912182c04322510bfe088830885b3004c56f42d185820902166d0eb10390a3e15d8ae88517007c20742518d7644ca127c02722ed09360878ad283fb193453d41df8c3e28ea0ecc3d9100d03a608680e8816f188c05b406d87ae01b20b2c3db02c907163119002837f0f8c63041bd93c6306a0dac6210cf5064608a8884831f1aec84b418d8c4a44420c4c6bb209105de121824504a609445fd41758c9a29820b9c385203d03b62ca85ef0b2503ae1a7824481d31ad41a3830c817316b439440b780520aa4114406d8e16173439e406b8e5a414439440498bee081c10483fb00da06d405c870d00921cf432487ca8093081c10481b501721c340358049032e064403680e9016e15bc10688eb1166129c32487010cea18644ba86770d1e02bc0488b4881d31bc425340b7840e08240da80b90e1a03a403580490322082c0cb89310a9e0834475874500da193c2fb81fd07f603ac1f38175016e260c39188a50ed2134c26b897512fe19840e240b780da03a43a281b500d601240c88197040e082c10489310a9e03ac1f380b90e1a05d40b987d507d60834475864f03fa02dc423887101da25d40bb868f0ce228cc4bf417781220a2a076c64f040e082433780ed12fd05d610382091166100c2ff859b0b32260c4ba86750e5103b6104820d040e28cc47540eb840e08240da80b90e1a03a403580490322082c0cb89310a9e22cc3a2806d0bee0fec07580ed0d1e0e840b9859b0b32260c4ba86750e7905ce453864f040e07f410485ed0e4602dc4c140ed8412083410388eb03fa03b42f684d309ae25d4339897e81db081c104817281d703a40da806b00920644103820b0412065c498835f041a23ac3a2806d03fa03b434780eb02e7166c2cc89830cf225d2075c1b50412081c0358049032e07f4074874503220834475820b12620d7c076868f01721c34459806d0bee0fec07589830cce19dc578873c81db0e8416884c681d703a40da806b00920644103820b0412065c498835f0a9e0834475874500da193c0fe83a50e46131c45282d905a21da44bf868f09a619cc4ba40b981d206d403580490322081c1058209032e24c41af854f041a23ac3a2806d0c9e07f437c85bf078e02e44c1859b074a1c8c45288a70ed2131c26984d705a225d44bf86730d1d02e602483c700d603a40da8191040e082c104819712620d7c10688eb0e8a01b432781fd017216644ba866f0cf225fc34783a10ec502e603681b500d601240c88197016e0f1c2df86f901d2081c10582091262153c3a284aa816f0824106820711d6134c26b89750cde25fa024c20d041201ac0da80b7031e23bc0ca893300da100c2ff80ed0b3616642cb8565051e26a44d687290cca02e402a8049130d02e603681b500d602dc0c78209041a23bc05c89b30c9e03ac05a80c3031a26aa024c209135222d410688ef00ae013c02489a71fc21d3421586b7185903ae106820911de135c16c80eb1462446a076c20d041201ac0da80b7031e23bc05c89b30b8203a4499854f0e8a01b432781fd10ad02e6104806b036a02dc0c785c101d224cc2a7874500da07f40ba80b9130e05cc2f6879f041a0824477893306be153c0bc805701d905ce03581b5016e063c10480b9130e083447784d501db18ec4d340b980da06d4035818f02ea083410488ef0b8203a4499835f0a9e1d142fb820703fa0fec0b984d3135219bc14780ed0de21bcc05c40ed831e082410688ef03fa24cc2e0817502e6134c4d4866f051e19cc4c9805505aa193c076872303b222841d6817682eb08242cd8599051e19bc4d4417380aa0b541ab85ed044603aa076c20d041223bc32781fd0bca134c4d486730cde264c14784c7114e1c8a05bc0e9036a01ac499835f0a9e01b41068207041223e44b8859d01da276402a80b702e6134c26b89ff141219cc34783ab011a1d92076c06b040e08244b8859d041a23e407481b512660d7c2a7874500da193c0fe80b70e1a16fc0b680ed13f905ce0da806b040e082438681730b7e25c42ce80e91266153c3a2806d0c9e07f420185ff0ed222941668175051d05ce20185ff0de21ca48a540ed840e083447c81fd0c7603b20b6c05709aa0f3c2f640b7840e22e405b806c81db215c50440b78bee0fec05b40e980d606d4036864f041a081c0fe8209041603a40c7859d032223e449f8a0b01da18f431c89fd049e28242a68747146621d4510876906a616fc1c0868481db01ac0da80e9031e081c0c889d9036a01ac07481910416081c0c7893f041a23e402a82d5141622e4036864f0412093c0b980ed010e0234047868f13fe19e43348905051e1b3436886cf0d62077c8ac816d174d05ce103820d11f2093c105893f00aa0b541ad878314620eb443a86a9141218dc0df89fc81d301ac0da806d0c9e0834104818901d206f449988ef02e6093426b84d5136618dc4d3424d841a0824477898700aa0b5412680ea82e7083410488ef130e01541ad820712e2193c05a81d7018626ac17f89b3146621d486b817285ff17dc1068609041618dc03c84cb161a0a2629e8450849b083410488ef130e015416a835b0f0628c41d688750d5226cc31b89a7037f15340bc41bd80d606d410682070412082c0cb88eb126206f44b5835b05aa01540df897f0c6e) (ReplayFast.packedGroup 6 0xba417780ac87e7183c306838d06220f6414040bf823a041c004831307e61144856854908aa181c2f284850652101c1fe8283017e165a1f9c11d020e040c08c80090626183428d8597003a0fcc10c82170506091c13e80a9100e0b841fe43f38f7e0fcc3f287690a1a37b425a8db887fb02a457b80b087e71f043df88111ffa1f948a184f507e60ff425a8dec900f002423680768ff30ca41dc8134881f103c10147db86d6156481f47d18412083405447b18376068239ac7e71fd11a161d8818e8bcb0ee41db87350bc9103e265840e8bcb10041dc83b701fe02a2215c0430eb5103e215861b062618342f28dd91c22383c709801d2102204c407876110a2086436582830e3a385c0d2827f1b8e0ddc1cb840f0d09179618985e522e21ec23e7c25b08091ec633986270f6236f23e5c345047d1ef62b989348f63189c00e8c3108b620dc3e0887d1012086436591430cae389a3d7c107201a0ca23d6c71d0df91e7e10c84d78cbe213c3de44bb8fd212ea24fc3d900b50f9e242811d0161080e1f382030c36135a24cc49901f202b20e8c027093e0744058479b9576312a26bc6112176135a3c1c6271b9d16962fa903e89af169421587830a0e459c00e850d1b96135c70c8085091a41ac01a8c9f0a9231d43b3853b09911e5e01381cf053a02a23cac4591fc11e06414843d08fd10ae3c0862708551e0e2868e208f03143470847698a1a37ea3b3c01f04c203e423980748ecb18043a7c4a10c0d1a3e30685f50d1e1d3c305476387c21b823a7c283053a0a4c53a840506561d1e16082448e6b02c427280a88e670f44202471384c2090a386c60f0e1911ae23584508e1b149c62b85008e172ae43704701880a0cec37cc25d04851bce2e781f48dab1b544f8814312ad1b560a7814b12791b4e1ef81fa8d9b082c10481328557112c15586cc8da30b8407f46cd8896137432342038996080a354c61121711a9610b917b0f7d1a3e1e7840505763092342cdf70c73189c6ff42e387c21cf2155c2e30c8d0a9615582a5080917b608a85ec84070f9c101861b0d1e18e470c8e210d0a37ec32ac31d0ca91a7e3b087e90749195600e9081091a204c32a89288d1f18e4308861b05661a143478813101e1fa47fd84f709ea146c228863504860cac5b78df90aea370a347c01d2286109c1fe845508a2113c28d84ad0cc2386c5568dcc8d0b183c31b467b83a2146233cc31d074919de12186330dc519d64c784268cab1fa432a420384063844339c6271c4519be57386ca84070f9c31c801d0c1e186c1018e0f1c264204409880f0fd23fec33746718aea1202337c4f70ac615d46e38637020a071c0db8df70cdb0ddc7f442038c1e18dc30882030cd7040c85c466988b6199e3e086658fce0e9632a82168407186c00e8203074a0c7422d87e710fa0bd4364832b0dd2183c37186e10aa6199a1d2c3fd1b62198c8a142038c3600748b3845b0f821f9c43e8665063a3fa410b82190d9243a417a83a5059e1ba43a2832b0786080c4aa860f0dc61b842ac86678ba614fa332c01d1bf20ff46d88dc300861352331c80f1ff630c2330c31d003a13d43ae88370f72202410c86572285116e4088ffd08b5195612390f505e918e66ed8ddd0c220acc6df8575010a13dc41d88230902123430d8dde8c6f041c2f6c345061917a613080768bcb189c6f045c38c621b8a2cec8411026116e27a843f084d0f9e1f385c30b3a141c307845a8bbf177c6f845c3885614343148dec8b4b14346ee44cb8c2242ea215c50d1c450f9e1f384cb0b2e1674314861b1bd62d9400e8def091a420440688131046170c29a8daf085616946e043e78b3a132c2cb8df11c3a186c5bf801d1c4e123484083e7101a204c6de88230a6a01042cf842b1b9d16762ce86290bbf189c6f4459d8bd237c22cbc59d1ba5132e2cb859d0bca177c31484cb1b7a0f9e1f3831d01d237fa265c629099638722f5c3971521132e2658dff00820074307861b1c4e123426a84a71b9d17a63158e148a5f11a4297845087cf14f4144854908aa0f9c65145e58c52388a2f1c39720e1157e28c855f0265177e31585dd8c5238522cec6291bc1165e6e98df10c4e37a42ce85968b8737c43138de9003a183c29e873f01d20a246f2845509b60c7421384c9101e175c42886df0dd21b222e0c027208d16fe2cf884110b116ce0c180768b4b02142cf847f006a12b463a8c948b3f02143af459d8a3600743088deb1bda114c22884ad08aa109c4068823056637042cdc5751895165e6f58ded09ea007441b88092102186c6f7452b8a5614022cac3970311164e3088a8a8adf0a0c5d4454f895a31d22a5c5a90815134e40984d28a9311b422845478a6a140226bd1711b7113562ba80851fc9134e87e84268997007402084b50fce20447fe875b228611e623c84f6897708cc17a44b5863a295a255c83d18b5129e1ca888e88b714d4455442b8c1e044c28085050b52158c2c2847b095a113488584670815103e2ba8ffe87fb37e42468dfc87e736dc2468dba87e3415c7f443ef8a360cac37486e287d712148a143e985f21bfc195872f0dcd0f9e12480b2879f0a740ba43c78b1e01221e2c31d075f0dfc2bb8ffe875704cc821813a874f06ec14180b0874720f427b43a18c960ff2101c2030b650e060418a5283c3008c0f0437d86ee)) (q (ReplayFast.packedGroup 6 0x381243bc97305f1211e54186211491206e29188588ad704240828eaa8867103c31584330ad604244fd456b881e10cc2b58a7b0c9e083c49a89ab0efe209c40d810910ed206e04280430c1a002425981d708fe032c067848501c20abc13e8281156a091412082e5055a0d8c20980aa8ad71874244c10502123b12219ca7b081e148c21988591ffa26ac30e891e886718ac2078433020a187475244338a4629ec207893513563ff43138c3109f2141c28585090ad610cc30e8e0a88671e441828827102a002404184b308562edc83c847f08aa1214244843308ba206c42381051765200e62f880293570c7430687c10fce26ac7f44a83820a3b0a53dc61d14f529fe0b888ae94f7103c53cc6271f2d29ae259877a8de71bcc81c81bf0e3129a60848f9294cf12cc5564a398c3e186c51c4a618c3e116a52cc1030c3e391a52bc1050c3e3a62522c61b148927f608489fc94a704240818e80943b041450e4a4b820a040c71b4a49820a3b5a22dc10902063922207c61b08b6007420789ae948b04240818e88948304247db4a3b82123c7a4d7c627135d28e60818e4a946704240828edc945f041474e49c59ffa199a4c1c61b0c3e3c6222dc40f08b6260c08481050206186c76e8e890c3e021478f842b11a1260e084861b1f6d116e207845b0a1a04140818983145e0e8c01f8045138928be30d8e3a93071434021883d18620e8c0418ffd11a218ac30f89b0927b040c72349219e9e24d470d445b8c3e040c286845b18623ff4468861b1e31116e30d8e82881f187c22d801d081e12344c189211446042449e4a23810a15d48198922924312342598aed0c4e20947fd892112471434072445b8c3e260c207848d08b604240818923010a123450684d5127b18ac505445b807e4334259882915d9103e4c1845b0c3e0074001800114522894081850d1c8e30c42918839145e10ec49a840f1e3612e449e497d8c4e367222dc61f08b624d44be86271e3525f64c18a2311a225f40848e1888b7116c517c62b1dd9116e468845b021218ac7a64a29803a006c6ae4a278eea1f02512c1091e2d286e49a8f4c9307187c50d8983020a3a646a0848d00fe006c51287819fc21d7c3c04a25807e01144d84983943604145118109003a27f44c18d4c9447007422d88d09443020c5064a1b9436041450fc6271d3d286e0828a1b003a234422d8a1d010618ac4ec4a1d82123b5222dc01d08b5286e0828a1b007e011402180bf003a234449a88111d5238bc840810f0a1a3aaa50dc01d14231d6c46849239246283e28689b4941b00743af88131052123423f843d1371248e021892294173bbc49a8ddc9413186c6d04a05820e3cba4e2c61b1389280e08181071ccd2806500810b021a3ae2500ce390222399a4ffc287215527f608281031c7127ee30e8f3a924700fc6dc8935124527d67aa89351c4127ce2ec81f693e30a1c7e749eb8c3a36224eec107020a3ae24c1c8d1003a10ac03e807b020a372c49a898293b304240828dcb126a3aaa4e6c6271ed1272e0828eb2939301ec6df49c78a1a30c24e2cdbb126a396a4dec9bd021a04446d589351c5d26f64de810b13833a8c49a8dc2937b394449a8db09377124c03e8b6a936f01f43af49b5888e110462249b3877a09fa268c07109a201da4d8ce91126a36fa4d7c61f1e4926b63138d8c93570bd41bb832b04fe090c14189a9848e084a4d3c61b1ae1269618e8666933b01f43ad445b8a1a116a4cdc07b1fc126663bc80ca932704244c949978c363d9a4c9c1071ec926460d1898d8f4e1f9a4c5c0e10151099e256877a844b189c763411d80120a643e8828f04ce0ff408e81cf044a094c202426784ce2af41938404930f189c76f48d1863a23424c1c62b1d5526063138f8092ff18ac7784923808a248a468c7c10fce23424bec03f227125e63158e5292ef0cc417c497397421f824b8c0e1019525be1bf905a927b075c49e496b807e43324b2c0ef0151099e1338959864a08924abc75f1082143427b495584c223ca4a2c17102ad24fe5419142927b1de43c580cf1596056249dc105020638ea49ac9df126124ce0818e5a92631834497c2c314922332495c1031cd124a63b087e911a1249e16180ea924b040c654492380863962490c1091e41247e31586271e7d24760818e4c9227189c30e8f088cc3143433046758a1a19d2484c07300e211541239000920b20e47f9878b11f3064c0ac48f591661eb2479c34f048523463068c5c822f002407c88d1022e02aa477c6271c15234600480f909b601ca45cc26121e922de78986291dd522d605f8e0691671fa444c48af80124552455c0430a4616fa331c4590a1a198c21348a9872e09fa453c50d074715d404283a2914b02142ba859f1479228e2918aac914317bc2fd84c291374594406488f8c4e3e72446c6271f8d22161a288cc90ef1874703483d808620f46184871a1b62032436c0411b6917962f785f90a7d080e149827e817f080c20785e5017d21ae2e5911490cb2aac22946a99022209c54e89b8855731d4130824104861b5c15545e58d52002430887af16fa1794130880690c320447fe8857a17a109a42ac60d0f5e0edc421c3b104fd02fe101840f0c3602fa265c1c7026902fe26580be905f146c2a4481d891a41aa3b4c50d1c3102fe05f86a885df17ec2d8860685d3) (q (ReplayFast.packedGroup 6 0x28463b087e90cf127d630d8d928d1f00741338b450d1e010450880850c522c0a347c10904ce1a3c00e8b4515ce27d25bdc48f0d512d163478b4493eb186c4fa4b4584ce186c5194a1b820a372a347c01d04ce1a3c0208a110c52286c0428b0382123ee250dc68f0c52099c4ecc109116b041476f468f803a234434789d915ce0424107826708362c0c03e8085143622d46994b038c9e099c5db8b0315ee3d32581c9350556327a573c03b010228424ecc26713b2099c3478ae714391a3e581801d04ce05e45a2822f0082284408286290d1e02147d34b4596f624d45a24b7b82f204247a24b4582f204247084b03807600741338a11010205e408281091d992bfe0778fd501ae13040fb4afd96f626e257bc48d0d5126c61218241065626c257ac08510392bc626084bf08152bbe29d84c108a52ba625b8fac95cf0074568c48d14ad099e30d8266957711545574991820a3a42494c99105f111e600188111ffa11e4214487190e210a2133c61f15a224a400b801d1576099c5178a6919a92b46494801d04ce05e430f8f109253187c568850d227612b45248107020a2aec13389290aea44b449149299d3a24a475d4adf8aea2b7a571c575010a1d7c56fc84110521e6e42c851b0f352b460828ad11576099c0bc8e131d9e14341d18041126a3d1a56ec6291dc12b667c286291e612b465688abb010600ec56bc75f15a714345244ad184ce05e455d8083007618343aa87a3020a3b3c2ba81d703460ddc1408fb1055e2b3625b877a9577099c55d801d13051c0615d87009577099c4c18abb020e186c1338f790a1a29243b087e9063a12d410b82f5168a3d3a565c50d149224a618e892893ef002412e89f69587082c20182090812252255ec3311e8d2aee13381791563186c7d24aab80fa34c2552c6291db11c061608700954700d46494a9d95c60272549c49300f62daa4e0c04116d5226e44d842893170efc38842678c3e099a490c1bb1315045e26c8116910304140838eb484cf099c440848d020e04145498921003a2702490c9211d25270652b8a23138218a475e4a9382f2288c75a42ab85561522440c267020e2a8c083826715262204249850d149210cc5008a9d017e34aa440c267020e2204551c01d1df12206083826715261434440851b08a211542198a951bf22a7649a8a979e5a18a47bd4a958076455a549c26702f2041c7b64a8f8c523dca544c6291e55099e30f82669507068c0a782f894f71e940d149b1855e17f2133c267091a29ec2868a231362000c00e80171fd6146c2a48a7f820a32e24d8c267091a29ec511850d14ae420440888d1020a28844d84a7b84ce12340bc8a7b003a288c51e4a7b84ce12340bc850d1446420451e881111a129a62368aae94af020c8764a3d820a3a5a133c61f04cd28360eb905c8d1f05e476886291d4d099e506868f17a605e4786850d0c1a3c6c3148eed126a0c246ed82af0076075c0408a3d19a2005c133913a823b0b0408e4a499082204c42b4a3d8a9231d428d84ad09ea20e43bc878b019605540708a7e8d1f14340bc801d0cc20c7428d83af11a220448a18427092611542288c411b1e3ea4494868f10fe3d0c87483310cae29da506ca0d14ad28863148e9e941b14340bc801d0cc2146c4688811084e11542288a03820a3b2a500c03b219927ee0828e98937b0f7455c446988d226be296845093570a1c543446b8a5a11aa0bcc61f02f1265e08389aa8f23041c3c84671810a15d47ed440f810a19c20bcc179081e186c4d74179881e265c08381791257186c4954997820e265c20781790c3626ae0848f7e932f26ac2078107008605e430e8997003a14341d1804302f200744e388410c561d7c0418105138126ae0bc840f020e186c7bc440f820e103a4bcc4b91e35103e207817912f2042477d4979881e05e477c892112e7041474949218c3a3bd4489c48d1445103e30e840e908f0214259896b147920b60818e64903304140818e308eff0f540fb46f38c1e1834379440f82f21dfc2078815820e040c730440f881e123440a8a2302f2200a40ac179102a2804089810f022a38c240ac01d02f2143431589b5144226f2401c10914051e460848f768eff103c3bf810702f21e440848f648f2305e429181051d662ab42588f688eff103c3bf8043010a28323bfc01d081e123409581790a1504ae291812a8a1704244ee4433820e041475b440f820e189c7bd8179886618940bc840f122510ce0bc840f0c4e187c7844179886605e4207861d0a13040c0848e72895f040c0848e588867187421944978966120a22ec103020a38ba219c43302f2103c0818978886726ac4138ffd086605e4207845d0aea021442c8443090510ce0bc840f020a10ca22ec1031ce110ce0818e3282f305e4219840f0c3a186c0848f9a8857041475243ad820a3ab20bcc1790866103c315861b0c3a3cf20bcc52302f210cc20789ab1ffa189c618881b0a1614241d68935020a373a1d6c827102a010c04184b3176e10ac224847f0032133c24b845d103220b2179cb4505e505e6219840f02f229043108a6882f3103c21981790c563d3c3108f3882f3148c2078433108e010c4d5877f0f223ff41828c3109f2142c284856d124202040eb8bb702b20554195832d02f209141d682af019e12bc25c8802924324d411789210c42) (ReplayFast.packedGroup 6 0x2460c90b304ae18242fb89df221e090c32084c90dae114a41fc103210d0ade45a883f02ba0adc22e88b5107e057448982b7132200241338c1902062e624c8c2b7187122c618983ae85fb041475142b7856e0bf408284ef04ce002460c90b304ae17fc2fb82290b1a09cc02442fd891a244c286800d04ce1084001842922762034256882308f615cc08290071d610ade13382b705fa002413388b104ce0024277818b218203b460c897387f6100c492c39d009122c660c810517710df64f19010856f14340838f2d020a3aa4133800d0012401c7a983af062604641168fb7053226ec6b641ad810601fc694415d82ba24f453088b50ce22abc40f845510122b94492415d82ba20fc45a864f04ce002420d89fb132212340d684eb054e020c01d906b002e29fa153c1051b7d06b64b989fb09de002449782c305a623344ef864d06560d8c84685731fe60ddc13d84eb04b62bbc1a5873d080a0a741df84a506fa03b40d6858b137e17ec080415d820e22d4277818b218203b40ae864f08360adc24685750ce2394441287e51ff6216428d8453215a422415384c90942176450b81d7029e378c3b5c37f05f10ade8298f1d1bb60dfc2bb808103ae068c82d87a30a36420c888845082bb041c45a876b0c9a20fc15b801711620b4c466832b21fa15dc0ae9111091a19c44128ffb10b2146c844837f1fe544462368cd0a1fb098466c48b19dda29a466442b7831622c416188cd056e114c0b280de856f22d43b5864d107e0adc466832b02ba184c260844b21c72334169834b0e7a18f436f415d8aee1144557851b02ba414a458c83f116a3bb47288aaf125633242258c74856f062c7798f1d119a2abc4958165056d1dae41f88b5125e244c77641e38e6e078c3b588b0a1b7040c86d50dd9b7a042c6e7483f820620fa843c105194d20fe41f90870c52436e0828e3ca10f20fc45a89130c52400e0818e84905b041c4164cc78232331a41fd087116a20fc8658629218204142468ee50ae6046466289412005435e08381051d7d3b6e0828edaa1a3041465f40678626019c11d50cb8c52430e0828ed896c740bc7be483fa10e22d486089130c520104133850d137600247e08d9d0aee1c7414c8b63107d430613390bd801a401a4ddc01b137542ae14c822ca12f040c7275087916a421c49e848d14c202145579003124b11b449250878c52421c845508f8106432a7f9c2f91fe61f9c28d88272246114a846c1051d41422e0828e9ea113152466550878c5222d478d85751ca219c44128ffb09f2146c2a48cd694c3040c5304973820e25ca829c1071df140e63268280a06718a478d44af801212ba45ac8b50212099c004903320722b9c0829052a07322d408482670012421c81c84af895e30640818b9ca073099c0048e51023240e2843c8b50212193c133800908b63bbc7288cd309d711b413082410c8601d4275910e968b18a45a24c5f82063a2a45acc5f021218a445a50678af2120208cc26b043a04644034c5f8212193c004908720ce294c860848d010a400c0818c5ea0cf062c3278009218218a483380171a31421e0848bb2a06740cc78b5079807a41aa833cfb920463b7a17ec00904ae090c17e822aa0a72eec60c8eaaa093101480f9043872209ea81ccb251832338a819cc5518323d32811c04115e940861c4829d04f54066314856aa02312a488f8255218e090c11582dd07b240342025003802e00dc8355001891a02148104c19a166095c1158c1904513fae0d1814d05f13f6e806805a9f6f00d40208ce0937b1b8c36f89bd08a539860828cc09ca3005c01a8af49c5f2f8414c87d0925f277c4974e2d896e2bb26ffc033219937f6724803b1bb930363268f52925712340428c0c91a340bc7e34267820605e4133892b1be2041c73181051c6a183c306800d1bfa39ec8988e45003a23447fe89231ced37f60bc8267125637c40828e35122639da6f8c1031bbf042473c4a93807a2a4a6e9c6291f5936ee2ba8085091a21c251cc6291cf924ae1338a391256206608388189257041c51c8267125628e41338803122620b2634c283034928e6004916f18d2099c51c8acb13f931ce01e881c98d3099c51c861f14c304147164a598c1e14f43714a4587c22ae251cca391596099c5228a39003a29640428af711a128e61338a5914c2244c51c4a6184ce2982630c53508a1252610585ff0806082420486050a32252237cc3390df1317e0848cb294b3099c62f820f14b1317e1338a53159624f261cc1031cad2b2e00e8aca98371cf43734c11807a4332133c10904cd2fee1988afa8d1f0ad4067450b8036357a133c2670a16187c3478bb38c523c825d4c1071edd2e86198906096fb041c6784b45820e3e02581c1071bf5282e1fe8d988d1f1a3c28582671416187c0408ae68d1f1a3c133850b16891a3e581868f0a16099c505861f0076142c1338b7d002e334c5bfc61b05552df640e861b1e3d2d1630f8eee9417187c5054b038c3e142c1338f1695cf041474d468f84ce05e4285861f1e1d142e08381090a161a3c1338ae7010a1e42573cae70082099c0bc868f1ede00747bb861b103a3dfa573c68f04ce2b9c7974aff801203bc61c89f715fe0a9415f80a9039e1012573c50b04ce1a3c609801d0c1a24d41848dfb055e1dec7c084b70f21142e34782670a15)))) (q (q (ReplayFast.packedGroup 6 0x146c43247b38a1a215a257c1051dc511760828ee088b712bc22e801d08b6005c08181191965117625780030036007400b8267001a234430c86b1138a099c22e850d0792040c40143c986fe15dc1d78c5b20ba0c5c41d88410f461fa40d082f907920ccc3f887b3149a2c3a22ec00914c220fc1be845c91a312bc46889c5802e0074314891d02320ada468c103095e007400b88d120a6046465548d1895e007446848038012425c72f837d196d12be0818803095e05741338e8916063a34325831d138a0dfc7f487e70fbe1f8c3dc889304320a0c74089fd8af2021435486fd090a1c6c34149c593fa200e08189c5095e0f144e28267001a200c30c86b1095e3a1c525c31d1246281618a8840938b099c00688030c321ac42578103140a0414525845d1c7e15cc286831d138a13da401c1031006192c57a48038c96200a5bec57309f2242c41d88230d26120a5b1c61304ce003481744af820612ba5a2c6291f852a7e3148ee4895f12bc54f8b4496a7002414d8b52968b18a47454b03801a1ac48254a9f895e2a7c3148abb1d092bd60ae8e8315772aec4b94a9f895e281631490da895f040c2574921806633a233ac5770ce912be257892102ba099c0048e5b1c82396472f845d0a1a0ebc4d8c313153d25ce2868c3d124512be4908267020626c44b984af1c910f1e1fd85ff08060e741e3497384ce040c502857705e2062c07688d1125e25cc0048c19127a36b448e808520f62abc2368ca891a3192c46849b184ce26c254fc29b0459294e2b98a0b810641ea502cba7140926c64d88105170928160048c191c9d26c60048c1914c124ee2ba8f52926715cc2568fc892430574133800d0d621864324893311a3057413381030012392c5cf8c189007057449d47918ba61cf232ec8131052400218ac7610fd23172183c6291f810a163148fb882bb0424142815d060e2d145024307820e0a1418a815d221e40443148f2c8443041c796415d850a1974497815d10062c0c505879082bb088418a82850cba443c4978267125a057400e80090976020401d81d70eaa1d4c00389b1205a1ee41238fdf05060a1c13e827f055e0ddc18380c9024e24846bd4221820e0a1418a865d1fe60a14133892d02ba007408186b11cda14342bb871d226e2c3c431889706ee1bec13f86870441197618a82850c9e099c00488d110061e44728865c91a3041c142910f105a184c0ae801d04ce00345b188d11bf2280442089dd8a1a316a468c00d04ce184c8878b630aee193416182d315de091c4688ffd18ee146c871845091a305743e088971fbe0a0c13d83770f5919762758b7c8977041c6fc4315850a0c5417e82850c5227ea17ec10705f90c561428819062a24bc23d8a0b086511ee08381051b850c5614289dd0c9a10cc23d90d6850b042432e88d1062a12ec529828515333ee452bc6291e990a1625d831511a219745298267001a18640ae801d091a408c0428f5715ee1f9c4318897050a1ac47ac4a5382ba00744978a53125e315470c8309010200ec0eb82af05760b043aa8753136240b412f82610192101468780e101c61e5c6cc4a538c9e099c0048e51141613ac64f4a1b925e40644ec4a0b891a057400e8a5691a3042432e8315097623443268fbb1f7218a47a6837f02ba00743278267001213ac68780351436386404081d70ea6001c4d881270f72091c12d81bb1fbe0a0c1438a0a94370b4c466824706560be43ef87b9063a085a468c65d0c9a0c5425d815d003a193c133800d00121234811808515ea394457b803b0fce218c44b88d1050a3d642758d1a91a3184c4688f571c460dfc429ca9f1199197608484bb13b2406425d8a1d062a04145dd848d027e057400e864f04ce002427585f508d2398481f803520d6020c03f8a1b1a9a0b0c16988cd15de096c1a58bbd03ee073c14e8985016209ec57885b1153113f61a58404862b12ec5298267062a003430c84bb13fa057400e848d010a24ac57b84fd0fce218c44b89fd001a317c142900721190c5625d89fd02ba00743268a53091a02144958af70fce218c44b8e8f211a0a16042857906fe120417b82f90dfa1bfc412831507961a1c3d2865d03420a1c1428852a11b14d429e8e8c9d1f134c1bf8fe89323020401d81d713221d5a269c1031d1d12ee846815d003a12ec859910f04ce003430c86b102ba143418e84d3075e3d4a859c15d003a42cc25dc50d063a198428d845108aa109c05984bb102542ce133800d0c321ac4859847b2236421a859c50d09a6422223dc57308f542360ae90b3211a443c28686290c9a0c741d78fc0a11b432c133847b0ae618a484650b382ba42cc887911b181a0f1628683c4a2371434269c15d003a0c74330869f0a36134a88cc57706fe4446040803b14f7075c53d8756a21f15d423d50b3a166421c309815d003a099c006902f1db60c7438e90fd8d3e21fc87450b38c26099c006847b0ae642cc8179088a167057432ac50d0ca94236309800d205e2e6e0828ee488f712340ae801d173612b423d881f104a20247fd8425216a13e25cdc44f08a6115428d8b9b137142260828eb0a10f0414754505382063902808c1071ef53fce08181071cd52bce5fa8be11ad9267600d899c94ff040c72e49fb820e041475e49918f1e056245ac29715e50ade0818cb482bb057415b864f04ce) (ReplayFast.packedGroup 6 0x4334524486584ce003430c841b00121eac14d810510c917f60eb85fc90cb17fc30485f70fa209fc251835b0e0a1a0a42bc48f1ae120fe01d875e90070fec201839d04fd1a5e04184fc88b7091c210c171100d0fc604280811c310d6e3d584210bfe163a0bbc31d02ed03c600b8aa880bb099c22d80f106b6017400d801d002e0fc45818697100620d65d98eee9007116c078835b00ba006c1f88267003a005c58186970232338c36dc6291a311a5e0c580ed027e0bc42108d5f144a3c8c5eb8cd306fe15e489a8aff1e420abc6ee84b7201510863258420897b075c0d143f180ba005c00e80f102ba28ec08c8d1680bb0d6c078845b04ce12f4581869707e21b6c02e808515311b6e1bb837f1e463d64325827f06620a0c53b405d84ce2c0c22d84af1dde3d647a6864b063a3fa418a87e70fbe22643dc805d13f90fc613384bd16060d6c078845b0db60fc404280810db2386236dc37706fe3eec32582811f8e24bc1578acd1c490fc6078835b097a1a5c22d864b125e1b6c4018f1707e23862401c64b125e099c58180f108b6200c41a83f180760fc241ac64b125e099c5818e2516f20c247f48a110e021f9c44c829f13f9200e09f8f231bfa37742bc8a7a8db712f4325892f01e20d6c34b82671606116c36d875b0fce200c7f48f1690071d6c3f38fe91e423c8c6698ddd0af241ea34bc2671606062c076845b0d2e200c41a84af010a31543d5483586ee01243d5480397f21eae3258b528d2f062c1338b0301da116c004837d0db61eac34b808518aa0f9a3d5c37700920f9a36dc03b006a327c36cc64b125d1a5e13380090eb61f9c4d882f689fb123c83544bd88b60d6c078815d04ce00340048c67148202148038fc506fe15e42578f551f860f9c78f84bd09d6345a25ec085095e3d545db907b0fce214c71043e7801230621adc0f106b6007400b8ae7023239821adc0f104ce05745198a1d08b600343258619020a2eec5a98ae706b6020c50d8dca86b70c740bb8e6113b218a436d856a82ef00d45db8fcf0fce313a08ec57518a6103a078c0f102ee0f9c133800d0c321ac422d82f103160024076811d08d60d6c001801b003a1434534880308423c745148bd30aee0a8482e849903a2075c2058aef1bb510865a983fb00122d4c45a892486b7099c00686190d62143455d8a490fd2280427e835b08420104198875f05f201f4401442197ea2d4c776435b801224bc1be8dda823b099c00686190d6210ec08e80030036007400b883f0aea248c41d8823189612b4229851b0db20d6c1bb837f152232421adc575124620ec4118c4b10821fa43d18a23090e122c28682f7084241740d0831b03ae076c5c687ab106a12f4349869716fa297c66c885716620d6a41fcc8919a22c845f0411d84ce003430c86b10a1a29245008abb09fa04743af80351f6e24bc64e44fd8fd20f1425a8a111ea5047603e8a4914021fa4133800d0c321ac440182f906560cc427e892f048a34c408e8dda90070ddc1bf8a911b3d13f67768f531ada22c40e244218a1a15d4491905d1542210408d87e912be050c17c43e784ce05741f38421003a13f2210c267001a186435883e702ba20fc55d83c51f7d0f9e0ae826710ca099c00686190d62116c0ae880302ba099c1f38fbf18b20dfc2bb83c508423c6403e8be11b35219600d801d002e323466a8b2917c1200e68f8d110a1a0214499417781e205dc325880290af18a46744803802e0074401801d107f057413384fd94d23ef427e8f189007057413380091652335468e862918323392367c37f06620be43f48ade82ef03c45b1864b02ed12be0208ba082ef116c0ae826702ee12bc7df8d111f7a13f41e28f1889fb00241be86291e9d12be3098575010a2abc1d68041007611b4557808502ba347468f8ce519420dfc57790e30a362df20bbc45b02ba0f9c7df83c502ed108601a90830eae428c3d187e5150505de0ae83e718b2099c0048f19116a3ef43148f4f051e05dc3eb84fc87cf15d40428802854f15d41d640f1854e005c00e801b000603c4082885704ce003430c86b10a1a0f9c63a811910ca12b45e28e9887cf00248688cb918fa108415483e703890a9e078845b020a099c0ae8a61054e2984367810504ce12bc552883e94c31b3c0828267001a186456b80410d62099c41f850d149224cc4328a1121111b6e2a482610db6090a367c10504ce057401a8ad70d9e0a9e2868a490fd20a9c6e48bb91dae01ec6a58b53152219b474c42a780fe020c6928dcd16be2d4c548866d054d1b3e082803515ae12bc76c892f0c523aa2257c267001a18643588469095e04142b9807f0a1a44ec27b88371012109c22a84510d9e18fc32282ed09ba2b14314892f175a29846a14ac5978229846a844af820a05742578bc31db6143403f913b1aa629865788a2f85420742499c93322752716247842091a315cc1d6c75f075903c6078801d002e192c42b4865998e3a8242bc15d145e041408c8cc281e3192c078483fa1a2421c236854904c2191436b824281e30414078815d04ce0024661845d09d620fa1d6d0a310522b12078c64b08b604fc0ae800916c612bc22e8629075a041476b8bbf0ae6200c03f80831a9e373416188cd15de3fb41a581f701ae03c4202829d039e02c42428940900700d4401483f8c520eb2401d0a32106)) (q (ReplayFast.packedGroup 6 0x67e78a81bd1a190546290851f0aee0dfc62d83af161e20ec41b88410e860ea43d188090fd20be40a8814f044641740cf80030b4e10a421384cf04011a4e7a584b51e2919d627a883b112618a433a800b082e3d0c7d48c4118321a4a33ac6750d2a095c38f8c63005a306234ac69509ea20ec44980e70c961a4c78e8fbf127e124c37fd0b91b3d1a5627a88411076224c3f486931e3a00747f48a0106ee01bc70f46938aee0dfc8b586ff06561a4c34a88cd20160f146ed471fa1ea45aa33ac6750c5213d44208f5306b60ebc5fb802d06263edc1168223053235b2351c37f1fd519d63148f530caf0f1477645e1807a36d22d1ce2f1b1d14b63158af289a7193471744cd9bb61e2466844c78c4e400a25cc9df058601bc169827d0726097c51f44a9803a311224cc1031c8912560818e7687cf12a44f18255218e0a441f343c98c4e3d421bac6271f790c161378374832f1e3c0cb8158825718ac11041198086148c48284f881cf430409581190c4e039c5cd4119823204ac07381051da504ae0958017003a039c08c8267092a099c0048a3d07920df418290d8892b00243158627219e422c60c837d165911ae2a986e2858f0d2c163824488bb192c7d243cb8ae60f2a146c64b04eb18a47d8412b84ea039c235828d04ea039c313864b08ba430c246812a87cf0b44202428d81ce0a342358274851b125414683e704ea039c31382670012422c1be8c190cc62cb224ac0e7093209d2146c27501ce0a34235c62721b50a36146827487cf09d407383e708af189c86743e78c5609d21e4c105197909d608c80e7110209d451e811901ce0f2486c8267020a2ed41f342758232039c1e4827521b10f2e4c7908084eb039c08c850d142209d21e4c11901ce0c1631481051da109d642084f70ae6280a073c30504ea039c18dc62709a50c16182827501ce099c004831b003a005c3138f2706fa3482199cde309723c9a18dc27501ce0c6c04284328637010c291846b21450c5e286883c860b09d407382db0c5609d216dc6271ebd0a364e3831d140909d6073811918a2099c004828d1e2a09d460c8f4a851b039c08c828d020639fa146c01d01ce046413a8f4b051a039c08c89231f510a3607381070232062c41d88411046280470b853b0c963ecc3388fa884eb039c08c81ab8c523ed2073c2db060a06ac0738275020e099c004828d002e189c77f837d19e90c1600e80e704ea041c14682db81ce09d415cc6271fe50a36291804318ee21042cf824b8c4e3dea0d5c0e704ea041c31586271e65039e0d5852d045e039c001801b0a1a0f22073c1ab078a14b4117837f04ea15dc286867518b60ebc4da843f107220dc4208317063645ac4858809044625ac07341ab878a09d431381aa81cf0f2c1bf8577161e1d0c21384290666189c4da845908ae168c3f887ef0fd61fb41d18a3110621f343ec88ad01ce125412582b90e6e195c32885e105b61332111c01b136d06ae2bb852309f220ec44987a322d60cbc1bf890b0dfa06ac001801b12de06840ed8a4d20de1cda0d5c5770a4613e441d889306fe1bf438f87ad10821fa417b83a912161d0402188390f160c148b5832f065a241c33a812b2146167c4b5866308ae01f424a882b106620c40d590bf04461f5426388750572092c073828d0d461d42296c3c506fe09d42bb82670a1a2c3c31586270e3a22c477844eb957a39ea13ac10702321e6c13a8ef71ee60464605826707ce2a2213ac79b09d6062c277880301da046413380090a5a14341bf857718b60ebc41d88410626224c3f486ff05f20cac466824502c609e413a8a9b045a1a4c789480382060dfc401879b0232041c133850d031615dc004853b105a020482e81d7172a3064722482d9bb22db41f3480389d614b608c850d06fe15dc587871d0a5a3ec23cdc11909d6041c1e28f710232244c7b6453b85862ad429d44eb820e099c0c584eb0232200c7868a23090a123c3cd8d5a9007041c0c585770232007428683c51eda02144388485091e35e43cdc009152244d415083d3158e0e7229dc06f119a0f441ce452d8c523d1a275c64b0f560a6c40144998c4e27ea23dc26b016d11ae2ba84338c4e3f021adcfa70c523d0a17ec5771f510466277811883a3020c03d8d7a8233041c17e8017003a006c02e800902320d6c5e48ccb1aae11ac15081d10932102c29d854886b7192c43242fd85fa062c133800d09d6192c30c86b5200e017420d847b126620b4219835b1292099c006864b0c321ad48038f7d0f36143433a884122761154500875f08a237e403e852d0a7612fc6bd8a2f081524ce133800d0c96186435a900700ba24bc4168933108228046fc493380ba1e6e4ee8f7c86b71eac2fb835a88f72aec17ec4eb00ba0bf2219c0411e590a7e325829f071209fa17ec267001a192c80390d70a1a10cc499808308f624bc17e44eb820e01740ae8ad900ba05742758a25010a3de2275c05d02ba040c7348f791452057413380090f3613aa51dc50d126503f612080fd00e9046600e801702310bf64fd862905f928a60ae8a2489d713ac679479b8aea005c01a90830b3e208c420879a944b041475d4a1b82062e3a08cc15d1dfa046467949fd807626c6041875a92bf143418e83151491249600e850d14222922458cc010f563d6a3ebc8b50fae101244cc0170066) (q (ReplayFast.packedGroup 6 0x123c24046fb8ae61bea3c6c8592062103a2b3c4390ace140a254c50d09511da612386a48ea341d421a855315811cde0d885cf036d1c7e2bb91108c5b0b7431646bf838e0ff2351c0d503710d7e203835e8d2700b445a468d8c461eaa090c419024117b635985ec8ceb19344544131804a04c2102c01f16b905b6102816c8caf007c50c462d83720f7c16445a38c52342a2c9c1d5036115460e381b08a5b0dac194452183aa06e2275c5630371139e3148d36899b141c09c44b9801e11ee30a892e883f007445543c5891e35aa1bdc02d0ce90cce23686448333139c86f41978966228a033c197002e007400d819900ce0ccc291835d0c3e095c8a982d31912299c63c435d8c4e335a199c197003a006c001819900ce06f413087130656148c8b58241055e010c169833306ba075c0ac878d0f1640b441c80cf103625e21aecb611a4e0f3c38043339e3a0ccc5564317810238720ffc2d313be0b1c12f87ce832f07fc03388ab0332065c12b82d30a1a198c41e80811939065e0ff8067115618ac02185230a1a271c331883d10822c7c5918cd1063a065a0ffc067115606642918047037a098438982d30656264426688ab16ea2dc431580430a4613bc3b48c31107a0c740cb88408333019c0cc81fe859f189c77841998c56005c00e801b0022066430f82cf19c232044898e2f0c963392167c61f04d608a48a9829b1ada244c6b841999dda228c2588ef0832f1e4c3b087e9042e086410082f7059e0cb419783790fa506561bb868d1f9d046602185230662065c08c8199032a21da0cbc3310086148c3ab90a3032e12ba0ffc06703fe22ac02185230a1a271c331883d10722104670878b0fd20cc4100c8f905f107fe010806703fe22ac021852301ce14344e3883d107220dc42080810f162024100842708aa0c5c00786150c2214b47768d5d0662251414543178c5637aa100c7e9078a168c25a8c0c83ff01f418b419f8c3e30620a8c64d097102de7e88ad480df105c8624067816e01bc03380e702a2004400d801d002e411c10081ff0c9217d449188410fd2067c0de8261179e356c121832b06960be41528b34833f2c7460c8cce82a302dc037806702a2067c146c03515c5067e358841720a20aac489892517d633520a8c067033e0542100c9131e2206f4684419f806a229a0a8c0b700de019c0a889131a12143413083a305a6195a0a8c6b120a217d432481fd02a22c74286871f0ea20e8a0a8c00b04c20904380820b041a01c205bc15100de019c05b8017003a006c073853b0c3e186c4898d610b26335205bc151002e007400d806703fe067c6b58eeb19be244c13580b71e8d07fe30f861b12263c420cfc331003a006c008800100de019c4898923107221043e387e905ea0be41898377051a40e413f82af0476091c1158d5b05423c420a8c0671576019c0a8850d1226248c1d18837008200d44048eeb1e8e337c214826b091e02dc6b541518aea02142868923063a0e8c41b8fff0e6e00d43dc884d06f60de45f68bf1042e0864364835d059e1f4a037c06701ce01bc20b8151206e24940cf8aaf15be11b42cf8a01006a336465281db84ae0b4a0cfc575010a0dfc56f87a90fd23fac2cf415180ce01bc55d80170036067c2ba8913124620ec42088230fd205440ed8ef31aea3d7423d8ce883b70cc417c8377002e006c0428483095a31d46488a911a3d054649188410fd20dfc4bb8150833f007455d406f80ce01bc100822f09d6005c0cf81518aea0dfc042850d1246288c5878151075e417441b841f0e861afc8b58b7d03fe076c0a185510c5a3192275c2010aea02142868923074620ec42080350f461fa4351819e8403080400d850d1226248c42087e909d60be417a837f06261a4c7d981c51b2d13ae09f833109d63d2c2908eea840315d4042850d12460e8c41d884100821e8c3f486a31e9501be033806f04011d4601d803516da326c3808ab280df00742ba850d078a244c18e83a31f663ffc01d83771c2e192c037473780822fea100c01d0a1a0f141d180411e95019e10086b100ce105c39b875120a214ec30f82ab17a6334428688991262376a3a8c7370a76187c28689831dda01044dd8d5d0e83105c07390b88e6f2b2c29d45a3863a0c5229dc417200d019e10086b11882019c30f8f0d003a0d6c498873680cf080462087411e1a019c7a1900700163062033c33100821934803800b0b4614ec4ce83770f921f9c81c82f5055e019a3a0c01d04023104358864d06b617d438f87379c1e020401d8a010eae210443f87e507df143418e86c909ea0fbc17a471f85a60b0c1638a468dff18a47d34695803a0bd453a87e705060fae40883eb0d0519d60108cce8caf00ec70945a784d6087229dc01b00fa12ba290c37f0aee316c1d7883b10820c4c3d187e9038a0be41988d6b00fa3fac11142018a42080430d861f1f523c747df86610a36183c228863113791486100861f0a420f1478d45218402187c31486570c3618340c582f10a7614341bf85770a422c3c38e8e1a840308047e082010b4e14341bf8c5b0a42210470e87e910a5169e1bf80e71f4e3d4420b804106620be43f3899d21723672290c37f0aee020450642018a1a080207ecc7508da098401080fc8a3f22cc37e420181ce19d428d81511f52105c2a48d15002e00d452482230dfd) (ReplayFast.packedGroup 6 0x1f32028c3c70812083410484030f0e014459b8027100a02ac3e88329090a243c478888917222e1428388d5173a04745cc4051878e0834103805116b626fc4848b8a80a3014442a807b0f0e0c4c1e38905172226dc4cf83c70066240a4dbc07b078e083410589b700662c34010807100e6091c22a80b2936f0f1c4cfc99f16d52416028885500f61e1c18983c7120a23545ce875f0eb621043f384f70ac601241bb82f7171e23c45c283a3173101461e3820d0416006c009801900a1235608488d490ab01ec3c38313078e102410682090806082c28389b7173a14345c88905005e222409a8b8f0652041410788550bee17fc3ad87e705ee0ddc2c68048936f141c3c3831308120824201820b021204d4008802d00420ca447887cf078e2c340198b8700f617dc2ff8fcf050619d42c8405180a22e424a4c1b103660ddc2b189b6928f006403d82831f9d238e00c8fce9017158c47146dd8c0a08242ff820b0dba04da3c3c80b0f0e12141e38b91041a08245cc848f091a2cdc5cf82a1015d1e1e1e3894716b6273c4058b910c0a08242ff820b026e1e1c28c8b370212006c03d86cd085200844098b271619251e4e7880b128e0f1c5c8820d040e03642568949133f123c5cc494980360f1c214880d10462e6403f847e928f0f1c4058787166d24e60558933921e1f42483c71d0f3d24161e3820d041600cc01f8b0d02622e52481ca37126521560098051961a28dc09880511715207610682091009202e01786cd020e082c10481370a2641cc20a861d13691e1e30282090bfe082c09b80270dbb146408486cc8dab1ac4371430b88a2105c185900718c2187430f894888970f1c5d88b6922222e42185c64d0bfe100c803860f00d6187c02a840d07f60e5c81387110dba0b24188885506150e6614d878680ab01541068207137e241c4828055841a0154105846d004201ca02fc31d0d4901561068207137e0f1c02f880b01b201544848409082e0154206839917d609c422582490c522f721ccc4170c9a18242ff86b117122fac82884a1127208341048403081a19d41cc82ac80ab105c32683c717162fd401a805517c623c435c8b97175a41445f3808517fa005c40e4055882e01545f58bc680ab0f1c20483fb05e20d4432684171716081c201820b041e0c7419480550daa1ac45c490050a6a2f9c13389b288970f1c204820d040e0fec10582f106620d444a389d71206051402b8a2d089628aa439c07f10e5202e4cf880a93bf1ae41cb831093bb0e5c0c7498f801a10644a289dc9017083410389bf1015017e1068207137e017a1e3c3c7021a081c105898e93bb17dc2ff84190b1926561cb804892cf039c6094915841a082400f80aa878f0f1c09f8a1b122924ee25b859a922b082c10383c7127624545f1493b878e24ea0e1c025038524ee4ca8966923703040628a1291f7007410b47f586521b321e3c3c70fea23ea486c31315f523ee1e3890d021e081c104820b11f604d2486c2f108060fec024890d073a0f1c08785391ff124361038209078e043c0d948fb89f605a2471c207041206ca46ac2090416144c46a47f58a721fd21e3c90d05e2238c47d891b12760f1a4e3c01504923f4a4ddcfe9002a415a4dbc20904160c4c6148ffe936b401c1e3493b840e082c49d834f02ce05e48034953976215d461348e391c6243617882090416040c4d9802f026a1b342838313040e082c0b381690656146c7f847ff88c61ffa02ac015041a082c4a9890d00aa1a92471c8e3188d26ce30285ff0a3208241058135005a25221e3c5f7078d2626231828891c7081c10581031311014e5b98b21150e2d22028c62b1729013e106820b00a2240c027894680a30834105805300a2238a4c7c34702cd1cc63988b6493071adc828479d841a08244f6476d841a081c3ce876c92f3002c30c4977896e30da4a2c5f7040e08242ff81b303620e6c2c5493f88121034832493b840e082c0068914916b039c00488b502122f5a499c03d00762e2a05bc037016d24c629190a2921f106c485c6090bfe449425049098c522e8a483c99f17dd2416315890e91f3158c1bb80488f2b00e43ca48b5841a082c48448b39ffa209c52d45158a2a145c20547f38fe61baa458c6b5061922b624788708d0b0d1434285ec91530d14451c24305be091231bc6b50c6d0e0e040838291330bac080415b8c3e056a0fac3db02d607d217ec8771d960bf47d1487790923ebc2bc8ecc909315d42b98ed28af72004424857a8f0f188c114472d85be01c20e9c625045102861de80a10e5a17ec0e9472d81421e1a2dcc5b90e5921d652382408e7b1cf436f4865877a09ea429c6150405098e148826304510b961de840505ca0b9c038484d82f604ca399c3610e65127e1b08675093e409a41ec337063e0c32419c02102f631c2418c5a90b9a102a25ec081097920b66e58e190af2389240dc81b105720ac2ba85771f3120ae7cf85791f25206e7648ec50ae63b0a401c7f11d423a6c2b98e988fe3418c2bc85771e2d1fbe7938e9f0af23c6a3f6c03121091fae7a78f39092635b23eccf5f1d5e15e47a847d58faa3d6475585791e991f563ea85770ae63aa23eac93b1d611f3e35d81150a051f363258bd48f9326cc0d847b786d6059a3d5c0d713e6036a3cdc7b705591e4e1ca827a8acf159c83a478f80fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7444487fb00f102461068207041202444ba808d11f9024610682070412025404888ea8293042487b4147828e03c4028818b01160834104864d00aa052c4028b491666256c2cf91111052204c2ba8b4b08321adc828861904ce05220a5c08b00aa051c078805103161024201840d07f6240c5998b3d12b644443ad85630fce01241cb8fe91681051e07881470115052687b8b50828f0ddc02480bb0ebe20a42b189031692312c02a814b166503c6045805501e10506011815a81e3014401d804116ca00d4584804316da105c4f1840300421b743d790c48117022c0a3819d01e20504481814882db00d401d8b0882930144106820716ae2d242bc814522222ccc4df8b3f0082167c414869112d1051600e81c0828303c40ce808b00a20834104814111e22ce45dc80af054221543e685bd00222c44836804c8283081c10480bb121e02ec024820d040e082459c8bb9015e020c139865281e31e1c078807f00fa2ee2078c5f70bfe1e1c2c8819d0036051c0458051041a081c0a089bf01e22ee45e18bad091e01047f2857317761f3c28389c081e31e1c0458147033a05041068207137e17dc2ff859100360144105816d047a03c40a4842318da15d40a244238af23f920a4c5f70bfe1644028820b00822fe43ea878d0292258a078c20d040e26fc08a86bb0a0a1f3c28382cb0a6a03c211ec08b028e06743c38141041a081c4df823c828b428c50b814512c505b6247823c828317dc2ff8591003601440a0848f17722dcc01d81d706a6049c08a86bb0a0a025428d899113aa0cac5e9830d0626238a0a0c5f70bfe164400d80510812100c20683fb028205b45dc8bc316be2ef42b9893282db082c1a98b73170605b42bc896286a701441a98c550f3a31b21a9c05122221c7c2ba8c6282db01445b98b790f1a052426a41418bee17fc2c8801b00a20834103820b022a1aec28287cf0a36141c0a08b0118c62ee45b981d7222228044c8894311fa15c42b4881306a6108c2a6816c828317dc2ff85910f9e141c00d8051040e082c22586c716be15e450b896302823f92363c01b0d8d1e762bc91108897006c028844b17051e1e478808a8d8f0144225c03b16d506760a3808b11e21e1c5a1819d176201f40288c3b0bee083410385ff184e16442bc8049089626fc5f380410ebe1d5441487a3090612040d084ad012a037413986c68f0f022c4788bb11876051c2fb820d040e08242ff80af0156004461385910af20124225827301ad163e1068207041227844b6808f11ed067600c819c89f7008409a41c193aa2cea0cec9d517950536189916d103d052e25b8b54828f0ddc04585f70bfe01241038209012604540d8859081e30144020804317dd030e01d81d70339024e02485f7040e08242ff858f022206c2045c96701160ddc4eb408b8116259c04980c10186051c6078051131e02ec2fb820907f6082c8628b2101e21f9c17c82f706560c4c359813709f6306a0a3c9b30187259c0458093018217dc2ff89d08183081c10481b30226039c62a40938116259c20482070412100c20683fb012602ec03f81b30f3a044c0738b4c8127259c04580930182004400b801d10aa2c1459d810500de278c0e040c192ce024c0458051041a081c060848d01861f145a084af05f22cfc3f389bf0eb600ec59940c392ce275c0458051041a082419580c3015e0a840a68c1706622ff2061c0510812083410384030bfe10341fd8b4116a20cc459f89bf16661ca401d87870eb61cd459e40c193ae08341038147137e030c195814d1666014410380c10296050c50a8381168e041429a8944829b083410480af103a1f34139893e818708341038147137e0144476820d040e051c4df8209166602bc14188b48183082c10688e7040e250c4df85f70c12030c26489608127259c4eb808b041a081c104820b0036123c0a380930656053449b894311ce02344a68273116a03044a8414d841a081c00d848f028e26fc02889170282053248bc20d040e006c2478147137e014410488fd12ea023445a88ed80760536830814c916b083410389bf00a208245b382f90fce209c07884811612158c4f188b50365024e106820712ce022c00d848f028e275c02882090126245c0a188fd12ea023447689e0922f0834104820b126e239c046894d11db09cc122414d80a205345b3883f1051051e1e3840907f60d440a3805117c605340208fe281270144103820b13f225740a087551046024c0a6cc1f0902081c10485630ae606cc0898c12828f0144103820b095e301404988ed090220a43af8147029a250a476c2070412158c2b981b302262fe2049c051040e082c17c89f912ba1f9c0a0875a8117259c02883c70812083410483fb180e309c4db835117ce0cc44e789d706ee12bc00880ab1686022c48b80891341022e10682090126022c47649d78bee081c10485ff009227440d849cf840e082405d807f03661e745a149b79876309c2fb820d040e18244df84c9186e26dc3138c22936f083410389bf16d212dc04184530a362a0429a8c2c933f12b4807476d8bee17fc27785730b161db24b3c5f7080617fc1fd839d0b22012249cc967180d24ce01d8fe48863141c218490f822206ca484c02d0451241601f875a9207009c42ac20d041224e23e6c01f126624523c3c20d041218242ff88050946) (ReplayFast.packedGroup 6 0x122262c419069e14e43cc901d02d5128e0f28168849b05e430c414fa13a093429b814f0a5e172c20690ad0afe04c223ec34f0a7a11f224fc3950621125e1c487c888fb114c2288245048618f436a8a450dc911be14982bb04f5112e081817b02d1097612c825d023510be26c846f08690fee2e8843509b20fea206c50110d6141203ac46d00e9102e04184b315010126024850088130c44186905f0762046a202c60f049a14dc06040498092159a201c0491fb50fee0248750878f012428a43a18092127a1abc04910610d4e02487328617012443a42e580920b92184c0490fad067e024819e8603012434642ff80924122152c04917c10a8e0248700847b0124578421b80920a920b9c04902e5083602482fe84170124151420980922ffa103c04918dd0786024901e8387012432b41c18092291a0cec049147d066e024835682db0124184415b80920e8202dc04900b5053e02485e6829701242c14147809242520a2c0490a8904c6024840a8237012420240f19282143443840c59282143481a40c18092114c2e590ad0a021c342a540bb869e19da053c0170cc5024e2b9869c811f046c2f44089868e404a02cca2705b1015e3af8829092d01563af8817089101463128ada8093029c024404d89662bb2024c057009201542fb85ff0b1a2652024c0550092013420a80510bee0834304820b0112015c0498377202e09e4488808f099202ec1a98b7916e622ac5b6813100b20a9a05dcbc317762ee43b68b5e812b15cc240408f8092023c1a9808516e5023e5dc808316bd022630e804c80ab013430e805480af23540264055809a105446a89b4809f20840ac40498092023c0088089009a015c20a88d5009e04144da842f1585013e024808f0022102420187f48093013c044801111e2015402487d104e609144788055009200440624055809a17dc2ff88d50b19013e04480110fa2015402685f70bfe2354053858d009209cc02780bb0181013e00885f70bfe013405388d50b1a0124078808f081210340238271012a013a078c3c708120fec1a880c585f6041c36640c18bee17fc106858d00920ddc028820716422c9458881d70aea27a448080c50eb10256078808900221f442fb85ff009a029c46a858d009209dc02b841500a20cc4060810711121b34217809481e3023c5e38015162903060478bc9002a2c5a05dc1c30099029e02688d5020a251204ac3010c31015604480110bee17fc39887d100aa2444139804913ae1642048c5351725023e104820d100a02260268089011e006400981c31625023e044804d167600540e18b048113013430e8011082a10241038209080610341fd820b11aa27540448b41169a26d4082894920e502260f089d5009a235430e8011082a01441e386050bee004c5928091136a118c0538b1d0a7e023c29180950111024602684370a0e275446a81e10c3a10541038209041626d40829073062606cc0d8856306ee0242053c0110416082408281350a0e41cc18989d5009a23541e3840907f60cac1a889e3164a2c5c17a87e71ffa202c27b4089841a08244d1808912310256028820d040e0824105814f014e02244744091964a3ffc58b408f80a20f1c30285f70876148c29f820d040e082447f808912f50166028820d040e010401a808f137e2c52026c5ff0c12013402c84a2811f05b4028408d820a01ba045c011021240aa02cc04d004e242c3e8404d81162794026808b012201545b482830f8a2d0c02885f7041a081c3048bb103ae016447e8a87163202340248a1704e6254c4f38c2d1236042403784c4811b01345d880510116024402a8b69041a075c103805911fa1f145a1820912ea0224500882905062a1c58c8c2700fe17dc2ff85630b1a11f408484b300de308a02cc051009a022c048805516d22ec40eb803b184e1f145a1807f092230cc14d8bcb00321d4c3bc8059011e023202cc05100761d5c3d28058812301343e28b43012a0242057c41913050256026808b00a201540d28b6903ae2ec2046c977019501360458051078e102410383fb009a004400e801b002e015c0a28b4916762c145a089e3167e0d44198815b053601545a88b33091a27e40eb89e51671015e10682090155014e2918043214501360458051041a08240298057011a2ce45dc80af00aa0a845af8855122a16f401d808320d60132046c9e50115015e04582070412015c08286bd1289015e0288053011601545af803b1772123c04a805700a2022c02a8b5f00761d7c409848f012202340a18381176a02ec5d589b908aa0c2a05dc9d5005a2ebc48686dc812b02ec03f80c117710246048858e811b08241058937041a082c4a6808d11cd01660eb819b11f2030a029c08b00aa03c40a3807d00a6123c02b805916d6141c33a8ac280b303c40a3807d01160154029848f00ae19344ce87e70412082c0168059204a04d202cc02d0dba0c4c4ea810904fe253c49c4057800e1dc4104820b0506026c5b58507026e0c4c7f08fcf08aa0254543805700b22d8410d894a812b02545898ac30042222204ac20b041204dc106802d043604d403c810901ce2c92029c08b01e2051c02a807d010e014430282090bfe082c5b981d70122163c029849318b20a6c5e98fcf06260c7409b8c0f0b2a1462029cb7300a208341058053152a2dac01084550a0e)) (q (ReplayFast.packedGroup 6 0x19dc03d807f1d6e3b0c6e4820103aa05641958331119a3aa2100c009040113fe3138ebc8403037c06c84ff122e44020c9c8410fd220e43c58200828724e408280391082047c3af88390a461e2c0a181590c5609e44b5819284f322244c282218f06020c49f41439272041c08280391082047c3af81430442020c31382791d7a0cc47574279930a373a110c105127d050e01c811f10821d7c0a1832b1272011c2cf896b097618ac082817901ce13bc0068deb1e72037c80387d501da3d4c3038b8904420dfc13c8a06897700244c282451146090c69882c104be046c14e81cf07f9064e3f4859f03260be41108985097524e601c852310721e2c0ea8159065604fc082811f0c5624e412283df119a07ca49fc6271db124e629188390f1607540ac832b10821d7c09f810507c610ec27786070bab1b9c37085e510ea17542ab81308c0f00340bc9007020a21043f486130c0e0214444c6271d5d181e0828ea904423d4c579837f1fd23bb227fc4ff2205047e313811e886b0024082819f1d29047e00a8939023e422c444862b219d047e29180151272004c08f862b127d047e00a8013127210d441d8823008e047a21ac8891ac5047e08f8485081e222478d411f82f2002421a8439023e02ac05884e90c0e0a740ff493f82f200246b98ef1127e10e408f8299016124fe242878d1ea124e607380091e12067c3158f3e926f0a1c56a4933892201fc2b98fe492370b8430582c892330f7c1ec8166840f081c1b481388d7b18ac6c943ab8d7a0eaa48bc4e508691f7675786271d4d107620e87dc922b161c0984805900a37b2488c3d300b5138620a841709c211da487c5ab0b9204c2402cdc11bca36bc0338de6889b14d422645a7863a0a1c7f4801914e101e62388bd10b4e09ac03c406d822a0d1c044853900da243a2f6c5ed068a2012487c6bb0dcd24364ee83a10b2919d61ca91270cea09fa2ebc417068e1ad404485d70c311cce3af881710521ccc2ce434b8aea282a19dc34b0676046a346c68d0a0119be18e866f1fd117f604085fc921720447fe87b292071acc2824079825201e20cdc6231522066c89a4901891a031247fc41711fb395447cc6271cb923de24780f089e700742a58219087e1f047fe84f28edf00e455b80170edd23c607787aa91db105c02e800e91d70ffc14e86c291d3071c05443fb88c60fea473c015160d04b620c812d001d1cde3b88809013a10a40dd905485b30a1c24882d8879b003439b40c7879a031a46ac3db023522d62868f08911300c40cf48758be6180429f486b8b96173c06f4805900a063a42ac6e30dc20f5c3c848058762417c451880490631874024455d8c3e00b42ae4749838e1d22410c493050e29b4214481d891a4504240480b820e00bc31283230aba0c32402d00d023513fe26d84e901b10fee30e845107f6113a1e3c61d078d112622c801700721124241851b0ac6109c28384fe8ff305ec0b347f58b6204c23e7c8130f6515a6191907086bb00743e780170022106c2b4835d199d15a620b800f021215a23f6c62719e91f6e1e883db03611f5e2c883df03611f4620b90088f9f00440cf47cd891a1f262b980c48f8b189c70e47af81062a123c3c5cf22191db603d803301c626643a9475183aa146c0b74733889213c424146378d6a20f431b834511520c442c882448e6314d4384c5050a02114c85685cb0b52315c09845d78c26114c37385d707ae1c2214ac64b05290d4e1d8835280c3018481f80270c020402390c2df080e0fe432681c088cb1874217c0250a922f442328c750aa616c42e8842f026115761e8822d04560d8c0ce446b8aba11aa047c41508e200945e8808f001d1c7e2478afc8a57127409e43c797261c5423185d1078d143e287852a8e1b12dc2478aec886f1fb403b8129086d1c0630a86110e0103ee17580fa8e07192c14d83990e0309fc13e822d16560b7c2c846fd839204ca1e3c02f086a41d426c83c68dcb035c2c680de869330d41a483df02cd1b763e088fa8d9b1fe409c46c789260a1c3cf45e78366179c0db45898ac621c2096d1090b120e6c09681b68d8709fc13e839107121a6235ec401080e0ca2356c31d1e411a7618e8f0e8177183c29c80ba8d330aec08d46918a6a14e473b4135a22e04d2346c7db026919f681e8e068183183c0608504828f114c85681468cef01f400987568ceb0444187901b00b5198e35c90a50742129a2edc2e118410f8e1f185da8b8f057c0fd41e3879e0a8a063c5c7018e1a640f1427186de09c21eec38f0e320f741884657873a0f4c13e4653896e020c39046438aaa04c231fc3d10339157e20c800d082a002c2af813a8c7b10642e6858a8c1300342ec85d102d1181630886430c7e0b7c1b8811a8bff451458d45f78726046a2f4c39d07a644d22b0c3730ac240fa2f3c3d503f5176e2ed81f68b7b410485b40b98b621384098406b80d61c0c05c459187620f4c08d458f8fca3fec44a82f709ee1b0c37e41d38062090412187ed03a60f6420144cd862613322c6c4df1131160e03e89c88aff005c00d8c7e8ae310041fa82c904f507b60f681e501aa0a0455a839c8ad3334c0738ccc8acf0c74799454d83ca059a2a5c01d212208620fac1f503f1151600e90808a6f3ca43148f688a5f11b414445158d5a19f2264c62b05f90126084802f0a26) (q (ReplayFast.packedGroup 6 0x40c133860d019a0c7456f8aaf08da0c5400a8cae8427099c066850883b3041c13381a9019a040c6d941a984ce264c13381571bea18340d482af02da3ca415a8f688353099c40a81051d6606a40ab8df50076075c04081d9095a05e47b0877b019e00543be8ceb1ff6084c2ba8f62842720bc27c41d984ce272c0ec826702f23d847b184530a362ab20ecc26702ae37d47b184b71ed106a6133861f1de9055e13389350a6d054e160811a81a7099c0bc81031cdd03360848267019a187c069832b06623ba4121863502a610d413381790c3e3c0c5578f04819b054c0698331065e0cb4195826702f218340ab80470e263cdc5f48be518ea11b42a4831d095a146c0d48839106e21043bc87b90fd20c5417b8001000600641bb8d69020a0a0413f8ea5055e0a0c1bc8213048e1f4c10282d5019a379a0d4c267020a3a9442c8f38830b0a1c471415782a6034c198832b04ce05e4307860d02ae33e479b80350bea090c12288a3125e05c431982c11c0601ec3708193023636141e782e282af0c74133860f0c1a055c66e8243048a228c49785f50c660b0464c86e10326046c01d82e3079e05d44a38c8482af0c74133803502ae04147528171010a3ce20b8c015063a18340ca89ba82af183400a83151082183c12182451146091c319863504be0b0410b844f08a2046c3df851b0fca13e417b856306ee09fc1df87170e15054e0698331065e0cb4195861b0c3e099c0bc860f1f163e6c6158c2f1e0e3cec18e82ab0486091445185f519fa091c3198635055e00543708193089e085c34f872f07c212b43e087bf10d23e74171811b0fca1a6c378839f05ee1a843fe8bb70fee0e0c49a8e0681a7186c13381790c1a00243a680d31f163e6c18e8b6f0fc21f7c3dc815319fa005453b821705060a1c12489eb1e7609f413f892f05760abc70383fd0bfa06a4762415384ce2dbc3ef87b90fc21f1c3c5861b02f23e2c30682ab0a923cec28d804102ae05c44038247042615bc11d40d3820a1d3448b815304ce18340698185055e05b413e828105060ddc17c87e10fbe1e2c3dc81d907aa0ab428d854912890ab60ac82ad03ae32621eac00114ed0ab60ab81711352201a0ecccbb1d4a084c2a48041048e146c2108156830b186c13381850556152428d81d91d4a2dbc02087e10f161f1c15641d98a92146c30d82ab04ce07643c587c70bfa379c02082ad8476116c0ab41d98fc22dba0c2c267197632644748b6e81a70bc409f815304ce24d41568945058a04fc307860d001231d42a480d30a3622bc03a8171030a060c123863303b208f40f086e1157205d41c5872505061c5c2b184f9107220dc3c587b902ae000410a42ad926a186c30f82670c1a09f41408ab5128a31d41ea84c1055a1dfc17380d6928b33744a1c6291a010f5607788f103870f5406b41538c36099c0bc8f8d1d8233e45b787e10fce1de43c587a70386000400c8d851286380c07788af0f2e05c40c1815303c2075406b49438006000413381790c1a075c8508171115e038406482af05020ddc25e85751f11070e1338179063a183453b86a505060a1c123827d1b0a070c701803b01022bea0e1c1c301de1e5a48bc74d04ce05e43068035002a245c760831d14ee2bec35282830102092413e8e0305863cda48bc74d002a00d448b8ae3002a099c306831d14ee2bec35282830106092413e8dc505863a9248bc917063a005413386a504923ce248bc015006a099c306892f02da0abc4a189171d85250e1338e04922f020448b474d8c3e099c78381051d2a1d3478249418bea046a3a6c61f04ce250c666803502f23c0c307860d001a2abc56f874d0fd2167c17c801306ee0dfc6ac8f0b079e080c4a08ee90676090a4a1c2670c3e05e4781861b05563ba44a0c2670c523c2249cc4850239245e2fe875291d317f43f048b18cae09fa346c68d0275221e30890c4907b124c4cd48218a7a1cfc225817b0bb207d23ebd039079e07823cac34f02dd1dbe016861f020e0c8c158c5691f9622c4158822c886f009421b45ad87f21f5a035c5ad00d5030e04080c283870af40e1476d88b21dba3a4c01910411c7e03f871e8e07005c3ca46c780361b1a340c0130ed9014602888868baf04342eb463f810a419a1eec6b907b9053e087814e898b04142624201805a08022b4c1070ad1181e08287488ba7009c47445c787b6171a2bfc6230e05143e083863689a7042428744bb803a15fa24fc111093d128e08584a2849b00341264405803a109a1bec1071079098e0118262861300a426942d780460df2158c3630c7d09e608784048173156c05c4089821a0222105c0051fd50806147830883271b8c2e986e0831b0aec14a41558602003a028c05100620ac40c682d70c761a020a1c11b04160994028412b882a237a08fc00907f5046642080390012047c08281070232189c315812b1d7a3abc0cf8a111d3d04ae31586270a46041c420875f0876167c0b18f7b1ea245440c9411990721e2c01c85230402050c0aa81d502ae0cac08f8841008e09e42cf896b023212ec095411990721e2c01c85230402050c0aa8841023e09e44b5859f03aa055c1958047023212ec1e4427990721e2c01c85230402050c0aa8105023e18ac0ea884104f21d7a100c107020a00e4420811f0ebe20e4291878b1ff6011c0bc80e7010e) (ReplayFast.packedGroup 6 0x14d40ae874c9073020c482477f90721dfc42dc4190d66413a41cc61b0c9624b4359880090171acc29a874d881a2392330c6610fe91c2600c874c87df21441f746618e12288433087fc87db14341f64661901606f431488151dc23af4286848d0cc20c7428d8c150a920924662481581ce0e8635883a113bd202e35886490c3608e649687fc846b08d411c86a4846700747e9823315f5201e137807080db14e403647098e1220063148ede8e131c243fec62b0c523b42384c0af0d622b743fa853502ba1c223fbc62b1d811fd63148ec68fe718ac74b4055807e01523f0c4150c4229f23efc48d00991f4e02e8eb88eff18ac766477b88aa1dea1d0c39707420c3a11ec23d08a11dee1238b808e9b42e46a346798a362b3a2e6c03d13610b2e24782ca83a7059c597816a837b1d3433c82570e9a19e40e986790e9a1dec76185cd1d9606f412b8cbf11e6029c71b45cd9d86173433cc679078e1dfa33cce991d861dfc33c82470e9a1dec07386dd0c6e3ada33cc77b0e9a0074121890b068a1f043f386791d6d1b76286801d063a218436e47c78d6a15a640585688f630c743b4429582e60e3414a47078f82276a2e6c4170ef6039c80440bb8d6610640878799069e02ec48186e70c321734383911480db01b4128479b88b210123bdc77b0eff24fc765423d847a113a3bec02d033d1dee76a8a1d0e891da600a824906621a923a6caa51d511d1635987308e870c9457044d989b21fd212cc0f704b201c2321c6e10f221b8a293c5c90c8508f6293823c859b0b3479c472f8c563d82391c62b1ed907d62b985791d7105a60fa81688e17039c0ae805d1efd10be40d842f05f9015604184b300a91bde3ff86eb890a141c240903121311b465c987150a3612b4540405185360142364c53d02dd1b1601580b08d7f0dfc17b41478d66051a35ec4e50da118ee012903a89bb3ed438e8fb085db0bb431d84dd089d1a863d8813a8a67398c6fb81d71d6914168a2903882971adc098814b0a6614122c4c7990a72141c2c48902887b20a4409847f087a109229bc8290a6d1a6658d864d092e1a6234dc1bf0ba919963598048816f005405b4657839e195a2fece33007637122f6c31107620c32285c01d0a1516762ce8019002633322cecd59002a32122a3c01d002e334a27dc3d907a20fe41fa879b04f5122e246865e87db283c3af859c859b3d042b98f3a857b0af4162805b0b2209fa032c06505990f0e04280831a490eee01d856e81eb046c0f080f482bf057c06b40f581ea1eaa1d4c2bb070a046a1acc71b21d109e6010813a81d305ec27d40b38c36366c30d83ed077602cc1d480e906b2151c13c43bb8c3602cc1d483c11ae10d661ac83c3141227d430d83ed01660ea41dd8d3f014e32341a2871287db186c24543c386b217b405983a8852b0e1414a811a81d302140744359934e186c35e4147828e1b7a059c61b07da16e464685fd06b235c418e82490d4a0cc40594359845e0fb418e83c30cce1d6c1ac8d9a878708bc2dc8c8d00660f0a059c0b3091517f61f6801d091718746c54427819a1844532435981060f0a13cc279141202cc02083ed003a1d7c4148813084e1154066862b1b26113442d86f684f302cc02083ed003a2d3c2868d9b04f21d7c5b58841102621fc24584f71486426438785bb0a860d6213cc50d07da007405980411b360e8c6a784790fce12d41f98d7e81d30fcc6a740b39a7e18442fe80b321923232059c2791b42143469f83ed049218ac6c9845108aa02cc189831d01d235fa2fecd3f0c5614f46c942798c5609e22a3c0cd0c1e141c28685471b4109e669f82791b25121e01e80451a5d030606680c082b3075c2918158818314d406043ed8c3e186c6b043c39ae224d469a43a98c3635fa1aac6c907860d543f943598bfa121c632880120d222741d486eb07da0d6439186ca87531b2436283a90e4517f63a187450d8916e606688868ae3009c35f43bb86860eea1f9c0cd0c1e18341f986748adf0334307801d0aab1d543af88230a6f204c87b40ff89ca243a034c06906de03fc300903e8a130a742b840a5814a434a260c36b00b511867148fb309663efa22dc5550a7d0e0e1fc8382886b09741204421871a0df408d43d59c923a6c8888ddc87830d141ddc8a3019a183c204900d06190e7e35c83110e2e0c3c1dd83610235033630e80cc87070bac3d54379802a0064641432f9b8202146f5432d808200f46db431788c226ba18ac55905150b563148f2e84cf099c7c185791eed099e2ba85771ef9097e0428316847700cc0ab4213810a15d4459418580fa0612092cadf06fe04920ecc779042506a61e085b882f30cac3b440cd8476040c0664171820639d2066c267019a39d20abc0070eb61ee433240d38c523cea066c0d304ce040c08381050352033471940d382f2034c0ab81d904ce020430f861b0206041c15581a9019a390c657803302e105e60bc862904bd084e15782bb05820324070879713ee046a0abc1030426099c30f8e43020e055a109c21302f1097e13380cd0206394a109c21304bd0ad63148f9c855b18a473a425f84ce040c083810502ae38ca11dc0cd02f1055e066815681a7034c0bcc1070351034e0bc813f01a5084e133810304260334738417984ce05e411d42138206099c0bc82130477033473742138426)))) (q (q (ReplayFast.packedGroup 6 0x52e18e8184828f0c743f94091821e052a030c05b0501017e31b8091031e051c03083c7081a023c0de805f0afa1a141e085c30449017e04782d3119a091c195857d04420f04112800300bd08964c385730c4e331471e8015007224c2110ccbd002a017a0c7c23900c1024603081470c6e06f4048818e80af020c02b418f831e143c110418f97260fec38a82250a3600ac2568ebf1d722a0403f8d44812301840a386370122063c110440d80c2051c0478637037a0d3c05d80df119a1034342808f0f06020c3138cc51dbe005432a440d828e0d3c46680bb0c6e018420a840c8cdb020c807440d8cda103465c4685997a3b4443b8dc7002a282a336c1bd100632e474f8a0b1b7d199616988cd097e22640b289be8cc319345cb46378fee018212ec2c104b910f63588b88881b004c3358d4087833b4c3138ee4844b047c31b422189fe3ad206fc0eb069e040c39f86c90bb2444a030c147037a018427780df0782206c1128e95081a088474a850f1d6610f40418dc50bfb0b4c46682470656017a21ec47d1c660eb42fe803505a6098465d440d88fa143c7598e9502b637142fe8083075a00646a388b315221f9c33643c181be051c0de864d125e371404182250c9a24bc3588e95082e11f449685fd019a0f0475981570e123a52110c015055632ea06fc061028e037c110843d037a039c20682c7125e0b4c46682c30c2a091c1a787ab001e19840708063091a1db4332443d80c210f4110801d01be039c0a381bd02b618dc342808300fe370c6e883c30ae61a9654883770bad1a1631386559b9e3b94259803f0ae6403a21ec22101be051c326892f0d0a10360de801d0b86189c7708dcf091a10321a2c48d0879088650f80df80c206f4110801d0caa0d1406f8ecf1092113206fc1bd068a051c03080e7044211f431b86a508fa105c1638aef05a612e416181f70f56037c03190b90b190d160a3806101ce195411081bd02b60d1442486371d6a03142eb848f0dd10d1600e80e7037a18dc1a2892514763afa365c8290f1d1956110806101ce051c0de86850c6e1b2c07386371d6a195476746cb88fa06f4326892f0d4b249400e8e311d762b446e1468583fa051a110c06109de051c0de8e970442200c34289011d391a1607386371d263a84277815b1b7e020c51d801111d908860308147037a122474e848d0441122620b884a82b7192c16188cd226a2ad427d815a881b00fc3c04409857e30921f7c4590e650ea60198083075908ee18e801504750d160de8083124a370a12dc287216108860a8908f1b7d057635c905080c3018476281471d3606f4110801d082e11f471c815d1d721f4c12d8edd091a0aac660803520d601fc85c8d4c84b71b643bf8dca82bb17d420b86b5068a22a4827840902ba3b720fec1fd031a17d408d833b0e8d08864c38ecc831f04540c7406189120fbc0848147031e1d140de885b01761acc20c86cb04b613fc1d4807f081a123403082208b87020c3c14061803a0b1c0ff84b905860b4c46685f508022acc3d582470656038403086a50eda0c4c3a58c7c881b42e46a743a984b600741d480430aaa19821d4ce3b091a1554381840d0f12329a12dc01d08323b3c71a825b0aaa01fc85c8d4884b700ec01a8dc70f1232f20c7c3450d0a063c2e1838d0dde046c1d4825b0f951b2e3a2857c87df0fbc244c4890d9508961128ec08d973b1c3a286271d81055e18e8156881b010c01f8daa87df06f40a38815081a10643599051003a02ec8038151019a20e442a848d0d96189c1f746cb803a3ad471a86cb1b8e0c74389808300760cac57d48559d9e3aec3ee8dcc90730d144ef40bb8a7202ea206c4190d6641443a2840d1465205620c86b320a23a74206857d943e3a5a288c57d0a211f7618e88390ccd1dfe18e89fd0ccd0bce3e087e705e623ea199c26106651b2e0668dc7197a020c019855487df3b441c08dce828f06f40a383ef0d96205475887dd023e1dfc3684815828e3aac0a386cb01221f72365c1471d223a940de83ef0d961f740738eb10ae6007420b80f1091e42e46a1474d88aa1c3a365c1471d4a0fbc755885b1d5a1d343ee45458a8a087e10f86ca8eff01fc3bf8d4287df051c1f787f71d490fbe0a386b11d2206f442a850d102a3a8c4308ead0a8a204c40787e91ff60fba430c64d0d62186c49687dc90ab051c7558419200e03043ee480b850e02da375cbd10dd604f2400c037138d051e0a383c70ff91fde30e8415200d1fd6081812a8fe70a0c471477f8056411a332c627198919863138ee08b871ad442a83108473187433241478fea19840a381bd1442007411c8a9f0ae6170c3158eb5063a143407883cb1ffe123c76786e986ee2a446a445c3837a18a42e1850d213221043f48ebd096a38f22ebc31d0a1a3ffa2e1c53d0a92331475e84d784921b7211cca21037a08e400e8a9f0ae618a42268ee08473186c35a864b0471113624680f0828f19840a38ec51d2a113475987f70d66053c29a8e330a921ec465d444d8fee0454405440d82ba1d120a3c1471001094614384d714c5064635a83470a7a0a242e185d6828f1dfc33087f30ffa1acc0a785350a92051c3a68ebb1c761ec466141478a6a1acc08a8251032210342d48507089a442c22a8147080a1ba440788510c523b845278ee48fe73a743f9874d8d66) (ReplayFast.packedGroup 6 0x19340ca41698c563e22035c06b02d20b2451a837900321194244418590f606142a844898c5635e2164c015003200746758d7709121cba0c2c5870da5053e314862b1f1d01ae315818502d2053c012805f045e19341cd8b1b034a141411282dd053a158c16483e100d637dc5e6803d0cd901ae20b806b0b8906160b4818489633f6421441858c560612112c39b163618b40d241858c361924358892d151d05a6012866300bd053e012805f0c52198c7bd414b9ed219747c241478962166a09ac99f18e900960488024818300f44524091819a42f2012c62b004a024406085dc812318ac0a38081012200941108134828f18ac0128091026a051c0608a8e828f020431b8594826b168c060c0c10241024601280910c56007429586b710620612048c0250a6604d4315818b01221adc418852b010200f43ab87e50d6e02bc25a814681231adc288817b09a602442f9853902d1051e73785551cf504d60128135003a006402386b7106218ac11241358a660094315856d026a39dc3488548826b1adc4188081007a1d6c3e08c111026144401082f10832062c0a7817b09a63e2485c81350122363c28387172286052c55884850d56051c33f456d8c521ccc28d85491f4d14ce3158025083240dc29945418c3a0482299c0250a560094040803d031624342a085330ea61de4604868f1ee5150620c90c88a6b18a40578fb08a5714d42a445118d6e1442292c62b1f1500963158024881b04f42068bd0804b0094326801500320074314843d0633363468084891f1d08967c48d87091233ea0eec6291f2d0096315802480eb0a4c08d40598aea211a012c07500b2009470883f1074212246fd8221193d01d602c83f1074200f4314864d032a3e0202cc07500b2009418c822503b90d6601b8194844b178c1128359006e2abc314846d19450d6626a8629091a389a0eece131226077218cce0f0c9a0e842448df9193a0c7412482170f821ac45c4890b1c09077651a8e0280eb009402c8649045e186c1508319125a383c2ba80751c0600ac24e852b015a1a9c33f40758bd61a946fb4059804a01641ac81dd00ea145601583fa80eb020401e87571ff6001c404864d0742065403a4489882e2a2a1acc7f706b10e5e1d185070872121426a4359810200f43af88290dfe24ec7d886711f1d0166012848900b10cb620b90048633186c32482a1152244d430587050a2a0b220eec081072d01d63d98f6280b3020401e875f10521d5c3d2875b0fce021c2f586ff0aea24ec5488377222206840d181dd1ee6428c17b83a30a820c642d08525108a1ed45c640258e6e01d41ac802500b23844710832d08ca327a196c80b1a650166012835900ea374c2328b450e120a1424880590db500961ac80750d9600942328463065a00dc5578c9c865b1cdc3ab8ffb0ada0cb4698456d8eae3fec3a2856d0c5238723a2c32d1c35009639b8e0f1a5e384c24882870ada02dc020840f193636d440f80250ee21ee404d89db01c2091c58546cb86b201d439b86cb007a1d5c7fd875b0f8218a43a2832d1b391d16232832d1f7a24dc68946cb86b21b2a0a5cd8f1f4a052c7b646cb807a18a46ca8fa70ada3ec22f1c463155d1036283893886b3057403a432d974a21620aec6210c92105480240758e6e0cb40ae83591f1636247c98e071f36124402c8cfd050e00f42e680070f821dc44ed809b048e038403a43598e6e0d646c38d851a5a0e5e01e82a686b30d647028e0909220a1c2b6840f016e010440f8c991b661dc43dc809d043206ec189802110990d6601e87570ebe3fec4148359081a15d42b683971ece0c742f143978eae3fec35c8397061e0c4c2f1c4f90a3615244008cfe8adb124426a440d807a3e541438fcf06260c742f18f6286b33e247c68575092212020aec32d0c9205747c584170ca90576196815d0912380a0aec32d0e6e00f41ac82a7007a19240ae81951ec50d6601e875f10523e2449d8f8e865b0d6439b832d081a15b46998d9918e636822b6c7370ada34c44898d348adb00f456b440d8e1215b439b818b0d960574206850d074600dc4108c788d9700f43ab8ffb124515b63148d9c865b0d642b6832c8b87170c00345b7816e1d122b6c48f0ada16dc36580370e8b01bc64f46cb8e6e41aa2dbc737091e41e22b6c57517bd0cb61428359031615b401e8037065a208464e456d86b21cdc56b456590123fec3d9415d882e0572243c75f0d950d660c58359007a00dc02084871c1e384464d8db5091e15d4010817b13a6141c44f81350b5e16dc46990c886b31cdc3af882906b215946c8878f1f45159639b895686b31cdc3af882906b236447088fa3083b1c347d643598ac61cdc3ab8ffb000e20243ad887d0aea15b42b28c43187e0d647b680670a1a290c3879143099e150c20e4717926e276c41e877b1a090d6635c864d072e0c3c38b831306b11cde042808115551cce19889908e1318a46d147038c56374a02cc28700b224da374c07b03291a8678180671c89141681c827f05ba0b241fa85048d0b01f40408d268cab186c80243a7890a0e9a278c50709e21a820cac75b0fce0c740ca8fe88c6f0c4c40045c39f9e0c4c39b457d923609f2206cd2b00ce348a03ac02100e90f06073806e844b18a47054221863a20020c7c037193506163148f8e81eb03d40f083932071)) (q (ReplayFast.packedGroup 6 0x33aa2c3cb770b0d16762ce8c93003a32622cec015002e375a2cdc59b002a006463c459b9926004c69345998c523c9a2cac1091515161e8498ee88aa3075c2a1c37f0af224a210ec325043914d603f8d2689171c7424543e98af225a41bf88250fca22541f4442594aa1092295c71d09221962197c083065d14962478a86884300b42bf4185820a06121eec38508410e7e1ee839e87070b7c1c1451187ee16b2274c01b1525132e08284ca80cb13a403243e7884e0f9a12cc01f04b10f0e03f83c2897712ec2ce42eb820a1542034c2eb00d1142e08187f88017002c3804505819a2c0a1bec6b506f901ae107806a89e7143427944e782121a32105c0851896403c41287a50fca082a26bc37f10ce25a225fc033032911e638e854488e700ec0ca445f8d660424398445386fe1e7221ec49f0cea0f64893440580762a8a1accc1d195d0cb61968c97007632b2196c033006a36c2142c5f30e9d09be20b850b1516151a0e5c4bf08bd060e08490c4825b044c09640f5810a017a035c09100d502de057899680d718ac326843d00d603d409680b71ba6105c4258182816f0a1403580f504de069414180b70c52060c0a78fb10a1a12342024183834a17040e585fe816f0a1403580f503060694141864d227e186c314832d15aa02dc3e0807f1b1a143423c432d865a342a142c7f701ea04b4142806b01ea060c137862905923e5c26b8d1284df18ac03580f5034a2c6c331864d151e105c2e081cb0caa45120e5c1a516360e6c3268497077a03540db844f08a616041ac4183834a2c6c1cd864d218a185c0c181e1057a0efc1de915f0b02157a0c1c02104de060c269807108ea11cc06881b10372072c48a44d3804209bc2d944678c562a3a1acc4670a4d0b26117862b06b508f628690b08407161c0f581b2828f01fc24785c281eb051c07a82030d6e20c403580f5028e080c00a8019003a18ac20c82c91516361423685110479080e00a80190022080c20a83fb0c56341c5458d908407007400890470a49051e3fb862b09a6051c26984e700be080c04280f50c9a0e842828cfd06b23d92282c6db006e105c042875f0cba18a44258fc289a7139c02f8203010a134c32683a10a0a33e41ac8f608a0b02142d180370d6e155429a44e780de03d46e984192189134e07a8dd286331d7c414848f20521e3a101c0f50dfe18a47dc81478d6e1cc207ac05f028e080c07a862b00220fec00a8019081a28d464340f58c56051c00a8019003a004403582c9001e105c07a8d84859300448238cf88407051c00c801d002218ac10140f5859203d20a3c12b0c56051a118c31d0469051e118814700be021418c84d3063a20044a144d38c5201bc7c743198c9a292a118c62b04610a9e22a854a8463051c02f81dd04621bfc2e082a6846301f437f864d063a1b74485819504622be2153c5051b1d080e8238f89146a363a0a3c06b028e004400e8019002a0e84101903b1aee03d46754203825635dc1648cea828f017c18c8203010a0e8432684d3054e051c21e8f6089a718ac2ba84d31cc6010445340f5879e009c07780f50306201a0a3d0af1052051c21e8f688633017c0358203010a0e840958319054e3d848578829028e3da2153c12b010a01bc6758037054d0c6631585750632134e20b806f2172134c01b8ae289a723dc64143198aea14345ef83a3091e00dc6bc8ced004e0b22101c3a104061c8a164c17b01de01c4390826f02d1080e0958f63082e01bc85c8cef1af600dc33b82231ff61f3a0b4c3cf0bee1f5a0b0c10500bd01ae012805f020a01aa078c08300f6361a035c62b0fee01ac00a8019003a18a418c406b8fee05a40b0806b004a017c078864d034a0a0c101862b1c05080e20b8a7706560cc46d98289200a18c452c40f1804a017c078862b0406133c01382c91c21080e0d2812d050634cc708807f0b6d03c6035802500be18ac10180f1004e0b2643c81858736061458d40f1873644fc709848d10f6158c078420384060b2401b81a500de0a0c63c850d091e101618e90b085930c74295807f09cd080e697807f091e2c6c0d28283016e326c01084d310da170a0b4c161004a017c702812d1c32069414181690c56383a0b4cb7516e21bc40378c9d15aa143420287c082c3009402f82c902c205a41cd8b1b025a080c041803d004e21ec2a885630b0e1b4c43c867d201d080e0d28b1b0736020c01e875f108213020b4c39b1636009c43d85510b0e1b4c43c816882c3080c012805f034a0a0c09682c9227e2c6c1cd8083007a1d7c7e780b710260c4c2a191670c0e21ec2a885070b0e0f7c2e390810da605845678d168a8700f40418fcf06261d7c42085428af7158c11242038592009402f820307362c6c096802710f615442c386d310f218ac7d144cf804e426a101c02500be0b24326839b163606941e78203099e0c4c43d85510c0e161c1ef86d30adb05f408d44cf8506009402f87c30f823ff4260c02710f615442a1856307be13dc2608507099510164088ffd2286101427a84cf09ed150e8b390d510f514ae6348fce89d7075427544cf8b7616642a184cf0af50b26035802500be0b24096803d0c9a14ac299c083032914ae6c38d990a0a18ac6c7450580de135c64444d3804205ec419891904de0b9402d907285930b240354489863a3f3a164c07b007a) (q (ReplayFast.packedGroup 6 0x13ae28689c485ab0f5464041dd8ae60ea207ec4911355013e1e3845f01fa3c84314845f01fa3c1c02e82f1004a151c6698eef009e077416a8ddd05861b6478f848d08fa07fc7249021006a18dc6af42d5810600cc25b875f10521c3423f8d5f091a3c7c0b7c64b054217d4361416d806626c207ec3c701fa117c0b6816f1f3a0174110807f0b82368a0b7c62901f905b607e845f05e2009436d41538c3a14ea07ec3c705e2117c07e8f3b00ba013c2758ded02da054c03f85c11add054e22f805d02de396401a801502a615220b7c45f05121cfc22a84ad0b820b520a9c45f00ba00542468af720d61f9c01a8e590a7a079489e816e81fb117c275816d002a0bc401285f50b8a017402780fd031a192c14f81528b8b117c2fe8e0689d705b4019801508be13ac79d8f570106117c3af88291c5a12342a4cf550a5f192c0ca44eb82ca05b61e3816c85db0414095416d88be0bc40128ce319fa151c02e816d009d09be3728240826b01fc019868109d6403a07ec26f08be151c2e0813505da17f407e42ed95ee269210ac2d305860794372413588be38846d082d3058601fc12381350f82085414181ff071209ea137c45f0a8e05940b6c45f082e05b41598c8b00fe15220b6c45f010605b468b848d08fa43b4659416d8c960a7c0c6816d058225020b2c0830475013e22f802505da151c02f85c102ca338c6b7845f091e021483580351cb2105c0278f550c36401c14487d504dd059622f80250a8e05946698d5f0a5e377449786d90c9a3c7c3f8892b0c92115432a452f88be37fc414870d1e41059622f8547010a14bc2a481650b8a1b64699848f0db2117c835803501be36e20b2c08508be24ac32e848d20d61ddc3b08165050e012e4ed804b0135059669982d3058623340b286e48b8b021422f8e211b4224bc466848f0c9a0cac3548fc50fce1daa2a4c45f193e322c16986d9091e091c68b86a90e0d14be042823b08be151c6458d190e1a12d65088828809f021422f892b0cba1d7c01a804e85db017c012845f19fa3cec78385c11b1212d4703815105a60b0c36c882b01da3e741768f9b094a124455f868b14a112d6042823a895f05ec37e4487810601fc695415382a605b2236c8270ccd10be00d8486804b0234012427983c240e2012c02504f10f5603f80938ae6123c32490b501250cce2b988b281a7034c2a442f3854605b216ac71f1add09e65fb805e83bb117c79040fd810601fc699402588ca00940ee8a97004a077407e802503ba3d8c16a80e7082e2a2c6bd801b0316037c7328a0115a503f607e8df8846b0cac33c41dd84f208d40ee82d5004a105c8038f9906660cc4417916a846b077416a8025046a019c1ea852f05e50f5611a81dd004a0b5420b850d063a0ebc49290071ea508d60ee80250316117c21d8f39046a0c741ea842f1f320dfc35f87e70fc6037c3d388931ce21eb425e8f950db238121eac1dd0a750bce72b82d71c8d08d679c82d71e09088e0dd80e883bb0bcc01281dd0c522fdc78d41dd804a0bcc0ee801d00d6033401282d5082e2a2c286831d149208d41d782231b3d0cce2978e7085e70b540128b7f1e72019c2978e5685ab11b4012845f1f72295c06984508557046c1608c3481a71c4c36b8332804b119453480d3004a117c7c082d501fb11b4130820501f9082e00d8bd881a729a413c820b004a117c7ce86d901a5082e155820b04f3117c02e806e8417117c105413588be04d2105c2b51e7504d678f8b7b1b41013e29e8e58804b2fdc22f8025009e082c133827914d2117c77d8f2f1bf6007401e8085026909e6012820b009e29a422f826703163bec6fd801d01be399c3298f808417013c012820b14d2117c13c8eef1bba3c8c33a852f1c9109e613c857906fe0bcc39f84ad189620943f28fe885e70dfc00e808508be0bcc6f684af1b710bce2bc801d010a117c3ce8e59007a04d213cc01d08be38947ac85cd0fce12d42978e8c8417013c22f805d004a062c20b820b0aea019c49280df151634e4557826f803611542e2420b88be062c1378ddd1c4a20b400e837f01be36e42a7820a84df117c02e818b04f2200c791837f01be09bc1ea427983161a3406f801d08be017404284170cfa0dfc3ce8a8b1a7a123c3c785c70d52209428382f30f4a0c4c0d081bb04f119f622f805d010a105c746803b0cf91a360c5845f0af2037c746801d010a00ec2bc845f00ba105c33ed06b091e2a2c6d2404f804a013c534845f1f3e381c7b28f3b0cea14bc7394675810a0cc42a8404f804a117c4158a690316117c7cf8e071eca0dfc06f8e7303ae44443ac84b71f39009653486b1010a117c20b854918ea414428d853d095a0aac33a80251df6377478f8e491dde12340eb803b0662013c23f402588be19d40c58025003a3d5472c8805140219721a4c01b11ed09661a48259023519d679d806b1e0d19c62488e2c8a8702142a1466d803a006c6aa4665a1ca215a32ac665089d0afe15f83830481192600d85c48c6f01fc835463180fa06f2316c0292155182e246863e8bff006c18c45eb821240222e3c01b11590cce5bf83328b8b123c7ee878e8b87033430c42ad855a394a2ddcc0303e60f6c37345b7863a1c7436345b38c5216b6784801719ad168e77480191ad10c2618480cd001d16862d0801d002e332a2d0cef5002a) (ReplayFast.packedGroup 6 0x106409090b91b0a34bc1dd80b28417117c0418085025a371a0fbc0570212082c0fb8057083242e42fd420b83ee0854105806300ae1acc12086d90d51090603f8019010e439c169824713b61f043b088270a6e43fc7b4421583ee092a105c23900ad07fe3138e6a83ef015c084806300ae106481b85fc83e31164105404d809a3c4a0d7c1e5036105c6491805e82a33e4c0278f6480af054402b4161803200546434137802a00e42df81178886229206dc6271a25015e06d80570222043416188cd05a63fb4181833f070609ec08d829d04c2163202bc05701b6045c36c870b023e05847b2411780ae085402b81170db609041bf892f0c96233419582f90fce209c09b86271f163e8c3058faa826f3ee47ce860b1f85045e02b81171ede015c4c041178db6062c08b805701b600241bf8927058e2334169808f03fe0cac2c681cf053a0be405887e7090a209c31f813682c3013c02e8f92826f1b5c7d141178482015e4428057125e184c1618fed05a6036c004802509f6249c57782c7035e0afc0fb858d0236261414e81cf04f602c41d884d9026d015e06d810701b6039c02b85db00ae036c073811702c23e24082805f125e184c466832b22d6150c28d81d5089a0fa20b0c0db01ce058431381710a4604148978ec7023245ac45c8d0082c31b9406d411780ae16f406d405781b6015c08b81611eda2204047892719da0e5c731416180ae036c08b81f1057215cc0b0808506fe0c6a15cc057022e07c406d810505fa06f41bf892f08ba1bf446641f181b63ea4082810300be39fc1cb808f1a19045e02b80db0db60ae436d805701b6045c2bb837f03e2021418dc31d0a9107c636d811703e2148c8a8916a83e3131c06d41178db6062c02b82c301b610cc18d813f1156189c00c80151b5234840778fd511e226fc08b81f10985015e06d8057020a3bdc78a805f05fa0dfc497864b119a3c4437ec32b11ea0be2372c0e714f10e5e0668009002a0e5a2a4c0cd00120bdc7ff87e70a0e209c2a442b984960ae44558627002a023c67a46db82c2036a2dec0e70b791aa63138f8489f7041406d447b9f76013c7c14241911a3eba06dc0db058611ec85c82450482431427d89270b1b0b0c3d5858d11321aa44c245db9ed2189c7b045bd9f22069e3138fa081b7069c06d426f8b7a3bea10ac9811edd06be81f85610ab226f20d3caef00de1704161826f042a176c0ff84690b1606bc0d385a50b5209ec1db81368abf04ec2d4855e8b0b07ac2c54409914216121a1c1f7130907060278fb8813f0d0c04f82c3119a0b4c7f6833f0706070408d8613070a0c3c1db827a81b70b4c16181ff081209842ed902110d6036c2c546d78c4e3ee2365c6271d091aae077801f00e117ee3138d8082031c743a440db8bf6228408080da818312dc06045938376164a2e1c64d0d720e8400685c2813f0b0c04f8613224d0e5e01a83968d5317cc0fb46a788be04b474b8dff10523c34716848d015e3c42348c0df1a71136662b84d88d03375c03380df1b59172e06f8ca88b7b013c78b459f806e0eb22c2c5cb0b1514d62d7858a8817018c45b424d8cda3ba20a2c0430b3d027e161849f094e1e4c19f814505a5018e02b804d0c9a1adc126862700ae106403185351e1216b400d8a8b1ac5018e3138057009a04b474f8f1b010a1adc20c80631bc200fc29a8f090aaa413c79240638c4e015c026812d1d3e3c6c04286b70a6a3c240318ef1008a155442d8f2480c70544026c0570212013402b8419206d013602b81090c4e3c6c0268e9f0fde02144238de10c563bc404f82c300722acc66b404d8c4e25fc31385351e12018c6f08627007e3c6c04180570eaa208c026885b091a3c92031c6271e36015c21d80631c9a010c205807f013d102e16186271ac640840ff409f8c4e14d47848f1b00ae1d7c49786d90c2614dc7924063a136027c0f289bf0816018c16945358472015a226c4ad1309102e161826e813f079420c90b7130a26fc26f809f098616142de430b810614d202bc62712fe189c340841b00ae193420585ad0036358c1e782a320723fb41c9830a8817189c78d80570c9a24bc6f08083007e1a043af834503fa3c9202bc6271e423c6c34080e708363c9c02b85ad0036358c85c8615125e3784205852312aa393202bc6271e423c6c7938573089a24bc6f0803f00ad11363138f211e363c9c2b986810c9611347924435879e0a8c81c839308690aae07582bb05551a160c682aa8b071a142c18d408d1f0a4c13e468d8f221b82345c17d03c2035a340c681020e1a0406686271e1210547908f1b0d163934291868d1bc2102c8038f268d1b189c4bf86271e423bfc3458e4d0a461a040668f09082a401c8458f1b10b220ec4118575010a3c9c241896f095a07544c2468b8d02189c09f891c8d03189c0958f088cfb15ec02f434386862332155cfd7055519e60098d5c8bb70b0c0ff838910ca06da0dac02b093a06d415091350bb602b233ac07f0026403a333c5f90be2162a32ec75f0893205c4148813089118de1bf84bc8a733f8c38645218a7203ac31b87870f29033e29080ce8cab121484f46378a72240a2e6c32b0ea1171607080aa85ab0b546744359993200ec1ac45478ebe2104414846317261c5428d84ad0a8d152685384808a8f13d423f8507090a2fca29dc2b31a59))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1d6803b0b8231ea070c51b22d50326008801d078e025c06480f101c2294c02740e180220f1c064845f00ba105c492823b00f642e46cc40c9804a038406440f188be249423d4011804a0f1c22f809702a2004468080151f4207747cb4011878e117c0a88025012e004400a817f14a6005422f8151082e11f4738911900be08ec15980f082ff05947cc401199f6340c04184b70ae611f42348bc502fe169428383ad002212ec265831d024a017a0d1c5cd034505fe23e835882f3007400c8d8482af10146d64153924a3262067cf0506ba055a05fc1cf0235025e0488096816737ec0738df4812f025c05f812b01663dbc20c8df71dee3d8409080cf19da2a2c6bc8f6d1ee6007438680731052280473140cf81023db40678d790297106485d40cf8d6e00740578f710a6e1ddc16c40b39dee3d8400e8df71eda14340678ced02963ad458d8f730166078c6bc414b8a1a15d448983a306923dc401d8d791cc60f3c34240cf8a1a3db401983a31d6a2c6c1cd82af019e3dca05fc09702a6052c6fa845f1bf614346fc8417200e02fc69584871389052e012845f029609bc7bb8f8108be33c47b2841703fa3dfc2468e2d2172207c6be877105b1052e32680250b421ac423e81fd0bea0cb40a5805f163606941cd82c105761a6408d81bf1315052e04081790ebe146c409814b08a21d347b1414b905224ec0a5417981021d7c420885909ea14347b141719c22039c70140bd803a005467c40978122025c05e812b1e063c340b88f0f083204b4090817915163c4c6ad801b1bb21c344148a010a4239120bccdd9199e0d743538f1282e302f40958f031bb205c4786864d1e2605d402f8b1b034a0e6c160817e82eb12dc01086a10aea24ec556817b104a146c0b587e51ff60cac27b84cd05e905c66ec8ccf06ba3c4c786834b00be2c6c1cd82af019d02f620b8153017a42e46938ddb0616375c22f84eb1bb902f60a9845f04de009420b90b9097602f458d81a507360abc1418171006605d40678f090a4a358a067c03301061d548168a0b096e158c06741759aba01ec0abc75f1082204c0ab41718976334463f8ccd19ae1c3440f8565104902f625d805f017a37fc420881315be055e3d98f04817b017c6688c7f017a3332071c67919a1032622f8cfb124a343a04ecae91c21026e00c89ff0a6d025e095809b012e027420b806f217203244928d2d190a03c411d40c9882e42e40278d98813b193404e80c902ae380c67c8d85006600540b8818501c63b020b8ccf902ea3b047c4834b1f1d055e0ab8067042a04fc00e864d00be06146c785331a5d055e0ab8171079e0aaa0bac3cf004e2c6c0d281c705820aec201856d026505c66c78d2f02ca321a0abc01d0c9a39dc6da8cb101f7020c25f40c981923842071c0810329032668381651f45027604e84351b09027604e864d019204fc07d40c9863a007434f831d003a21044098a430e1e146c22a80c9159e05e45c040c99cee34ec0c28170813b364470883cf013239e401d8fa3010600743aa8823013a3eac2468e2d1f5902761519134813305ec37c8258812f026c04e809700de038c064806f0131038e7028cfb00f608ea064c9251c31026603d89250476343a04bc0991f12055c10a8e0f003201ec3aa8773205a01ec7d18d0500ce038c02f8b1b034a0e6c15782830192164c04b4157827e19347d180fb80ce017c58d839b02690266707864d00b601ec11d8d0480b739dc075834f02f61be416081d30d86016c04c409d803201fc04e802501f603840ba8c99006a055a0bac07f003200ec0ab40fb88fa01fc0708db3047632ba070c925009d027604d809c813300840bd86f905ca41ca039c17b0042123c03f8019096e1c3438f881f08aa1dc440480730852038428382230131027603f864d0032027407d84731c0503ee09f807f0c9a006407d805f16360e6c09a8215032904d616082a3218a125c0e483cd03f503ee0338e11140220a420e409d80fe006407d8e111c0636d424788f3048e288c02f81a507360a0c7ef87c10eea209c04e90f90f1d03ee00c80fb1f1639bc075834f1f1e0b0425b817500be06941cd8403026a33e401084af054505d60c5834b03a605ec67c40fb8c9a123c07d805f163606941cd82c105062a1c0ba817fa18a00841518403092e07241e6907302f61b4a0baccb11a1623cc38682472242207a07dc6b10c9a062c07d900712f2082c075834f11e60b0415d81d306de046c1c58175077e0edc1de855f22bd03ee0c586b10032021c10580eb069e23cc0b182c10576074c1b7817b02fe046c07d8633071607f4317863503261b54252851b09da04c4392915f0ac61e3c41288291ff637fc27c8d06841739e405ec5750691026e35b8831013602f422f84192176363a090c12d00bd02f604d845f1c1e3e2422f8121017a3e941438493150e16e468240bd88be193c55840b3891e12c4386409b8166082c2a0812d00be148409681210de6006404386b708be058c15c8db51cfa39bc25b870d091e0c6440f8771015e129473d8a13050e02f404d42b98d6e02bc00c845f0572380c70982870a6e1d8418e87c28573117c500803b10520c647c786711f19090600c845f042a0c643aa8e0319f23e343b982d8842b00ec01a8c9a8167117c20c812d0a4202cc85d8d3a81671adc418820b08be) (ReplayFast.packedGroup 6 0x17c1bf804f0ae637fc25e80130d2102ee6498cd7096e02ea067c45f0022038c176826f1bb63574668803300f6033a071c07308be00442c1826f1bb63344071805f006644646ff875b0eae391c49e81a28177117c6698c93197215dc1bf900b0b9501ce00880971bc6359466c8f2700f6004c019875f1052117c7918f1d06961c3402f82ed1e15016e0138152802301cc20c801100b637dc7b680bb027d054e265852d22cd02ee20c818319da00547b9808300661d7c4148a0b1c5a1c342b184851ec200bc05d413fa17635e2039c01100b63dbc6fb80971eea3db42b98073011e3d8400e8f730ca6255473140739eda3dbc6fb8f7519da00545298f7280b701cc20c81830022016c03980971c1e04fc20c90bb1a5e01fc17681090d66131442d82411b6904fe02f8e17083242ec697813f10b6384a09fc37f0b4d032603f89f080e7004404b805b00e6384470b8e0f0ae6032408282ed218a380c30a83491a5e23ac17940c99c22017c0478e0302e2019c6da817b01d60d3c0e940bd8f4a1f9406440738022016c70880bd0022025c02d8e171c1e15cc64d801500e634bc15c8e1305da380c1e5848d0a0e459c189823b104e3ff424081fd01fb185415940738ae60bb403940bd812e004402d8e0f1c2e017c1bf8e111936005405e8db511e6091c2b9831d0b1e1efc10b40bd86fe021410a89ba80e70d24701405b80b601cc04ec4190305026643990fb05b101ce02d8419002201cc04c90bb02ca027205dc51314de183c21c409d82c2321c041809d05da33e4685870d10521d7c01d84c51961027602f837f0f3a02ec658409980e6004404b81651a1901ce02d8419002242ec0e8405b80e6025c00880bd00b6054c04c809d0e262acc19584d700be0acc151861511d5026602d80830ae60264000801d01fa3e3c176812b0fea017c73e855103ae18dc19587a103b2091207ec5730f5e209441187a501fa023c4aa8e6e81fb007c09f863700be04140e382b320ee18541bb8135156502662b980fd003e05b47c780e7151618540b78e7d02f6026414e88430e9505be041803b13fa44643af87c10fce017c42083a5038e416484c416d85da1fd402f84531cf9054e04b8011017a016c0b680211b2200640418fad011e09845598f8b05761c34268882902f6054c3af416d802202f40b6808f02f105b604b8011017a016c039857302da365404783491f1d05b62b980fd896a1eba039c097002202f402d80731b2e058c07e801d037d03f67da84b7011e09843898ab30ece05bc7c882bb1516184445e80fd1f660a8454888c106a6084446340fd8c9e12343579105084901ce7da80190106023c0b78f910e1a01cc414883f1cfd016e7d48fa302da016c00e81e280b707d47d2845d226a03f424a805a83eb0c7438e90fd03c505b67d18d8f00320c740b68fa508ba1a7c0f18ab110fe43a428687130e360cac34a416d8e3a1b1c0f140fd8546446414f805e817b025c00881fb041603f4041816d002a02f46838d0b036a15cc25b87af1a122f1440f88250c3a141c42e889513de1c7424286fb0d0e19620b6c097002207ec10580fd03ea341c0b6869d047507d600881f502da096207ec16101060afc68380fd006614ba15fc161010615cc0fa803314a61d7c6ca8841105224cc84c878f09023ec428386551f1d07d62b9831d03e90ae6013864b031a0a8454885710557195c1fe420b8022025c0fd81d11a0a00541058259863a08ee3f387c10d7e086417b805f04470a0c1bb846f0ae1082e00881d11a0a3ff4473808100be0c7408280111f4607f430a90b883fb07f413e82bb0ae107f608282830f760ddc260828083a334146c7807b006607443258d05002a06520e8cd8f00f600cc00a81d1091107ee7d78d0d002a3ea40fd8d971f6a009c04180330ea61de43af8829096e0d2c5058e2d00be158c2428105038e06cc05581d512e107ee7d48083002a00cc003877105b214bc7d941f59a1611b43d741e3811e3e2207ecfa31b22341c07e8faa83a3363c1438fa4837f023c7c8416f9f5e039c7c84153807639e20a8c0810eaa1e8c2bb81dd09e2428a078c407075502ce28f8fe88023004422f841701e205440598153217234aa0a9c01101e2025c7008df908be05446fa83d51bf5054600880f1012e37e422f8dfb1c022e4c38a85150a3612b42438a8081e30094078801108be054c7bb8cf1002a06fc28a815108be3e040198083141641ac0fa848d02de3dfa0dfc02508be00446788033002a3ddc0418d7d078e13f40a8415381e2105c0a980e7217200440e881bf006607440bfc01d15ad054e0788025002205fc28a8f630b42054a0bfc0f1004a00441bc817f002200941bc81d108c62e4c38a851b0ba242a45f98507189200943688cee83bb020425541bf804a33bc0498c8282ff3d8c0a9c1dd19d503c6008845f082e025c7c18f7d004a020c67b8015006603c47b580e702a642e46c14153804a33dc01980150d2e3df2078cf7d08be151c7c14011812e004401280f1124a054a078c0f102a7117c0278e1881e303c420b83c702a638142ce831d0ae6049423e805f1b6600d429d807f075903c61e38e0c81933fec0bf4011812e004406480f102ca117c4928fb8834721043f387a502ff0dfc2bb8c7703460be2078c45f00ba007401280f11a26013c041857308fa)) (q (ReplayFast.packedGroup 6 0x1bc2c340c1802200e40318eeb1de6020c36840b78072004403183c71dd5029e31080a681173f8c716403980c6022c81980b7078e00e40128083007a030425d875f108220a4090805f1276248c784412180220414112856309ee1ebc45a40c1816e0f1c01c802501c6030402f40f1882e19aa071c02710f20612060c5b3007a030445a83a2816f018c00880b7116d037e2b986ea816f40cc31480b701061664784850d14762f142a785ac816f00bc8198083016d034e43785ba816f18a404e8f26814f126c28b89ee8057192c015409d8ae61bdc822409987121422015c6210056127454882a108721b1434185b5076a1ca204bc6b50879022e00888b680f7117c008840a80e7392422f8e4480ab020c51d404d8d761f82008c50f002100e620b86b9205e03341d040118022018c003c007009a004401c801d11dd001e026801d000e00e404c4007809a022c0268007002201ec01c801d111e01cc259800300aa025c2b98bc50906141c41287e50e260cac26b82f522d2017a04bc01d034d023e2918c7680f7001c008804d007210d402a4073803a29e202ac01d003226b2026c07b00e601540268007002219cc0738ab312aa0a8c1c4865b0c2a04d2039c04d000e004402f862712aa01ca02ac011007223bc026c05510b6013402a8007053e023a026c0970022001c02f8ab3055e1c4c195803f01021d4c3c58955009a29ac0ff408f831a023a04bc055000e004406f8081031a017c14f808f8676090c12e824480ab015403dc09d000d015602a801100f6020c125407b802200e402a803f0ebe02643548011068a092a02ac01100aa01ec04186d680f724143e087e70c4e1ab41d240558072004407180830c4e3e5c18e850d0cd100e604780078022025c003801d002a054a003c011007218e4008807b0966020c02a803f0072001c3f680a7022619744e640a7802200e402a807b0fda12cc041803f016d02664e6801080ab08e401c81570fee004403d8039000e026414f862700aa1a147354055810600fc3ab83811ff6121430e80548133020c259862703163e1c7c287ed0ae602640298d81103228d203dc0110072092a02ac523186210c402a403980f6029c00380110f8a034c3138ca30072189c18e8e2b0d66131442d8e27019234dc078813f1c1503c623c850701b7009c0e384e681a7062c090407b80221f7400880db01a6037c03d831d000e029c08980111b3a05647cb84590d66131401381c709ce03c41fe85070506152a0acc007027f044c20c8fee814f004409f8673002204fc1178627194605640538e0a82b30044003813f0c4e05640c590dd02550566003813f00221f1431385231946105401c831d0c3a401c7158573225e428c41b884100fe1ee43f48d370432088c7f4413f802204fc01f81590dae08bc3138f97014e344a09fc011007e056409f80110fee1b5c0da801106ea00440038415005642dc36580070022148c3138fc10e3a1d7408281c70a0e03c402d829d0ae104fe008803f027e05664d889a4827f00fc0ac864b027e06520acc375063a00fc0ac897c827f01ec4be40a788b20c7409f850d014e12a4409880f0a3a1fa44288fe906aa2dba0acc07b13e1025e1768007800e025c00a87ed0021055e4c08010809b3ddc0268e64812f001c04b84ff0021025e04b80070c72004205bc6271ed20fbc7c040978022001c0ac815712d620a4313824b012e33d47c384b3010225ac40984ef1ed2116457280b708910566003801102ae26044b588410c4e3dec4918f6882af0044003896b0c4e20a40088f7b012e1fdc7c341538c4e340209fc50d0f3504de30686130091024e6db80671c0901ce6de8e2311563872003c011000e007400a86271946340420a8011000e189c02f8015003201cc85d8c8e80e700540958d131a32065c15b400780be00440398011012604fc31381370472055c20c90bb000e202470e81531945055e01c8ca2827f0dfc482873481270044071809301c6004409f8419217615043138e1d194600e4003880902a7382c0f88d36827f189c09bce1d194604dc71140e38022037e48289a481a7189c00840cf8072065204bc4b312d1024e3138e2a80e7189c12f404d807e0562008c0cf012600440398dd9012e3c5402682ed013a3c0c7878f0d010612dc2868bc4819f00440398e970126376477b8097009a027478780cf02061fd40ba8f0c819f023c3504093802201cc6678fcd1bb2025c78680930106333c78a804d05da3c0c1ae8a531e1e106485d85391ab5024e03980111e1a025c78a8e970af2333c7e68dd901263c3c20c90bb1ab619d425b804c812701cc0088f0d012e3c5474b85791dee0dfc6ec8083199e3f3427780ed0126004c6ad804d02c612dc3ac88d703ae126485c4093a23237fc3ad87571c8a12640d140738022117c0398efb012e3c0477c85731baa020c0128ccb07521b442d0407380e6105c159801108be017c13780730126145434040938022025c039845f1006017c1378093082e42e4013805d02060fec7828e4315be1ea431b40bb862e04c2049c45f0022025c03984172172017428a8f0a80e7034c0398011019e013c185857301760bb425d80df0752349c0498dd681bf0c2c63f8093199902ee027830b06661f9c02f837f15be0be41958245055e02ec071859b11a2037c0ab40e38f52) (q (ReplayFast.packedGroup 6 0x3d1c79b80cf1e6e39547a3820f025a017c04284190d62193480280cd0ade0c7404d80351ad62a2c66f40b38c4e1ac432680b317123cda059cf47041e007424680b3019f3d14246820f1226017c0d28283063a08f2059c12d01ea02da045c21901163d240678e5d1ebe3d6c0598f3f04723d5c2b387bd0a0e2f4406d801519cd036e45582ed1d5d02ce7ad8f5f04463d7c7ad801d091a010c27786b3016635cc2b381a3014a1c742838eaf0f3e276411b85010506093c2e9852901fd02ce0da822502261f62045c2190116192c05986271e96395442d8f45005635ac00c807f01be05dc66f40b38c4e3d2c79b885b1e8a15cc10f408b841e022c3138f471e961c740c6857906fe02ca045c219043a189c7a38f4b0f9a3d143598419043a00747a3848d1e96083c18e871d03460294363850700be35ac2b590c501b5020e041803b011508de3599106843b247c79b421984323d2410e80cf846e3cfc42d8f570c963d7c0158d73003201fc06f80cf19cd08de3258f5f10b63d5c2b982298ace13cc62685d6844b01fc3248441085d087610c821d0fea3cfa10ec2191eb63d7c10e82238f9a3d5a10ecf5f0f32141c2b384788433189c3fa821d1e9615cc10c8f37043f1a941a48d6a843b0864313885b1e89086610e82190c4e1fd47a5857312023cda10cc219043b189c7a342198c4e3d2c7a286b30f32141c18e847910623cda10bc9211be5082e08a820a842b0ed44b2420b883242e20ffc45f1f3907f61ec876283f70e6c470822483ef143403f89c483eb15cc1a441a38e3a068a0f8c0850845079e309860f0549078e22f8d9483bb0e5413f41d9872a127c80d88d482230e5408881b68397039c0a7403d807a07720d3c45f029d068e10f9080830702f43ab4155883216520a9c45f1ee503760ac80dc8287106435990ee81bb1dbc3148183005a01e406e8143082e06bc7fa8f691cea3e747638fa10d9e3e5a0a1c15501bb00b42bf862b0c52050c06e8fac82a304143e8414382a6411a09ec323005a0ac2097c61f0c590376097861f0c56039c0c1802d0d2603740d18743001e0b1430a813d05020bf407683d1118a047611b88ca81bb00b42bf86290c5608bc0f18693005a039c0c1811d045608b406e80e3028504be30f812f0c5218ac016857f1f623854135915303b104be314862b01ce060c016812f034e079c31681cb1f6a3dcc768837f1f6a3b440a88e1483cf18ac0d3862903060c4c286818e83c73ec4768891306b5069e016857f0c5218ac7d88e15034e076628684e91b29074e39b83c3037907461f281b903621cec29a414383c204f206ec61301ba0fdc1b883630c8504f6140813d04f904761928327023903760f08291053209dc06e811a823b07840a1811d02360bfc1c880dd83d206e40d884090b5e03742c585f321d5072e00d8017190d05c62b98170837f00dc03f848f21e106d603f85fe835f105c83f41ab882e028a0d1c69304c61d0c08d4183805a187c326818305360e6400590048307187c34980e30286046c1c9864d005a1ac45f587390e32413438881a9030505560a7807980f200bc0aa806b045e0fec20540e5881e22440724155882a01e43129006816b079c17540a58c7e217c35f4079847202d4017820f00f210540aa83fb0149063e7688f73075e3ed20a1c29104ca2422022c0450082178205ac1430fea02d40c784650591063e0d186291d0a344c3d88f7a828702d43fa818f0356050c0128702828718a40a18f808357063c083802f208e1c0a0c7c1a3016a1fd40c78629005e06ac1e3862b1ee61ec468541ab9cd632d4110808521b6411c3158e7c8347105408388de831f10340c6c2ed00bd04be01e812e8287346435687691d1502ee0e58aef01750296315827480f3029405a8079078e1c0a03cc7c70c9e1894349872701c6068c3fa83c700f2078431582ed01da0bf4314862b0c9e3dcc26e86290c5608bc52e8237151a0d441e88aa706fe3b420a0c26b08e210da08ed1530532099417f40798f8e068c1e38079025e0bb43158e0f1bee371c042811c825f01140c740b5878e08bc20540a5816a00e405283c70591029605287c7016a00f4041862b0c5204bc1e3811d1f5904f6148839102350476314862b00f218940178573027a342c08e8d94827b454c316829904ca0c4c0c683fd0ffa06ec35f837f131a0682097c0831ee600bc04e8f80823b004c49940a5860e00f4041862b0c5204747da4079827a05040528078823b3f1c01787ff208a12142838bf70a8e04740978d21002636a2097c6250d2600bc3ff811f01c618b40a182991dca04bc1c8851104f5069e14c818c834718ac1e381aa831b08a41328570830700342af4175883619920b8c07f0b8d05be08581ae82db00a418441658cda168a0b0c6b507b9056e22f88ec82b310642f5415782b600420a9c45f0e15051e01384ca81d3040c074413f86be004209ac0631e25048602b8eee800f083c003410f83ee0042071c2690439017622f805c80af015c00840c18036051a05bc10f0b1100e601c80110b2d01ee2f78284807300e403d8011106900e600880391dda00e400880c100c63bac04180b71dd2039c28681210b860094664803307462dac748848f01c63552090c4170b0e2a2c12640c180720044776803900223bcc0318eeb0106030477480e71476) (ReplayFast.packedGroup 6 0xec0ab816707f21004203817905f6057c20383f901de003400f838305be0674635817b01ae10442ec828b017204e20bcc03b02ce003430b830d04da101c07784170d5608140bc89111faa035c2ec84db098505e600f812312c9057e35581e101de057c4784167801a185c0b3830d02f206261b283630d5505e61e8801f0826046c1d9896482cf03bc1d880c30b22070c08d40c386d60da4355403b82ae017c20c813f001a185c00f8311061e0d8401d812101860454077817710a6046c1db83b912c9030e20c813f082a3cec00e8f4d082e3d14259803f010a003430b830f0626106409f8615003e25ac4238fcf1052158c3ea828315da0e7c24280f7015900ee0068617061e0c4c188815700be106409f8415082e007c0bc80850aea022447f8189031a3cdc00e8167022a00ec06184d5074e3f3a0b3c36102cd06360c48419027e022447f815700be05e420a8627083e3cfa0c4c419027e105c031c0631dd505e60ab805f001a185c1878311083204fc7768089083204fc20a8f39003a105c7a18361065623fc2918991022a059e077816702ef0f641ed80d682cf185415e88f082bb0f247a141578c2e185421e413f8c220b5c02b403b8076010408ac13f1bce37ac08a85de827f0f1c2ef4115827e37cc08a8ded01ce105c4258def122624042bd8dc0827f04546f685730a1a240406281711bde1214694813f007207141548313022a37b4191824f1bca0ebc6e0413f822a37b428681711a52105c00e82b3022a37b41978a3a826f00240cf412d84ae0a3c14d864b04fe43cc1a98226824b04242aa411588be177a086c0dd00d600e2085c2c304f903fe073805d1f0103ee085854c81eb0d843db40f1870a0c840c440db87ee043419a818102d62b240b3402384aa109c1f38023045604fc1b082c3047d00be178802e81ab001c77840cf852a0a0415e830e818324bc00840bb9e8e0a1c6b5409f813e3bc2059c209071617da053c0071dd9027e0358006813b015c0878011022a027a032cf570c4e3d1202ac03f00763952003c20f00aa015c0878007124e0b0c22f82d302ae091c04e8e631ee23db40328d7900fe276c3e08ab3176e33b204ec007125e083c02b8137000e083c0878065041e015c22f81790bf90196107814b00ad01560178f330096117c797805519b600540328f291e5a0274798815d1e6a294c6f280a7017502760178f2d013a359c03f80651e52012c02a8cdb08be3cbc10784911356379406a86d11e69027601780651e5214540254065805e012c22f8f2f1e5a01940fb8d6680cb00bc025845f0e823cba02ac05508ca3ca202ac45f07823cba025c02f00673ccc3138f2a805f020c22f804b005e3d5c7a8802519ce00540198f3f02ba3d7c0158d7300fe234401a89891cb900ce00a8f5108be3d5c32584170a1a186c42580c11ebe35cc03f8a3a805f083c04180b3004a012c325805502ba00bc053802b0176019400a8033035a03ec04e8df280670054019406599c233a40d6809c80ab020c02584171096020c0128b77041e02cc025864b00ca015406780db1bce3d045298f3881b7083c059850d01b63d4c10b8d75035a0b2a06dc20f016600cc0d68a3a806737ac0198d6c819f192c54882a10afa1e5c2e985e880ab33746708c9500aa33a2032cb77041e02cc3258417019e036c7a08f39063a049402f829f20fe0acc6b4807f032a00d4729853d0512128c0f280650d15036e107895f0165033e10780b319ba01742e080f4806700cc374404b8096020c0128f5b1ea2117c7ab80db0c9a1ac406786b10ace2404489850d0a8a158c0968eae81b7339c7a880db005e117c7ab9047035e29fc1cb8eae81b7117c7ab8f511ebe15cc7ad89011e7d035620b9007012202ec823842d089e2abc02f839b16361604351404b80960f1c041404b8106009410780b316ee036c79c8f3d19ba012c7a0809101aa05dc6f340d5863a02442e08d69050e03242d38a77006a0ddc1958e5320721b2406a873e80973ce420b820f009603c41598e53051a017a025cd6921ca0a1c03f8933012a207c3b887b90095036e06d86b101fd05de505834b0cf903fe02e820f0166170407f8f4f03ee35c207fc20f016603fc107831d1202244c28685450ac6017c096c71b16b103fe6b687eb063a143412d40db80ba083c05985c101b6083c05980ff03ee1f346ba40ff9ea616dc6b640f585aa338206dcf5d1e9e0f546b840b388be013c7a64083810602cc7a840c195220a841bb866f1fd21c6c1f587e68167020c045c6271e85020e04586b101063d2405980c10fc23cfa060c6b10c9a216c7ab80e701b6397402180671d5e186c4bc81a5227e0a0c0608d7281b7216c7ab80e701b644fc0fd8d730ac6089206dc64d10b63d5c7578575045102ce0418f4901161ac432680b3019f2e2479f40b39eb612340598f57019e3abc0d282830ace08f2067c48d010a15d43c6843f103902ce7ad848d003a193420c812d1d5e021405b8e5d008615bc802408381161ac4059862701061f8479b4083811602cc31380db1caa0074358864d0c36216c0678f450a0a25e40d2913f07360a7c1418d6b091e020c6f48279018200d466f84d3063a143415340db811602cc313885b1e8a1414067913f03f635ac2b18348819f216c7a2820f00be15d410f40b38c4e193435880b31712)))) (q (q (ReplayFast.packedGroup 6 0x41402b84b9051e0a6402283fc8073133c0138069007201c402b916f040100e60348039099e071c01381470c0e01d4149829d0542046c1b080fb05de1d9428c40758c0e051c01c81050ba6093c03385b1094244d432586bd057a0d842a6407180d2071c013817d00e20e2408d82930ba63fdc07e857c80e305f403481c7020a05bc284811b10a642e2034c3910169019e2e984e5049d018603c803a80b7459c870860680b317e42f8858b0bcd011e267804680ab071c01380ab05ce093a023c1c7020a198c1ca811105d6173c2c585a90b56051c8b3824f06d60c8414981d90236184c2889126808b041400f403f864604ba01dc045007e00ec0ae403f814e00fc79c804502ba00b402a803b1e5a105c0338e570146029a01dc107008e3bb40168323035e06f401d830d0aba0c3a023c1911cae016c0234055835e06f2023c0551e723edc28681070d6a05fc034831300c100ee01d86b11ea500ee02c8ce10d6a3cb40388e57187200ec05e8047030619dc00a8d6d03ce3bb2023c6b500b2338400380471dd900ee30b90b9007501660c584ef0d623d4c3ea86b51e5a01c41bf8e571872016403a81d50a16112c19580e080eb416c11a8928808f011c30b8fb70146395a038c0551e720bc41e48f43004a338400b80e71f6e170456b803b80761ad40034069882e106c2e08069209e1fac85840699ada0a1c8278f4e80c30c3c2e083950c6235b202cc07d00b100e601c8a72808b01147a6405b804a0574083806e80b3007c6b64055878e057201dc03b1dd900fe018803e808b3d4422f808a807f3d4431383fb1e8500ee0ae8d6d00fa05440de401f803e003c01cc6110c2a0a9401c803b083204fc20b804b00c500e601f803900760154077861700b6016419e81810dde011417186e080b703bc30a8fd503da035a02ac419027e105c035840a808b07bc30480d8807f00ec01f83f507ee0ca401f8039069a106400684150c2e007c0bd8139026611ac33d403f807e043401c800d0c2e015402283b702360cf40c086ef0d1a05aa022c03f008a00e202ac03f021a00e401d800d0c2e011402a811b067a1bbc07a84d3032607e402d80b9049d01560bd803b0832003420a8617003e0ffc0e786cd016216c428c85f10dda14c439e404582f600343a5811b067a1bbc182403f84da007c07b8b0b007318ac00f803f008a0434030836506c601dc23a801f008a01841b2836300e203e403b83610dde00e430b80690dbe007c03880f90832003420b87850c0e04cc1ab805480d3105c01c8419001a179429386070266015617e80a100a901863778419001a185c20b86e30326179429f85590aa6081a022c4190c2e105c02281890dc6064c29f845b062901161b883730d5500fe01d8419027e185c20b803f008a018401c80ef1faa035c0f483510baa2c6c55c4061808a00fc01d8419027e185c20b806b00c203bc7ea80d703d20d4455c85d480c3011401d8419027e00340308351038e1f6a030c06b008a00fc20c8617082e185400f869b00c201a4347811a80d310640068617039a06c40d983b3016216ac2c5863d0b921b9a030c4190c2e105c34d806b008a00fc006839103a1011601f8061021a0112030c4190c2e105c07788f101ae05dc1f185d4808b00ec01f80450c2e034c20b841901da185403a8281156a0e741eb86e10dce155c29f85d10992231445d88cb11ba235c19880c6808b1064076805f04ce231403a811c807f00ec20c813f0c2a007c02c810d008a026401f857d0ba500fe20c800d0c2e105c16e827302360f641ef83e1007d016630a801f03c20a7410a827e808b106407684150c2e105c02282dd054209cc14e811b07b20f840b186e710ea1794357872b0942018446788db11ae236446e88d30dea1944230404580be016430a827f11620ed41d880b101521214022405988321054040808507e2024c6fc4045882e011401c841901da016402f40618832105c26440598832003420a8133027601a42838055105600745b5403f83fa1b9c0dc8557225500ee0ab803b007e016403080ad01de05dc3d5800d0c2e185415e8173061d02b602f86150c562f6c20b8419021a0bf407681f3117602b420b8a38815b105c0eb85dc80eb18541408ab504fa0f4403a406180b2185c00683110bda0c3430a801f071a046c07b8293015209f4091872c80b30c7c0068617066e0c3202ac8c9117e0844461403f82ae003430b803f01b60cd4061830c807f003430b8615007e0c44187834100c209fa01fc615003e0e341c2811b01ee0a4c13e817b0e5900ee0ab805f083204fc20a8417003e00ec0af8039022a020402a80db007e016479c8f43003a0fb202cc15700be00ec0af8039083204fc08a801f00aa036c01f8377082a105c2ba80591e6e12cc423875903aa0d1c2854059807e02041bb8419027e105c00e8059017e12142468f470c2e007c0bd86c1015902fe2ba848110e2209428387a5034206ec074403f883204fc20a84170c22007c79d8f45003a00fa056c21b015a02c407b80be807f3d34259803f0102211c3af87d510520e1c1c78aed0fbe046c2428f5505d2086c33f4055822a02041bb8419082a105c47f805503ae059c79d8f451e9a00742598145024e1d4c41481bb0ef22bb406584850b89059e20b841506ee23fc0ae8575032e444400e8f3682bf) (ReplayFast.packedGroup 6 0x5c48f86b310b63d6c246801b000a010c05b8e5c803700ec02e81251ae6021400f8eae802f08e4313891f002e006c67381551ae5029e00f8d72814b02446b740098012033a051c009208d028600485fe8137002431d4095801204aa037c00900dd024e0048a648123002485c400f8012003a047c621202d01661298058811700cc10e40818102018a041c0331e6d017600481b4808b0b6c0228f411e96117c028805c81030bc4041407d80ae0352038c0190191019610480c08003000411840618c4604b202ecf4b1eb235d40fb803a808b0f1c0224055801228d2028c0090b81009e025803300760024823802703ee3552025c0090fa100ce0198e5303223ca401781ab1dd100ce00480330b8200246b4804b00de3372025c009007601fc22f8f3b006a004c1d082cd075900ce0048f29082e00bc8048ee880130244004805507f600cc032804b00a20174775814119bd0176028803300ca0414030862719ce012c02a803300ca01740a0840d1d210186032806100a90146032803300e2017404080510232023c22b4051811601940198071001201541fd81051d4e01447a3807d0075022e025800900aa0fec019806500c501c6032800900aa0fec019804480ab019402e80e7123e00cc032805d01ce041c79b80911e82012c77483011e7a0154215404b813600ce03c8629020a00cc3f4804b00f2072c02e404b81ba0174073805f15be3e5a019c05d01ce3b1c02e803301020cc417c80dd01ce0dfc025806b1f41012e02e80e701223c2a019c05d01ce041c01986291ed200cc083800907f6119a019c03300ca01742778107001201c477383fb009500ce032805d09de041c00480dd00e20fec0194065812a0176084806500ba1c0a032c05d0116019202ec0a100ba028c052808b0125029606e80791e0d028e050805d020e001c03c82b48143041c0458f2f00f23d943158ba90c5203fa040c10301010266147864d0165020604082390132028405180810012047c0cf88fc8147015c72040a18132026e0838006813318ac3148e7d023e020608380990102039c04d805d1be10206156809900120284737845f0101028604c80e70012041c04d815b1bbd026e733845f1cc5026631588f90012041c0cf810e812b13bc0454093823e3cea045c13700ad02060cf805680ab00ec794837f0aee1eb41098896809f117c0278f2e80a33a9c02a805100750156311802d053608b401d831306460152028c07d1e8e1bc4242805103360f1479b407d810a15e403e87ad112e209c7fe8481090a123479b907d01ca3d1203ec61f06fe3cac083813c80cf05c4006c48f00363d2c0068067103e2024214850d00f9019e0338ea7081e01f60578f44801b003440f8f4b0c9a1ac400d848f101210a442e8f4700fe021c2868f450286042477580bb15d6026a006c03b00fe123c04384810ac6003403e80811e8a103c04a8ea71e962c6c03381a507360b740dc81b707be072408d80e322890206359800c80fb039c7a286b70101003601d848f0036003403e80cd01ce40bc7a280819e96044c31f8ea680fb00ec247801b001a01fc23f808b1e8e01f47a290f7101a213c040902f1e963d24344852a81033d1c3068081050e187c775408b8076123c00d800d209d0206247801b001a1864066807f0902158c23f8f4700fa3d14281850711361a247a4407d8902158c20780951d4e3d2c1cd915f035206da006c07f0902158c30b800d08323d1420780951d4e3d2c03381a507363d1c141915f036e1c6c0dd8a9d0cbd00ae01d801f1d4e15d4548801f1d4e009c01d802b1e6e0ddc0cd91351dd60f4c00e85d7018a25cc795848508aa40541c2816105d21812015c415109600aa03dc01f1d4d01de090845f1dd501d600d83ec80e33cbc0738f2880d31df402b406780ce108477540678cc6012a02dc417202d01661b3864080ab3cac0528ea6808b0b6c7a540399e7600ec083801f0cc608341ca8d6f1eb204840b2848f00723d1420b80450d6a41c48278313120e3d52022c283050e07743258f548073189c7ab401f820a28d426781c7004e00e400f8147008a061458d913f073621ec175858101a2146405586010941011600f8607028e011c0e38105008a016404983890722016c2fc85b10b52093c02a81b30ff6046c1b6807080b7007c0a38059099e071c082805b0ba6093c03384a1226a034428c86670365016e00f814700b2024c1c88389004e041425c80450c0e133c149888302360db428c855b00ed0166267801f004e071c022814705de041401c80590a31007e082801f0072133c0e38027020a01f4150805b030a01ec2f3858b0cce0bbc301405b80fa0a7414984cf0116016c0c3808080b7022c0828075007201a403e829304e215840e3807100b606ca038c0270072071c082860303d601c2049c4cf10f60bac2d485848117041403a803900d201f414982710ac2071c101816906d6061c03891668103199c08d839110f501c62e08027010202ac038888b0262138c32340818b8203cc23b807780ee42e202dc4cf038e009c08286670c0604a42d4805a80fb00e42b0807500d2071c01381050ba6093c0338071094244d4548829f07a60b8408d8271030e42e427080778c22191203ac039038e009c08282990336093c0338045094201c62fc85b10c0501a626781c7004e)) (q (ReplayFast.packedGroup 5 0x274005800700e6356c1bd8f03006a0282005c0030016015c008809d08be22140038f0d00fe052c6ad400b80060a3c00680170016183449a8427002601940e98299005200fc155400b80320a6401491530016003a00cc003001a076c0e94017801a000c326809907ee094c00991530046074c08582c3047e0ce43d590eb0be6137c1a140138006094c006893503a60a640148958801b000c147806104ae003414b801305a2046a009c61f00b20d9c0cc81de801b000c30f82010582410a001c003001a009c7ab4003802610ec0018063002e004c00c801b1111009e3138012803700ec2ba801b082a00ba00dc0130076189c6b983491e7d0066009803b0336222402a86271e7e244c7ad4017802e1054001802f0031005e00b803b00fe004c03a808a80330b3c0094017802e004a001c019002a0074001801b008a004c313808b0076037c673401b80260064313801d041e003403e86611e7d006610780130076006402f8575004e2ab422289c280330064331820f0026189c04f40198032011401d8573041e004c00d805f010a009c54084452145009e22381168037004c313820f001a01f41ca808911f2004a00cc03b008a004c10788ab00be15cc029807f002f189c0534013804e006400b801b00be001c009802b0066007401d80850b8628ec022402b8032005c00d805f0076178c00940278032004c04a802680370064009801b05da009a00dc00700260fcc00d864b00b5006e01d801305da00cc33180450036007c0ba401b80761f2400cc0170026105c006803b009e006c00c80551ade12447aa864b011d006601d80170026013c2e18045002e0034090801b00aa35bc01d8013009e026c6718019001a00ec35a81910fc239647aa803500e207c418984a71d55006e01d80170026013c00684170066006c75580850056170c022863f0322208c72c908300de338a015c00d0076123c052401b801a00e200bc04b002700ec0068f45002635ac00b80950105005e2868066802700347a280551e6e01ec01d891300563d1a006c45f002e00340a58d6a801b005c22f8419001a004c00c8cdf01263baa006c00d00361aec2b4801b0d7600ec03f8087001a005c22f84ef00ee00c47a380bb0922012453780f107e6158c88e8481029a3f9a018c00d009a006a017c031001d006e22f80171e56003420c800f00620202006c45f002e3cdc42d800d005e006c105800680370074022803b08be3d1c6b580bb00fe006a017c01708be0564775400d8076005c22f84190de2170c795802f1dd605b40068d6a8037123422f848b0e3a218c3cf8811104e0c740a486bb1e55005e01d86270472) (q (ReplayFast.packedGroup 4 0xc0358fc701ba105c24780070d6a413c7e1871d04a1002e0008009003a000c035862901ba002c55d850d03ee017c6d4808d0796323c6d382490c961b7404b8d8080170004004850d000601ac3148d9d1f8204047de861b0c96016c0128d13049218a436e8f7a8013000c31480dd012a028c0288f091ac6008478d81bf19ad000600180dd0816000c035800b0c5618a400480951f1e3dcc000850d063a063c119801f1b2a01fc1ad400b800a1c0c00140098006001404a86290c5600242e18f8f0e060b240fa8fb48013001404a862b0c5203741be86b51f1e1c0c164840b1b2a01ac00e801f0a1a3ed402f8dbb007a3ec40048e14800b000c22f82c90006117c006800508ce1064827862b08be18a4117806d1cfa010406e840b00f2002c042807f00be011c6ca400d800a000c314862b0d76054a002c0030c52037422f8135000a000c314862b08be000418e82210466003404d8d0a801b069c0014005863a001400186290c56037422f885b1f620b240388085001a007c02f400d800618a431581e2801718a4315845f029e3ec400e81248013192c004400788be07047c04003800e00b40cf8002800f000c02b80070296002a003c0030022221402b845f013a001c786400b8006004402b82390586221407580c10c2a003c22f84ef0c26) (ReplayFast.packedGroup 2 0x28069000202540018629000e07fc001800900d618a406e80951f423e5c2b9800b00be007c0468d8d0976340403f859e801701ac04a86291f4215cc0428a691a0200dc00a83ac800f000420b8091000a002c0008009000618a4003806f1a31001e00280030c52368c1248fb9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35779 : (runProg 6 (evenMask 217) (s35779,get4 s35779 0) p35779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h58 h67 h69 h74 h85 h101 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u122 := (R u58 Z2946 58)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5260,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R Z6434 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z7127,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5645,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6718,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2784,(R Z7370 u101 101),Z2784,Z2784⟩⟩,⟨⟨Z405,Z4779,Z405,Z405⟩,⟨Z1287,(R Z5923 u101 101),Z1287,Z1287⟩,⟨Z2133,(R Z6844 u119 119),Z2133,Z2133⟩,⟨Z3132,Z7521,Z3132,Z3132⟩⟩,⟨⟨Z599,Z5070,Z599,Z599⟩,⟨(R Z1488 u21 21),(R Z6156 u119 119),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2331,(R Z6988 u119 119),Z2331,Z2331⟩,⟨Z3392,(R Z7714 u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3663,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z923,Z5304,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),Z6532,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2554 113),Z7153,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,⟨(R u85 Z1131 85),Z5733,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1971 u101 101),Z6743,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2844,Z7410,Z2844,Z2844⟩⟩,⟨⟨(R u74 Z495 74),Z4857,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1339 74),(R Z5998 u101 101),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2202,(R Z6880 u119 119),Z2202,Z2202⟩,⟨(R u58 Z3176 58),(R Z7548 u119 119),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R Z643 u9 9),Z5129,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1521 32),Z6276,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z7017,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3443,(R Z7765 u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5479,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1775 51),(R Z6570 u101 101),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7307,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z308,Z4340,Z308,Z308⟩,⟨(R u85 Z1185 85),Z5808,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2021,Z6786,Z2021,Z2021⟩,⟨(R u58 Z2962 58),Z7444,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z517,Z4927,Z517,Z517⟩,⟨Z1398,Z6058,Z1398,Z1398⟩,⟨(R u48 Z2243 48),Z6932,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7596,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z5163,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1561 96),(R Z6334 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z7069,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,(R (R Z7814 u101 101) u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3814,Z178,Z178⟩,⟨(R u116 Z1025 116),Z5583,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1846,(R (R Z6616 u101 101) u119 119),Z1846,Z1846⟩,⟨Z2763,Z7343,Z2763,Z2763⟩⟩,⟨⟨Z353,Z4732,Z353,Z353⟩,⟨(R u96 Z1235 96),Z5843,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z6810 u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z7479 u119 119),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z545,Z5021,Z545,Z545⟩,⟨(R u96 Z1440 96),Z6114,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z6954,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,Z7688,Z3328,Z3328⟩⟩,⟨⟨Z748,Z5213,Z748,Z748⟩,⟨(R u96 Z1607 96),Z6400,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),(R Z7091 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5264,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6496,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z7132,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z258,Z3862,Z258,Z258⟩,⟨(R Z1116 u21 21),Z5658,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1927,(R Z6723 u101 101),Z1927,Z1927⟩,⟨(R u51 Z2793 51),Z7378,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4808,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1301 u81 81),Z5958,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u58 Z2139 58),Z6851,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨Z3146,(R Z7527 u119 119),Z3146,Z3146⟩⟩,⟨⟨Z616,Z5078,Z616,Z616⟩,⟨(R u85 Z1500 85),Z6240,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2340,Z6994,Z2340,Z2340⟩,⟨Z3399,(R Z7733 u101 101),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u81 81),Z5312,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6540 u101 101),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7166,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R Z294 u69 69),Z3880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1140,Z5746,Z1140,Z1140⟩,⟨(R Z1975 u101 101),Z6765,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R Z2866 u52 52),(R Z7415 u101 101),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z501 74),Z4875,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1355 u122 122),Z6010,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u123 Z2218 123),Z6888,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3207 u122 122),Z7578,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z650,Z5139,Z650,Z650⟩,⟨(R u32 Z1532 32),Z6292,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R Z7033 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3449,(R Z7775 u101 101),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z146,Z3735,Z146,Z146⟩,⟨Z992,Z5499,Z992,Z992⟩,⟨(R Z1787 u33 33),Z6576,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2712 113),Z7313,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z321,Z4452,Z321,Z321⟩,⟨(R Z1199 u119 119),Z5812,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6793,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7452,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z521,Z4942,Z521,Z521⟩,⟨Z1403,(R Z6070 u101 101),Z1403,Z1403⟩,⟨(R u48 Z2254 48),Z6937,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7601 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z703 74),Z5178,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1578 32),Z6358,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7074 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩,⟨⟨⟨Z184,Z3825,Z184,Z184⟩,⟨(R u116 Z1030 116),Z5603,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1852 116),Z6636,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2770,Z7348,Z2770,Z2770⟩⟩,⟨⟨Z377,Z4745,Z377,Z377⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z6817,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z7491,Z3052,Z3052⟩⟩,⟨⟨(R Z560 u67 67),Z5056,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1450 96),Z6130,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2305,Z6961,Z2305,Z2305⟩,⟨Z3337,(R Z7693 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z764,Z5230,Z764,Z764⟩,⟨(R u32 Z1628 32),Z6411,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),Z7098,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z894,Z5272,Z894,Z894⟩,⟨(R u96 Z1657 96),(R Z6504 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2509 113),Z7138,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R u85 Z1122 85),Z5707,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1934,Z6730,Z1934,Z1934⟩,⟨Z2797,Z7398,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),Z4829,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1306 u81 81),Z5970,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u74 Z2169 74),(R Z6858 u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3153,Z7534,Z3153,Z3153⟩⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u85 Z1506 85),Z6254,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2345 u101 101),Z7002,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3428,Z7740,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z944,Z5389,Z944,Z944⟩,⟨Z1759,Z6544,Z1759,Z1759⟩,⟨(R u116 Z2668 116),Z7296,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1155,Z5791,Z1155,Z1155⟩,⟨Z1989,Z6770,Z1989,Z1989⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7422,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R u74 Z505 74),Z4904,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1374,Z6026,Z1374,Z1374⟩,⟨(R u123 Z2225 123),(R Z6893 u101 101),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3225,Z7583,Z3225,Z3225⟩⟩,⟨⟨(R Z665 u69 69),Z5143,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1546 96),Z6310,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),Z7057,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,(R Z7787 u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z153,Z3760,Z153,Z153⟩,⟨Z1016,Z5554,Z1016,Z1016⟩,⟨(R (R Z1815 u67 67) u115 115),Z6598,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2748,Z7321,Z2748,Z2748⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R Z6798 u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 Z3029 123),(R Z7457 u119 119),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z532,Z4970,Z532,Z532⟩,⟨Z1407,Z6082,Z1407,Z1407⟩,⟨Z2266,(R Z6942 u119 119),Z2266,Z2266⟩,⟨Z3317,(R (R Z7608 u101 101) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z715 74),Z5186,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1599 96),Z6368,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z7081,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3829,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1036,Z5623,Z1036,Z1036⟩,⟨(R u116 Z1860 116),(R Z6676 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2775,(R Z7354 u101 101),Z2775,Z2775⟩⟩,⟨⟨Z382,Z4758,Z382,Z382⟩,⟨Z1254,Z5865,Z1254,Z1254⟩,⟨Z2084,Z6832,Z2084,Z2084⟩,⟨Z3105,(R Z7497 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z565,Z5062,Z565,Z565⟩,⟨(R u96 Z1457 96),(R Z6137 u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,Z6966,Z2311,Z2311⟩,⟨Z3372,Z7700,Z3372,Z3372⟩⟩,⟨⟨Z770,Z5241,Z770,Z770⟩,⟨(R u32 Z1636 32),Z6415,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),(R Z7103 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z5283,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7145 u101 101),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z269,Z3872,Z269,Z269⟩,⟨(R u85 Z1127 85),Z5724,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1966,Z6738,Z1966,Z1966⟩,⟨Z2807,(R Z7403 u101 101),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z488 74),Z4843,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1312,Z5990,Z1312,Z1312⟩,⟨(R Z2183 u122 122),(R Z6865 u119 119),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3157,(R Z7541 u101 101),Z3157,Z3157⟩⟩,⟨⟨Z638,Z5122,Z638,Z638⟩,⟨Z1511,(R Z6262 u101 101),Z1511,Z1511⟩,⟨(R u48 Z2350 48),(R Z7009 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,(R Z7747 u101 101),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u51 Z956 51),Z5459,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1763,(R Z6556 u119 119),Z1763,Z1763⟩,⟨(R u116 Z2672 116),Z7300,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z303,Z4212,Z303,Z303⟩,⟨(R Z1174 u21 21),Z5800,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1996,Z6779,Z1996,Z1996⟩,⟨(R u113 Z2937 113),Z7437,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z509 74),Z4915,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1394,Z6042,Z1394,Z1394⟩,⟨(R u123 Z2231 123),Z6918,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3250 123),(R Z7589 u101 101),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R Z670 u69 69),Z5147,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1557 96),(R Z6318 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),Z7061,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,(R (R Z7799 u101 101) u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨Z1021,Z5561,Z1021,Z1021⟩,⟨Z1822,(R Z6610 u101 101),Z1822,Z1822⟩,⟨(R (R Z2755 u50 50) u53 53),Z7325,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4696,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5831,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z6805,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3037 123),(R (R Z7464 u101 101) u119 119),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R Z538 u9 9),Z4989,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1426 32),Z6100,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6949,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,Z7617,Z3324,Z3324⟩⟩,⟨⟨Z736,Z5197,Z736,Z736⟩,⟨(R u96 Z1603 96),Z6376,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z7086,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3540⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3842,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1083 85),Z5631,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1880,Z6713,Z1880,Z1880⟩,⟨Z2780,Z7363,Z2780,Z2780⟩⟩,⟨⟨Z392,Z4773,Z392,Z392⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6839,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7514 u101 101),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u10 10),Z5066,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1472,Z6142,Z1472,Z1472⟩,⟨Z2315,Z6983,Z2315,Z2315⟩,⟨Z3384,(R Z7707 u101 101),Z3384,Z3384⟩⟩,⟨⟨Z774,Z5249,Z774,Z774⟩,⟨(R u96 Z1645 96),Z6422,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R Z7120 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5261,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R Z6436 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z7128,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,Z5646,Z1095,Z1095⟩,⟨(R (R Z1897 u33 33) u53 53),Z6720,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2785,(R Z7372 u101 101),Z2785,Z2785⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4787,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1292,Z5951,Z1292,Z1292⟩,⟨Z2134,Z6847,Z2134,Z2134⟩,⟨Z3137,Z7522,Z3137,Z3137⟩⟩,⟨⟨(R u74 Z605 74),Z5071,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1490 u21 21),Z6166,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2333,Z6991,Z2333,Z2333⟩,⟨Z3394,Z7717,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z5305,Z927,Z927⟩,⟨(R Z1734 u33 33),Z6534,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2555 113),(R Z7154 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,⟨Z1133,Z5743,Z1133,Z1133⟩,⟨(R Z1972 u101 101),(R Z6744 u119 119),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2861 u52 52),Z7412,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R u74 Z497 74),Z4858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1341 74),(R Z5999 u101 101),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2204,Z6885,Z2204,Z2204⟩,⟨Z3182,Z7551,Z3182,Z3182⟩⟩,⟨⟨(R Z644 u9 9),Z5132,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1522 32),(R Z6278 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7018 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,(R Z7769 u101 101),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5480,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1782 51),(R Z6571 u101 101),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7310,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z309,Z4352,Z309,Z309⟩,⟨(R u85 Z1186 85),Z5809,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6788,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u58 Z2965 58),(R Z7445 u101 101),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z518,Z4928,Z518,Z518⟩,⟨Z1400,Z6062,Z1400,Z1400⟩,⟨(R u48 Z2247 48),Z6933,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7597 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z694 u10 10),Z5164,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1573 32),Z6346,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z7071,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3496,(R Z7823 u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3816,Z179,Z179⟩,⟨Z1027,Z5586,Z1027,Z1027⟩,⟨(R u116 Z1847 116),(R Z6626 u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,Z7344,Z2764,Z2764⟩⟩,⟨⟨Z354,Z4739,Z354,Z354⟩,⟨(R u96 Z1236 96),Z5845,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z6811,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7482,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z554,Z5024,Z554,Z554⟩,⟨(R u96 Z1444 96),Z6116,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z6955 u119 119),Z2295,Z2295⟩,⟨Z3331,(R Z7689 u101 101),Z3331,Z3331⟩⟩,⟨⟨Z749,Z5217,Z749,Z749⟩,⟨(R u96 Z1608 96),Z6406,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),Z7094,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5265,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6498,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R Z7133 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z260,Z3863,Z260,Z260⟩,⟨(R Z1119 u21 21),Z5692,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1929,Z6724,Z1929,Z1929⟩,⟨(R u51 Z2794 51),(R Z7379 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u65 Z443 65),Z4821,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1302 u81 81),Z5960,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u58 Z2142 58),(R Z6852 u119 119),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3147,Z7530,Z3147,Z3147⟩⟩,⟨⟨Z618,Z5083,Z618,Z618⟩,⟨(R u85 Z1501 85),Z6242,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2342 u101 101),Z6996,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3424,Z7734,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u81 81),Z5353,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z6541,Z1749,Z1749⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7169 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1141,Z5749,Z1141,Z1141⟩,⟨Z1976,Z6766,Z1976,Z1976⟩,⟨(R u116 Z2878 116),Z7416,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u74 Z502 74),Z4878,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨Z2219,Z6890,Z2219,Z2219⟩,⟨Z3208,Z7579,Z3208,Z3208⟩⟩,⟨⟨Z656,Z5140,Z656,Z656⟩,⟨(R u32 Z1533 32),Z6294,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),Z7053,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,⟨(R Z1013 u52 52),Z5501,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1796,Z6584,Z1796,Z1796⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7315,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z322,Z4496,Z322,Z322⟩,⟨(R u32 Z1209 32),Z5813,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),Z6795,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7453 u101 101),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z522,Z4943,Z522,Z522⟩,⟨(R u123 Z1404 123),Z6074,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2255 48),(R Z6938 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7604,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z704 74),Z5183,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1579 32),Z6362,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7075,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R u116 Z1031 116),Z5606,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1853,(R Z6640 u119 119),Z1853,Z1853⟩,⟨Z2771,(R Z7349 u119 119),Z2771,Z2771⟩⟩,⟨⟨Z378,Z4751,Z378,Z378⟩,⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z6829,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3077 u52 52) u59 59),Z7492,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z562 u67 67),Z5057,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1451 96),Z6132,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2306,Z6962,Z2306,Z2306⟩,⟨Z3339,Z7696,Z3339,Z3339⟩⟩,⟨⟨Z765,Z5236,Z765,Z765⟩,⟨(R u32 Z1629 32),Z6412,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),(R Z7099 u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z5277,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6506,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),Z7140,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3869,Z265,Z265⟩,⟨(R u85 Z1124 85),Z5712,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1943,Z6734,Z1943,Z1943⟩,⟨(R u51 Z2804 51),Z7400,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u65 Z450 65),Z4836,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨(R u74 Z2171 74),(R (R Z6859 u101 101) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3154,(R Z7535 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z632,Z5100,Z632,Z632⟩,⟨(R u85 Z1507 85),Z6256,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2346 u101 101),Z7004,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3430,(R Z7741 u101 101),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u51 Z945 51),Z5414,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1760,Z6550,Z1760,Z1760⟩,⟨(R u116 Z2669 116),Z7297,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z299,Z4124,Z299,Z299⟩,⟨Z1166,Z5794,Z1166,Z1166⟩,⟨Z1990,Z6772,Z1990,Z1990⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7434,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u74 Z506 74),Z4910,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1385 u59 59),Z6030,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2228,Z6894,Z2228,Z2228⟩,⟨Z3226,(R Z7584 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R Z666 u69 69),Z5144,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1547 96),Z6311,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),Z7058,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,Z7790,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z155,Z3761,Z155,Z155⟩,⟨Z1017,Z5555,Z1017,Z1017⟩,⟨(R (R Z1817 u67 67) u115 115),Z6600,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2749,Z7322,Z2749,Z2749⟩⟩,⟨⟨Z336,Z4604,Z336,Z336⟩,⟨(R u32 Z1216 32),Z5819,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6799,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 Z3031 123),Z7460,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z533 u9 9),Z4979,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1419 32),Z6084,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6945,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z7611 u101 101),Z3319,Z3319⟩⟩,⟨⟨Z721,Z5189,Z721,Z721⟩,⟨(R u96 Z1600 96),(R Z6370 u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z7082,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3830,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1070 85),Z5624,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1863 116),Z6686,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2776,Z7355,Z2776,Z2776⟩⟩,⟨⟨Z383,Z4759,Z383,Z383⟩,⟨(R (R Z1275 u9 9) u17 17),Z5866,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6834,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3108,Z7500,Z3108,Z3108⟩⟩,⟨⟨(R Z586 u10 10),Z5063,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1458 96),(R Z6138 u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z6967 u119 119),Z2312,Z2312⟩,⟨Z3375,(R Z7701 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z771,Z5242,Z771,Z771⟩,⟨(R u32 Z1642 32),Z6416,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),Z7106,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,Z5287,Z920,Z920⟩,⟨Z1712,(R Z6518 u119 119),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7147 u101 101),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u85 Z1128 85),Z5727,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1967,Z6739,Z1967,Z1967⟩,⟨(R Z2811 u53 53),Z7404,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R u74 Z489 74),Z4849,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u58 Z1314 58),Z5992,(R u58 Z1314 58),(R u58 Z1314 58)⟩,⟨Z2189,Z6868,Z2189,Z2189⟩,⟨Z3158,(R (R Z7542 u101 101) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z639 u9 9),Z5125,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u85 Z1512 85),(R Z6264 u101 101),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),(R Z7011 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,Z7749,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3701,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u17 17),Z5474,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1765,Z6566,Z1765,Z1765⟩,⟨(R u116 Z2673 116),Z7302,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z304,Z4236,Z304,Z304⟩,⟨(R u85 Z1175 85),Z5801,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1997,Z6783,Z1997,Z1997⟩,⟨(R u113 Z2939 113),Z7439,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z510 74),Z4916,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u123 Z1395 123),Z6046,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u123 Z2232 123),Z6923,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3256 123),Z7590,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z671,Z5152,Z671,Z671⟩,⟨(R u96 Z1558 96),Z6322,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z7063,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R Z7802 u101 101),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3787,Z161,Z161⟩,⟨(R u116 Z1022 116),Z5562,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1843 u52 52),(R Z6612 u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7327,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4704,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1224,Z5832,Z1224,Z1224⟩,⟨(R u112 Z2061 112),Z6807,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3041 123),(R Z7467 u101 101),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z541,Z4992,Z541,Z541⟩,⟨(R u32 Z1430 32),Z6106,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6950,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R Z7623 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z737,Z5198,Z737,Z737⟩,⟨(R u96 Z1604 96),Z6384,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R Z7087 u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5636,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6715,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2781,Z7365,Z2781,Z2781⟩⟩,⟨⟨Z400,Z4774,Z400,Z400⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨Z2110,(R Z6840 u101 101),Z2110,Z2110⟩,⟨(R (R Z3126 u53 53) u57 57),Z7515,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z5067,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1478,Z6144,Z1478,Z1478⟩,⟨Z2319,(R Z6984 u101 101),Z2319,Z2319⟩,⟨Z3385,(R (R Z7708 u101 101) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z775,Z5253,Z775,Z775⟩,⟨(R u96 Z1646 96),Z6424,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z7121,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5262,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6446,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R Z7129 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1108,Z5649,Z1108,Z1108⟩,⟨Z1924,Z6721,Z1924,Z1924⟩,⟨Z2786,(R (R Z7373 u101 101) u119 119),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4789,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1296,Z5954,Z1296,Z1296⟩,⟨Z2135,(R Z6848 u101 101),Z2135,Z2135⟩,⟨Z3138,(R Z7523 u101 101),Z3138,Z3138⟩⟩,⟨⟨(R u74 Z606 74),Z5072,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u85 Z1497 85),Z6234,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2334,Z6992,Z2334,Z2334⟩,⟨Z3395,(R Z7723 u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u81 81),Z5306,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6536,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),Z7157,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1137,Z5744,Z1137,Z1137⟩,⟨(R Z1973 u101 101),Z6747,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2864,Z7413,Z2864,Z2864⟩⟩,⟨⟨(R u74 Z499 74),Z4871,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u74 Z1347 74),Z6002,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2214 u59 59),Z6886,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3194,(R Z7557 u119 119),Z3194,Z3194⟩⟩,⟨⟨Z647,Z5133,Z647,Z647⟩,⟨(R u32 Z1523 32),(R Z6280 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z7021,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,(R Z7771 u101 101),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5483,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1784 51),(R Z6572 u101 101),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7311,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z310,Z4404,Z310,Z310⟩,⟨(R u85 Z1188 85),Z5810,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2025 u101 101),(R Z6789 u119 119),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z7446,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R u123 Z1401 123),Z6064,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u48 Z2248 48),Z6935,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7598,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z697 u10 10),Z5167,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1575 32),Z6348,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),Z7072,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3498,Z7826,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,⟨(R u116 Z1028 116),Z5597,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1848,(R Z6628 u101 101),Z1848,Z1848⟩,⟨Z2768,(R Z7345 u101 101),Z2768,Z2768⟩⟩,⟨⟨Z374,Z4741,Z374,Z374⟩,⟨(R u96 Z1238 96),Z5849,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z6813,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 (R Z3050 u115 115) 123),(R Z7485 u119 119),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z557,Z5027,Z557,Z557⟩,⟨(R u96 Z1445 96),Z6118,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,Z6958,Z2302,Z2302⟩,⟨Z3333,Z7690,Z3333,Z3333⟩⟩,⟨⟨Z761,Z5225,Z761,Z761⟩,⟨Z1624,Z6409,Z1624,Z1624⟩,⟨(R u48 Z2462 48),Z7096,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5266,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6500,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2507 113),Z7136,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R Z1120 u21 21),Z5700,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1930,Z6726,Z1930,Z1930⟩,⟨Z2795,Z7382,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z4826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u81 81),Z5966,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u58 Z2144 58),Z6855,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3151,(R Z7531 u101 101),Z3151,Z3151⟩⟩,⟨⟨Z621,Z5091,Z621,Z621⟩,⟨(R u85 Z1503 85),Z6244,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2343 u101 101),(R Z6997 u119 119),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3425,Z7736,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3674,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z934 u81 81),Z5357,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1754,Z6542,Z1754,Z1754⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),Z7293,(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1147,Z5785,Z1147,Z1147⟩,⟨Z1977,Z6768,Z1977,Z1977⟩,⟨(R u116 Z2879 116),Z7418,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u74 Z503 74),Z4900,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1363,(R Z6014 u119 119),Z1363,Z1363⟩,⟨(R u123 Z2223 123),Z6891,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3210 u122 122),(R Z7580 u101 101),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z657,Z5141,Z657,Z657⟩,⟨(R u32 Z1534 32),Z6298,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),Z7054,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R Z7778 u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z149,Z3758,Z149,Z149⟩,⟨(R Z1014 u52 52),Z5505,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1812 u115 115),(R Z6586 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7316 u119 119),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z323,Z4512,Z323,Z323⟩,⟨(R u32 Z1210 32),Z5814,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6796,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u123 Z3026 123),Z7454,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z529,Z4957,Z529,Z529⟩,⟨(R u123 Z1405 123),Z6076,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2260 48),Z6939,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7605 u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z5184,Z705,Z705⟩,⟨(R u32 Z1580 32),Z6364,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7077,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,⟨(R u116 Z1034 116),Z5617,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1854 116),Z6650,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2773,Z7352,Z2773,Z2773⟩⟩,⟨⟨Z379,Z4756,Z379,Z379⟩,⟨(R u96 Z1245 96),Z5863,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,Z6830,Z2079,Z2079⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z7493 u101 101),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R Z563 u67 67),Z5058,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z6134,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,(R Z6963 u101 101),Z2308,Z2308⟩,⟨Z3352,(R Z7697 u101 101),Z3352,Z3352⟩⟩,⟨⟨Z767,Z5237,Z767,Z767⟩,⟨(R u32 Z1632 32),Z6413,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z7100,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z5279,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7141 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3870,Z267,Z267⟩,⟨(R u85 Z1125 85),Z5720,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1948,Z6735,Z1948,Z1948⟩,⟨(R u51 Z2805 51),Z7401,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u65 Z452 65),Z4839,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1309,Z5978,Z1309,Z1309⟩,⟨(R u74 Z2177 74),(R Z6862 u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3155,Z7538,Z3155,Z3155⟩⟩,⟨⟨Z633,Z5105,Z633,Z633⟩,⟨(R u85 Z1509 85),Z6258,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R Z2347 u101 101),(R Z7005 u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3432,(R Z7743 u101 101),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u51 Z946 51),Z5417,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1761,Z6552,Z1761,Z1761⟩,⟨(R u116 Z2670 116),Z7298,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z300,Z4148,Z300,Z300⟩,⟨Z1167,Z5797,Z1167,Z1167⟩,⟨Z1992,(R Z6775 u119 119),Z1992,Z1992⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7435,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u74 Z507 74),Z4911,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,⟨(R u123 Z2229 123),Z6896,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3234 u59 59),Z7587,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z668 u69 69),Z5145,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z6314,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z7059,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3458,(R Z7793 u119 119),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨Z1018,Z5557,Z1018,Z1018⟩,⟨Z1818,(R Z6602 u101 101),Z1818,Z1818⟩,⟨Z2750,Z7323,Z2750,Z2750⟩⟩,⟨⟨Z346,Z4620,Z346,Z346⟩,⟨(R u32 Z1218 32),Z5829,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z6801,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 Z3032 123),(R Z7461 u101 101),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z534 u9 9),Z4984,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1420 32),(R Z6086 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z6946,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨(R u96 Z1601 96),(R Z6372 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7084,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3534⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3831,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1072 85),Z5627,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u116 Z1864 116),Z6688,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2777,(R Z7358 u119 119),Z2777,Z2777⟩⟩,⟨⟨Z385,Z4763,Z385,Z385⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5868,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6835 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,Z7512,Z3109,Z3109⟩⟩,⟨⟨(R Z588 u10 10),Z5064,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1463,(R Z6139 u101 101),Z1463,Z1463⟩,⟨Z2313,Z6970,Z2313,Z2313⟩,⟨Z3378,Z7704,Z3378,Z3378⟩⟩,⟨⟨Z772,Z5247,Z772,Z772⟩,⟨(R u96 Z1643 96),(R Z6418 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),Z7118,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z5298,Z921,Z921⟩,⟨Z1723,(R Z6520 u119 119),Z1723,Z1723⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7148 u101 101) u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z272,Z3874,Z272,Z272⟩,⟨(R u85 Z1129 85),Z5730,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1969,(R Z6740 u101 101),Z1969,Z1969⟩,⟨Z2840,Z7406,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z491 74),Z4850,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u58 Z1316 58),Z5994,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨Z2191,(R Z6874 u119 119),Z2191,Z2191⟩,⟨(R u58 Z3163 58),(R Z7545 u101 101),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R Z640 u9 9),Z5127,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1515,Z6266,Z1515,Z1515⟩,⟨(R u48 Z2352 48),(R (R Z7012 u101 101) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,(R Z7750 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z967,Z5476,Z967,Z967⟩,⟨(R u51 Z1771 51),Z6568,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2674 116),(R Z7303 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z305,Z4284,Z305,Z305⟩,⟨(R u85 Z1177 85),Z5805,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2002,Z6784,Z2002,Z2002⟩,⟨(R u58 Z2958 58),(R Z7440 u119 119),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u74 Z511 74),Z4924,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u123 Z1396 123),Z6048,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u123 Z2235 123),Z6925,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3261 u119 119),Z7592,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z679,Z5160,Z679,Z679⟩,⟨(R u96 Z1559 96),Z6324,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7064 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,(R (R Z7808 u101 101) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3810,Z164,Z164⟩,⟨Z1023,Z5579,Z1023,Z1023⟩,⟨(R Z1844 u52 52),(R (R Z6614 u101 101) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7328 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z4708,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1229 96),Z5833,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z6808,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3044 123),Z7469,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z542,Z4993,Z542,Z542⟩,⟨(R u32 Z1431 32),Z6108,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R Z6951 u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7626,Z3326,Z3326⟩⟩,⟨⟨Z739,Z5203,Z739,Z739⟩,⟨(R u96 Z1605 96),(R Z6386 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),Z7088,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5643,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1893 u33 33),Z6716,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2782,(R Z7366 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z403,Z4775,Z403,Z403⟩,⟨Z1283,Z5879,Z1283,Z1283⟩,⟨Z2125,Z6841,Z2125,Z2125⟩,⟨(R (R Z3130 u53 53) u57 57),Z7517,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z5068,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1482,Z6152,Z1482,Z1482⟩,⟨Z2327,Z6985,Z2327,Z2327⟩,⟨Z3386,(R Z7711 u101 101),Z3386,Z3386⟩⟩,⟨⟨Z777,Z5258,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6430,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),Z7123,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3620,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5263,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6494,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),Z7130,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1114,Z5652,Z1114,Z1114⟩,⟨Z1925,Z6722,Z1925,Z1925⟩,⟨(R u51 Z2792 51),(R Z7376 u101 101),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4803,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1299,Z5956,Z1299,Z1299⟩,⟨Z2136,Z6849,Z2136,Z2136⟩,⟨Z3145,Z7524,Z3145,Z3145⟩⟩,⟨⟨(R u74 Z607 74),Z5077,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1499,Z6238,Z1499,Z1499⟩,⟨Z2337,(R Z6993 u101 101),Z2337,Z2337⟩,⟨Z3397,(R Z7729 u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3668,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z931 u81 81),Z5309,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6538 u101 101),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7163 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1138,Z5745,Z1138,Z1138⟩,⟨(R Z1974 u101 101),Z6764,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2865 u52 52),Z7414,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z500 74),Z4874,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1350 74),Z6004,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2217,Z6887,Z2217,Z2217⟩,⟨(R Z3206 u122 122),(R Z7563 u119 119),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z648,Z5138,Z648,Z648⟩,⟨(R u32 Z1531 32),Z6290,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),(R Z7027 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,(R (R Z7772 u101 101) u119 119),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨Z989,Z5489,Z989,Z989⟩,⟨(R u51 Z1785 51),Z6574,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7312 u101 101),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z320,Z4440,Z320,Z320⟩,⟨Z1191,Z5811,Z1191,Z1191⟩,⟨(R (R Z2026 u101 101) u119 119),Z6792,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R Z7449 u119 119),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z520,Z4940,Z520,Z520⟩,⟨(R u123 Z1402 123),Z6066,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u48 Z2249 48),Z6936,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7600,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z702 74),Z5173,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1576 32),Z6350,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z7073,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R Z7829 u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3823,Z183,Z183⟩,⟨Z1029,Z5600,Z1029,Z1029⟩,⟨(R u116 Z1850 116),Z6634,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2769,Z7346,Z2769,Z2769⟩⟩,⟨⟨Z375,Z4742,Z375,Z375⟩,⟨(R u96 Z1241 96),Z5852,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z6814 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7490,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨(R Z559 u67 67),Z5053,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1446 96),Z6126,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2303,Z6960,Z2303,Z2303⟩,⟨Z3335,Z7692,Z3335,Z3335⟩⟩,⟨⟨Z762,Z5226,Z762,Z762⟩,⟨(R u32 Z1627 32),Z6410,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2465 48),Z7097,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3637,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z883,Z5267,Z883,Z883⟩,⟨(R u96 Z1656 96),(R Z6502 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2508 113),(R Z7137 u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1121,Z5706,Z1121,Z1121⟩,⟨Z1931,(R Z6727 u119 119),Z1931,Z1931⟩,⟨Z2796,(R Z7394 u119 119),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1305 u81 81),Z5968,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u74 Z2166 74),(R Z6856 u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3152,Z7532,Z3152,Z3152⟩⟩,⟨⟨Z622,Z5093,Z622,Z622⟩,⟨Z1505,Z6250,Z1505,Z1505⟩,⟨Z2344,(R Z7001 u101 101),Z2344,Z2344⟩,⟨Z3427,(R Z7737 u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3675,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z936,Z5368,Z936,Z936⟩,⟨Z1755,Z6543,Z1755,Z1755⟩,⟨(R u116 Z2667 116),Z7294,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3885,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1148,Z5788,Z1148,Z1148⟩,⟨Z1984,Z6769,Z1984,Z1984⟩,⟨(R Z2890 u119 119),(R Z7419 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4903,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1372,(R Z6016 u119 119),Z1372,Z1372⟩,⟨Z2224,Z6892,Z2224,Z2224⟩,⟨Z3211,Z7581,Z3211,Z3211⟩⟩,⟨⟨Z660,Z5142,Z660,Z660⟩,⟨(R u32 Z1535 32),Z6306,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),Z7055,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,Z7781,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,⟨(R Z1015 u52 52),Z5508,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6588 u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2734,Z7319,Z2734,Z2734⟩⟩,⟨⟨Z326,Z4536,Z326,Z326⟩,⟨(R u32 Z1212 32),Z5815,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6797,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 Z3028 123),Z7456,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z531,Z4969,Z531,Z531⟩,⟨(R u123 Z1406 123),Z6081,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2261 48),Z6941,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7607 u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z714 74),Z5185,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1582 32),Z6366,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R Z7078 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,⟨(R u116 Z1035 116),Z5621,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1856 116),Z6652,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2774,Z7353,Z2774,Z2774⟩⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨(R u96 Z1247 96),Z5864,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z6831 u101 101),Z2083,Z2083⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7494,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R Z564 u67 67),Z5059,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1456 96),Z6136,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2310,Z6964,Z2310,Z2310⟩,⟨Z3359,Z7698,Z3359,Z3359⟩⟩,⟨⟨Z768,Z5239,Z768,Z768⟩,⟨(R u32 Z1633 32),Z6414,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z7102,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z5280,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6514,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z7144,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,Z3871,Z268,Z268⟩,⟨(R u85 Z1126 85),Z5723,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1950,Z6737,Z1950,Z1950⟩,⟨(R u51 Z2806 51),Z7402,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u74 Z486 74),Z4840,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u58 Z1311 58),Z5986,(R u58 Z1311 58),(R u58 Z1311 58)⟩,⟨(R u74 Z2180 74),Z6864,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3156,(R Z7539 u101 101),Z3156,Z3156⟩⟩,⟨⟨Z634,Z5110,Z634,Z634⟩,⟨(R u85 Z1510 85),Z6260,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2349 48),Z7008,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3433,(R (R Z7744 u101 101) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u51 Z954 51),Z5434,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1762,(R Z6554 u119 119),Z1762,Z1762⟩,⟨(R u116 Z2671 116),(R Z7299 u101 101),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z302,Z4172,Z302,Z302⟩,⟨(R Z1169 u21 21),Z5798,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1993,Z6778,Z1993,Z1993⟩,⟨(R u113 Z2936 113),(R Z7436 u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z508 74),Z4912,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u123 Z1390 123),Z6038,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2230,(R Z6897 u119 119),Z2230,Z2230⟩,⟨(R Z3236 u59 59),Z7588,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R Z669 u69 69),Z5146,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1556 96),Z6316,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),(R Z7060 u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,(R Z7798 u101 101),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R u116 Z1019 116),Z5558,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1819,(R Z6604 u101 101),Z1819,Z1819⟩,⟨Z2754,(R Z7324 u101 101),Z2754,Z2754⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4632,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5830,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z6802 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 Z3035 123),(R Z7463 u101 101),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z536 u9 9),Z4985,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1425 32),Z6098,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6948,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z7614 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z735,Z5196,Z735,Z735⟩,⟨(R u96 Z1602 96),Z6374,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z7085,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3832,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1077 85),Z5630,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1866,(R Z6700 u119 119),Z1866,Z1866⟩,⟨Z2778,(R Z7362 u101 101),Z2778,Z2778⟩⟩,⟨⟨Z391,Z4769,Z391,Z391⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6838,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z7513,Z3115,Z3115⟩⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨Z1466,(R Z6140 u101 101),Z1466,Z1466⟩,⟨Z2314,Z6982,Z2314,Z2314⟩,⟨Z3380,(R Z7705 u101 101),Z3380,Z3380⟩⟩,⟨⟨Z773,Z5248,Z773,Z773⟩,⟨(R u96 Z1644 96),(R Z6420 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),Z7119,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5303,Z922,Z922⟩,⟨Z1725,Z6530,Z1725,Z1725⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7151 u101 101),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨(R u85 Z1130 85),Z5731,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1970,Z6741,Z1970,Z1970⟩,⟨Z2843,(R Z7407 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z492 74),Z4854,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1336 74),(R Z5997 u101 101),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2193,Z6877,Z2193,Z2193⟩,⟨(R u58 Z3164 58),Z7547,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R Z641 u9 9),Z5128,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1519,Z6274,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z7015 u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3439,Z7753,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5478,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u51 Z1773 51),(R Z6569 u101 101),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7306,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z306,Z4296,Z306,Z306⟩,⟨Z1180,Z5807,Z1180,Z1180⟩,⟨Z2010,(R Z6785 u101 101),Z2010,Z2010⟩,⟨(R u58 Z2959 58),Z7443,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨Z2237,Z6927,Z2237,Z2237⟩,⟨Z3264,(R Z7593 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z680,Z5161,Z680,Z680⟩,⟨(R u96 Z1560 96),Z6330,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z7068,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R Z7811 u101 101),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3813,Z165,Z165⟩,⟨(R u116 Z1024 116),Z5580,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1845,(R (R Z6615 u101 101) u119 119),Z1845,Z1845⟩,⟨(R (R Z2759 u50 50) u53 53),Z7331,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4720,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5837,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z6809,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7470 u119 119),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z544,Z5007,Z544,Z544⟩,⟨(R u32 Z1432 32),Z6110,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z6952,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z7629 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z740,Z5211,Z740,Z740⟩,⟨(R u96 Z1606 96),(R Z6388 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),Z7090,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5644,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6717,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2783,Z7369,Z2783,Z2783⟩⟩,⟨⟨Z404,Z4778,Z404,Z404⟩,⟨Z1284,Z5895,Z1284,Z1284⟩,⟨Z2131,Z6843,Z2131,Z2131⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7518 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z5069,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1485,(R Z6154 u119 119),Z1485,Z1485⟩,⟨Z2328,Z6987,Z2328,Z2328⟩,⟨Z3388,Z7713,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5259,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6432,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z7124 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35779 ok35779)
