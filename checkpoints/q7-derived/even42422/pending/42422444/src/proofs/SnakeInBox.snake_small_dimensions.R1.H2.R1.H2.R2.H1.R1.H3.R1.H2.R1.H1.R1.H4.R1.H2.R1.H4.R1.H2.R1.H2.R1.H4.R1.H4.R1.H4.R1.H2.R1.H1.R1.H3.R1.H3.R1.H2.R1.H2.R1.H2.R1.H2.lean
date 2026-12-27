import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s41214 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3375425) (lf 8707809049979369701414) (lf 2113540)) (node (lf 1384489) (lf 7379454319987958022172) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 9298276018015710412876) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 8560036925811680657422) (lf 1810641) (lf 1810641))) (node (node (lf 13758603397) (lf 3506553) (lf 8781713137456840015942) (lf 13758603397)) (node (lf 97318524477583) (lf 1134993975972691998) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 747686058761961492) (lf 15906611405) (lf 15906611405)) (node (lf 1925291) (lf 8707628896098669903892) (lf 1925291) (lf 1925291))) (node (node (lf 47830836387863) (lf 7600959357463881646096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564855) (lf 7896107278036934131756) (lf 1564855) (lf 1564855)) (node (lf 64327135158341) (lf 1157532867380150308) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852433461) (lf 1044917584707518486) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861589) (lf 7822203197156533583896) (lf 12684861589) (lf 12684861589)) (node (lf 4228309039) (lf 900818889976905780) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 1044943976006484038) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3293511) (lf 7453376411968333201450) (lf 1351813)) (node (lf 1044931881915957412) (lf 918820094346887196) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502125765) (lf 9298239996915272777818) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906709733) (lf 882783600075374606) (lf 15906709733) (lf 15906709733))) (node (node (lf 1216014783430656015) (lf 878288798956634136) (lf 1071972167820623954) (lf 1216014783430656015)) (node (lf 3288719401) (lf 7822230227550390878248) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1157555956050935828) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 1044916485195890708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003801809030) (lf 5829873772398985314328) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416639129) (lf 1080958477025542188) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 1157518573862993958) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710125068344) (lf 7453232287984164061210) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191210140627843104918) (lf 7822239225953552613400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056829) (lf 900819989488533558) (lf 1056829) (lf 1056829)) (node (lf 1810525) (lf 1157552661676752978) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 8781532974780047196196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4899151877) (lf 3359067) (lf 1044928579823796266) (lf 4899151877)) (node (lf 1053944578930204810) (lf 774706005782396958) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181424653697099) (lf 725162012908371982) (lf 181424653697099) (lf 181424653697099)) (node (lf 15503777959) (lf 7748308132271480815636) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174406) (lf 1080973874818842696) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550856885) (lf 8043618178033072422952) (lf 12550856885) (lf 12550856885)) (node (lf 5436465229) (lf 1062938032812687382) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796814) (lf 8781388851895389683734) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 900815591442022446) (lf 12819325083) (lf 12819325083)) (node (lf 14564384967) (lf 882798996258062378) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025498287898684) (lf 7748515301152875118618) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1315079681179164676) (lf 900803496814116888) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 2105505) (lf 7600977402648716738632) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 7231790287708884205582) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 945846089486581796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624270987) (lf 3211631) (lf 1044942873474957380) (lf 13624270987)) (node (lf 12684992677) (lf 8043681222930297585694) (lf 12684992677) (lf 12684992677)) (node (lf 59929625469003) (lf 945844441963970574) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789159081) (lf 7453223277486374420500) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182836931263069331460) (lf 702640715162943504) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058213) (lf 9150548923247225389096) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 909815645750247450) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 765694407810039830) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 837756402579759242) (lf 8043537104443686584344) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 8855401021365870575662) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1157533969039278148) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 8560235090792355086362) (lf 3162371) (lf 3162371))) (node (node (lf 161631833489447) (lf 8855419023669752184856) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111478853765) (lf 9298276015816687157320) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 8781343811501069385742) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 8560172046994641551398) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8781695105466144456742) (lf 1138823)) (node (lf 7046766631) (lf 756690507761254428) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151111) (lf 9150666037728258162766) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 7231889366900686536718) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555354756) (lf 3391869) (lf 8707809069770579001418) (lf 918820095555354756)) (node (lf 96218744414351) (lf 9297933724652820332584) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 882794047583322132) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930605) (lf 7453367392674450538516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047977422454807) (lf 9150485859658302554128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292327) (lf 8043699245025388494892) (lf 12819292327) (lf 12819292327)) (node (lf 64327672045637) (lf 909817293339967524) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 6272631660065350516762) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044242358287) (lf 9150368770466037219352) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 8855392017465150701620) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 1157555959406379078) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 7305676355290286866468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 8781541985277836836906) (lf 13221798021)) (node (lf 1400875) (lf 1134992876461064220) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 9298276037806919712880) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 7748542316153569624078) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 900827138058944536) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703081) (lf 810740300359565352) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 1157516373765963798) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368015970476) (lf 7231817313704694988822) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851398) (lf 7600761203478323494936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622837) (lf 7379508373079091216430) (lf 16711622837) (lf 16711622837)) (node (lf 972894631594852500) (lf 1157533967026012198) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712016057) (lf 8781397861293667696666) (lf 16712016057) (lf 16712016057))) (node (node (lf 270367) (lf 9297978751853001097240) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 963870384271835190) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 115459526393938) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 8560181053094384680996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4899282961) (lf 3440993) (lf 7748524331441874059332) (lf 4899282961)) (node (lf 59926403964965) (lf 7822203200455068467230) (lf 59926403964965) (lf 59926403964965)) (node (lf 129206509478091) (lf 738678859104550926) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129453998121) (lf 7231817312605183361044) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435957263) (lf 1080980471888609364) (lf 5435957263) (lf 5435957263)) (node (lf 1523892) (lf 7896107275837910876200) (lf 1523892) (lf 1523892)) (node (lf 7583965261) (lf 88520753315862) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317645164718) (lf 7305658333195195957270) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1270046982769180699) (lf 9297870665461944008728) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1532059) (lf 918829989951537198) (lf 1532059) (lf 1532059)) (node (lf 122609976631447) (lf 909820594022334506) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720445434923434078) (lf 882790197145141274) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 99517145063557) (lf 918817895323631640) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 918844283602698312) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 6051207674188580175886) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 1071946879053185060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11611021451) (lf 3342703) (lf 7748542346939895201862) (lf 11611021451)) (node (lf 8707709976289488486564) (lf 918821193858514974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1062938032275816462) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 6272640663966070390804) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108525703317) (lf 7600770206279531741200) (lf 117108525703317) (lf 117108525703317)) (node (lf 846777897163456660) (lf 1116985075021316136) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 50033618231379) (lf 945840592800858138) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057660081) (lf 8707745990788493377558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983952621706) (lf 756688308737998872) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 9298140893534214635566) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 1157540566109143108) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 8707908122574102265882) (lf 3227907) (lf 3227907))) (node (node (lf 127005338443943) (lf 9298275989428408090648) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 9150512914241415659596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778321) (lf 7231862345302922264590) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 7453376409769309945894) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1089541) (lf 3195205) (lf 1071947978564812838) (lf 1089541)) (node (lf 101716168335525) (lf 774704906270769180) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 1135020364251758670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445732885817342951584) (lf 8707628892800135020558) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453732484) (lf 3506557) (lf 8781713139655863271498) (lf 918828892453732484)) (node (lf 131404458746023) (lf 7895990182247599030312) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 909815645347594260) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639371844329504812) (lf 7748524305053594992660) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 100615985504407) (lf 918813497277120528) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639543) (lf 9298086849239174463532) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726246480931749908) (lf 1062939682818326564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16644882614) (lf 7748371185964799000602) (lf 16644882614) (lf 16644882614))) (node (node (lf 52228882882575) (lf 7379508360984463310872) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 1080962875072053300) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 1157540566511796298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8707628904894762926116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 8707773023381373927466) (lf 11208417415)) (node (lf 163830319906859) (lf 7379454321087469649950) (lf 163830319906859) (lf 163830319906859)) (node (lf 1044949476249747652) (lf 88520619204628) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908967) (lf 8781596013080202592270) (lf 1908967) (lf 1908967))) (node (node (lf 113811198697611) (lf 878294296917508126) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 8043600163634562908200) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 1157532866440626198) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5972893719) (lf 6420178589958019465240) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 7527172397661583638574) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 1157540564095877158) (lf 48934106587159) (lf 48934106587159)) (node (lf 16913350874) (lf 7453250302382673575962) (lf 16913350874) (lf 16913350874))) (node (node (lf 1319071) (lf 7896044216647034552344) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 1135007170112225334) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1157555961688080488) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 7748542328248197529636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188989886728896516) (lf 3539297) (lf 891820486144081988) (lf 1188989886728896516)) (node (lf 11611234469) (lf 7379508364282998194206) (lf 11611234469) (lf 11611234469)) (node (lf 8634058124478226456770) (lf 765700456868823054) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361843598065704) (lf 8559982885914686996500) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 936845490254913678) (lf 5829855753602429288464) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 64325524299813) (lf 9298059825442386935848) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 747686059164614682) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 8707610882799672016918) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421711769739) (lf 6641584554839210524696) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094124077) (lf 8855364992568851546158) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 1044928582843695146) (lf 14967038151) (lf 14967038151)) (node (lf 2105473) (lf 8707755000186771390490) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631073957) (lf 8855364980474223640600) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412128261) (lf 9150539933640156676168) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054863) (lf 8781325797102559870990) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 7748398214159633039398) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13758734475) (lf 3457393) (lf 909835984165224518) (lf 13758734475)) (node (lf 25841409253391) (lf 9298086841542593069086) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980293) (lf 88520216444942) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 7748380189865518874644) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 7379454313390888255504) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579666835849238) (lf 8855220876281263800364) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1522266157846528083) (lf 1157555956453589018) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464106941382832) (lf 8707754997987748134934) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10478020867438799962132) (lf 7600833261072361553944) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12684992669) (lf 9298276001523035996206) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1157554859760517188) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 1062934182240288794) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 6420178592157042720796) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 9150539935839179931724) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 8560027918612425900046) (lf 1056857) (lf 1056857)) (node (lf 3457325) (lf 8781541983078813581350) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 2483200005) (lf 3162439) (lf 8560172049193664806954) (lf 2483200005)) (node (lf 128104984289445) (lf 819740902544556060) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528773) (lf 9150666042126304673878) (lf 4899528773) (lf 4899528773)) (node (lf 1925351) (lf 7453367389375915655182) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3506559) (lf 8781695129655400267858) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 783718702595293224) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 1044923634168954900) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 8560235087493820203028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488007) (lf 1080943083862753296) (lf 100615985488007) (lf 100615985488007)) (node (lf 8120639529) (lf 8855419034664868462636) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 1157555957124677668) (lf 121510330785989) (lf 121510330785989)) (node (lf 15436791990) (lf 738675009069023258) (lf 15436791990) (lf 15436791990))) (node (node (lf 122606218076311) (lf 9297969744653746339864) (lf 122606218076311) (lf 122606218076311)) (node (lf 860289795624386718) (lf 7896107283534492270646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120410684874907) (lf 1071967772794011722) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 7453367401470543560740) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860869) (lf 3277139) (lf 8707809052178392956970) (lf 1677860869)) (node (lf 129205167038635) (lf 8043537107742221467678) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 141303216980001) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1062927585170522126) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 107214598553654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686381) (lf 7379535391378320605224) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 1157536164975558678) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648379043718479918) (lf 7453223278585886048278) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 972865490711134356) (lf 7379409281792660979736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685107355) (lf 8043681231726390607918) (lf 12685107355) (lf 12685107355)) (node (lf 12617996333166656897094) (lf 1157554857747251238) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 15705260218) (lf 8781415875692177211418) (lf 15705260218) (lf 15705260218))) (node (node (lf 1351717) (lf 8043681219631762702360) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 9150485882748046737466) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 141303082811500) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 909817292467552292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1400971) (lf 3309929) (lf 909834884653596740) (lf 1400971)) (node (lf 15906218155) (lf 7527172388865490616350) (lf 15906218155) (lf 15906218155)) (node (lf 8634058124478159274122) (lf 891801246435426318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899593) (lf 6125057704176870785044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190542357) (lf 684626316653428752) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966136852) (lf 918826691416653864) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 882794047985975322) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 7305676347593705472022) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073885339) (lf 7527028270378879615000) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 8855392014166615818286) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 1157555957527330858) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 8560199061995336056858) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 1459212463857246212) (lf 9150548940839411433544) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6375989279) (lf 7453178238191565750286) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 765703203903062054) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11611119761) (lf 3375481) (lf 945864781184254022) (lf 11611119761)) (node (lf 34637770711055) (lf 9150666011339979096094) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432133) (lf 693635715132768276) (lf 14027432133) (lf 14027432133)) (node (lf 1958123) (lf 7231889370199221420052) (lf 1958123) (lf 1958123))) (node (node (lf 954862087250813060) (lf 7600842263873569800208) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639143) (lf 819749698637578284) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 1157516374705487908) (lf 117661972979906) (lf 117661972979906)) (node (lf 8121131093) (lf 8707773012386257649686) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361557) (lf 6862972505321892069400) (lf 10537361557) (lf 10537361557)) (node (lf 4228341815) (lf 7527172400960118521908) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 141300398456900) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 7305658340891777351716) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531660455) (lf 6346436651858344083484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167279687) (lf 9298140910026889052236) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 7231871352502177021966) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 8707773021182350671910) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 8781596026274342125606) (lf 1106053)) (node (lf 31338833174565) (lf 7600815248872875294748) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1117004866230616140) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 8707610878401625505806) (lf 2105565) (lf 2105565))) (node (node (lf 13758734469) (lf 3187075) (lf 1062958371496099910) (lf 13758734469)) (node (lf 131403519221927) (lf 6420241649148895789096) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1157516373631746068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 8781415872393642328084) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 7822320286348798918672) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 9150485875051465343020) (lf 12282290327) (lf 12282290327)) (node (lf 46734814781461) (lf 891802896977936420) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 8781713111068560949270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832345237) (lf 7895990173451506008088) (lf 14832345237) (lf 14832345237)) (node (lf 4228309023) (lf 7822338320538517733428) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 1157552660871446598) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 8781397866791225835556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3342663) (lf 7748524317148222898218) (lf 1613957)) (node (lf 1044936279962468516) (lf 981870489130188828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 1080983765792981082) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 7748524301755060109326) (lf 15638241477) (lf 15638241477))) (node (node (lf 1216014783430770703) (lf 878294296514854936) (lf 1062977063193772136) (lf 1216014783430770703)) (node (lf 3288719377) (lf 7896017203845363302440) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 141297177231380) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167116) (lf 1062930883705405460) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963857191877664902) (lf 6198808653873847435288) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622839) (lf 9298276000423524368428) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 882796797234806822) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872528070709319761976) (lf 7748380193164053757978) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8191210140627843104910) (lf 7896026202248525037592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 918834387998048310) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 1157554860700041298) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 882795694703280164) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4899282949) (lf 3318163) (lf 1062942978333311018) (lf 4899282949)) (node (lf 1053944579064422538) (lf 7379481342685233922078) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459003467) (lf 1157507577135939598) (lf 181425459003467) (lf 181425459003467)) (node (lf 1908841) (lf 6051225691885624573972) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574514024582) (lf 109964250038344) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12483739828) (lf 7527172394363048755240) (lf 12483739828) (lf 12483739828)) (node (lf 5436465225) (lf 1157554856673509398) (lf 5436465225) (lf 5436465225)) (node (lf 1080995317913796782) (lf 738672810045767702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564859) (lf 7600977388355065577518) (lf 1564859) (lf 1564859)) (node (lf 119311441649815) (lf 1157532867782803498) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 8560172040397571784730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447600132) (lf 7600977376260437671960) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9445588753034933305504) (lf 8855355999663247949896) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 7748299121773691174926) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8781695104366632828964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476885643) (lf 3244399) (lf 8781713136357328388164) (lf 11476885643)) (node (lf 130304812884133) (lf 9150485867354883948574) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052440094493458500) (lf 1157540562485264398) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835670185) (lf 7748371182666264117268) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981046451145187332) (lf 6346391609265000529936) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685058197) (lf 9150666016837537234984) (lf 12685058197) (lf 12685058197)) (node (lf 14027399313) (lf 1157536165243994138) (lf 14027399313) (lf 14027399313)) (node (lf 132507191877809) (lf 7305793441184017317910) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981871590655615114) (lf 8855193843688383250456) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 909834887673495620) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 8707809043382299934746) (lf 3187075) (lf 3187075))) (node (node (lf 161631833538599) (lf 981868290106933272) (lf 161631833538599) (lf 161631833538599)) (node (lf 125908377247941) (lf 1117002667207360584) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 693632415725469710) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 8707745999584586399782) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1044926380800540710) (lf 1597575)) (node (lf 3288670245) (lf 7379472334386467536924) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093634) (lf 9298239990318203011150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777825) (lf 7305676343195658960910) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648376964) (lf 3416479) (lf 8781596046065551425610) (lf 918828891648376964)) (node (lf 131403384971431) (lf 6641611585233067819048) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 1157532866306408468) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129722466349) (lf 7748515297854340235284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033067543) (lf 900799098767605776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12282290327) (lf 9150503889449974857772) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 1157536165915082788) (lf 64327135043605) (lf 64327135043605)) (node (lf 16711868599) (lf 7231862351899992031258) (lf 16711868599) (lf 16711868599))) (node (node (lf 34636696870927) (lf 9297942723055982067736) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341855) (lf 9298113875234985246772) (lf 8523341855) (lf 8523341855)) (node (lf 14832853195) (lf 108862456627270) (lf 14832853195) (lf 14832853195)) (node (lf 3326217) (lf 7453250307880231714852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3260747) (lf 891806192492920874) (lf 10134610055)) (node (lf 32438747504683) (lf 6346436652957855711262) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 1117024657439916144) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 8560199055398266290190) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 927848735823216664) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703057) (lf 7379517376979811090472) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 765700457405693974) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 7453178242589612261398) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 702645113209454616) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 7600869301964008489006) (lf 12416524441) (lf 12416524441)) (node (lf 990909030104334484) (lf 909818394999078950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058409375531192) (lf 747682208323780634) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270365) (lf 819738703521300504) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9150666024534118629430) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 141301337981010) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 8707755005684329529380) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899282969) (lf 3473761) (lf 8560181070686570725444) (lf 4899282969)) (node (lf 11068316686594672508964) (lf 7895990176750040891422) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 129207314784459) (lf 1157515273717448718) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 7305604288900155785236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090458612408334) (lf 131954482593904) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1523894) (lf 8043681228427855724584) (lf 1523894) (lf 1523894)) (node (lf 5436448785) (lf 141297311449110) (lf 5436448785) (lf 5436448785)) (node (lf 1076488969238724782) (lf 7453232285785140805654) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1270064574955225115) (lf 711652312464211992) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12550758555) (lf 7822347324439237607470) (lf 12550758555) (lf 12550758555)) (node (lf 14430134471) (lf 1157536166317735978) (lf 14430134471) (lf 14430134471)) (node (lf 1720445434923302974) (lf 7453376403172240179226) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 125906229469349) (lf 7822347312344609701912) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 7231799294908138962958) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 7231889380094826070054) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13758505099) (lf 3375473) (lf 8560199086184591867974) (lf 13758505099)) (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 1157554856136638478) (lf 14027432139) (lf 14027432139)) (node (lf 9150634525732254580904) (lf 7231871355800711905300) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190661) (lf 8043492064049366286352) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 1134999473530830888) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1157552657918656538) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014928) (lf 882787998121885718) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1044942876494856260) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 8781695098869074690074) (lf 3252619) (lf 3252619))) (node (node (lf 100616656707719) (lf 1116976278928293912) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 9298086866831360507980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1056863) (lf 7305649321597894688782) (lf 1056863) (lf 1056863)) (node (lf 3375405) (lf 7748524314949199642662) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 172037) (lf 3227973) (lf 7305793452179133595690) (lf 172037)) (node (lf 128104447402149) (lf 7379481341585722294300) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9298239993616737894484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 8781415869095107444750) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3359103) (lf 1062960570519355466) (lf 1171471)) (node (lf 131403384938639) (lf 8855220874082240544808) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 1157536164841340948) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788193594314162220) (lf 891794097865015316) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 118208171548823) (lf 8043708236831480463376) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 927836089694666796) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 1157554857613033508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16644751542) (lf 8560027925209495666714) (lf 16644751542) (lf 16644751542))) (node (node (lf 52231030431767) (lf 7600869289869380583448) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292335) (lf 1116991672091082804) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 1044946175029739594) (lf 14967070923) (lf 14967070923)) (node (lf 3375377) (lf 8781415881189735350308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 8781559999676346351658) (lf 13355901063)) (node (lf 163831125213227) (lf 7527028273677414498334) (lf 163831125213227) (lf 163831125213227)) (node (lf 1044953874296258756) (lf 88521021857818) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 945833994858676238) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686383) (lf 8855256902879259574312) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 891801246972297238) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574767) (lf 6272631657866327261206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107210772) (lf 6641539518842936737816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1414164371881812010) (lf 7600959373956556062766) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 48934106488855) (lf 1044926383820439590) (lf 48934106488855) (lf 48934106488855)) (node (lf 16913350842) (lf 7748398207562563272730) (lf 16913350842) (lf 16913350842))) (node (node (lf 1319069) (lf 7600959361861928157208) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 7822320309438543102010) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 127554154299496) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 8560199067492894195748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188989886728962052) (lf 3178857) (lf 7748542345840383574084) (lf 1188989886728962052)) (node (lf 130303739125925) (lf 7600869293167915466782) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043708269824413548682) (lf 1157518572252381198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608430249) (lf 8707556838504631844884) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1220629) (lf 6420151563962208682000) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 900812292907139112) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 1157516374034399258) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 8781397859094644441110) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 102815008792731) (lf 6715371531134182948888) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 14430036119) (lf 1157552658992398378) (lf 14430036119) (lf 14430036119)) (node (lf 1056895) (lf 8781541976481743814682) (lf 1056895) (lf 1056895))) (node (node (lf 1026915284316102788) (lf 9150512885654113337368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 954873080621727816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 6051225688587089690638) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 8560054953404329705510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10537279621) (lf 3482023) (lf 8560235114981610897478) (lf 10537279621)) (node (lf 61026049810471) (lf 927828393113272350) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 141296774578190) (lf 14832738507) (lf 14832738507)) (node (lf 1941739) (lf 8560036929110215540756) (lf 1941739) (lf 1941739))) (node (node (lf 810733705035423876) (lf 7527046280379342618640) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1396149973036613654) (lf 9297942734051098345516) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 120410953392339) (lf 88521021751322) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 8781541974282720559126) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10478164982626875818004) (lf 774702707247513624) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980091053) (lf 1116988373556199470) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1071964474259128388) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 1071941381495046170) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427527) (lf 7379409283991684235292) (lf 127005338427527) (lf 127005338427527)) (node (lf 1468220762757857351) (lf 9298113888429124780108) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 8707601871202370748430) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 891803993469665318) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 4630683653) (lf 3211591) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 128105521160357) (lf 7379535384781250838556) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 1080981566769725526) (lf 7047028807) (lf 7047028807)) (node (lf 1892547) (lf 7748515294555805351950) (lf 1892547) (lf 1892547))) (node (node (lf 43433863667727) (lf 3539327) (lf 1044950570056351826) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 6715425583125804515368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 1157552657516003348) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 8707809040083765051412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532423) (lf 9298275985030361579536) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639513) (lf 9298140892434703007788) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785941) (lf 90170758955044) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 7379517368183718068248) (lf 122606218076303) (lf 122606218076303)) (node (lf 516157) (lf 8043681236124437119030) (lf 516157) (lf 516157)) (node (lf 14698569883) (lf 1157555959674814538) (lf 14698569883) (lf 14698569883)) (node (lf 3490065) (lf 7748515306650433257508) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751602693) (lf 3391829) (lf 8781596028473365381162) (lf 2751602693)) (node (lf 102816082649227) (lf 9150341752166807830558) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033081294923) (lf 17247928353) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 1071934784425279502) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 927851487487967304) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 7527109343968265453608) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 945844442500841494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740299874350) (lf 7748371183765775745046) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 972878685320454294) (lf 7526983234382605828120) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548475) (lf 8855337970971087274030) (lf 1548475) (lf 1548475)) (node (lf 12617996333166656798742) (lf 1071947981584711718) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 68727329366109) (lf 765696606833295386) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29140078370853) (lf 8855337958876459368472) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 918836587021303866) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 141303217029230) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8560235096289913225252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1663115) (lf 3342697) (lf 8560235113882099269700) (lf 1663115)) (node (lf 11879686309) (lf 7600959365160463040542) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 1157533965415399438) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 6272631656766815633428) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801155093) (lf 6420169578360718196752) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 8855364989270316662824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 1157532866709061658) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107217) (lf 7453250300183650320406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102815008776331) (lf 7600815246673852039192) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 9150539919346505515054) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 93469293838378) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 8707773014585280905242) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 8043744270026546003992) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9150666034429723279432) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 7748326143371455447054) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13758603409) (lf 3408249) (lf 8707908146763358076998) (lf 13758603409)) (node (lf 61026049777679) (lf 1080950780444147742) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513101) (lf 1157509776561881108) (lf 15906513101) (lf 15906513101)) (node (lf 16040943819) (lf 7305676346494193844244) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 7895990169053459496976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639127) (lf 7379535393577343860780) (lf 12416639127) (lf 12416639127)) (node (lf 119860996235458) (lf 765702107411333156) (lf 119860996235458) (lf 119860996235458)) (node (lf 8121131061) (lf 8707809041183276679190) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186389) (lf 7379481339386699038744) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341807) (lf 7822320306140008218676) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 909835987185123398) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3449251) (lf 7453232293481722200100) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583082487942) (lf 6420223628153316507676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167328839) (lf 9150666036628746534988) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 7305658328797149446158) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 8781559997477323096102) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1138821) (lf 3440961) (lf 945847188998209574) (lf 1138821)) (node (lf 2751782949) (lf 7895963154052764991516) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497927) (lf 1135019264740130892) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 8781397854696597929998) (lf 1810593) (lf 1810593))) (node (node (lf 13758734493) (lf 3219847) (lf 1071965570750857286) (lf 13758734493)) (node (lf 131403519221903) (lf 8855211866882985787432) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 765700457271476244) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 765693308298412052) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 7896107262643771342864) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499303) (lf 900814491930394668) (lf 1499303) (lf 1499303)) (node (lf 64327135158293) (lf 1157533966891794468) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 1062931983217033238) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615939732) (lf 8043564126041450856472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341879) (lf 8855355988668131672116) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 1157554859894734918) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 747687705881919524) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8560181056392919564330) (lf 11074183301)) (node (lf 1044936280432255142) (lf 1080949680932519964) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 1117012562812010586) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 8560181040999756775438) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 878297595049787416) (lf 1071984262448529512) (lf 87420906365063)) (node (lf 3288702993) (lf 8043591156435308150824) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 738678859641421846) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 1071938082960162836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419859607) (lf 6420169582758764707864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 1116987274044571692) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 1157532867514368038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955257345633878072) (lf 8560036932408750424090) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843072142) (lf 8043600154838469885976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 927841587252805686) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1071972170840522834) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7453376408669798318116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2751668241) (lf 3375457) (lf 1071950177588068394) (lf 2751668241)) (node (lf 1417261) (lf 7527055295275178770462) (lf 1417261) (lf 1417261)) (node (lf 181425459019851) (lf 725164211931660302) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642313) (lf 6125012668180596998164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 954875284275494988) (lf 1187857) (lf 1187857)) (node (lf 12483739828) (lf 7600959370658021179432) (lf 12483739828) (lf 12483739828)) (node (lf 7583965263) (lf 1071945232067444758) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 6272640665065582018582) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738724379) (lf 8855148807692109463576) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 8855355985369596788782) (lf 12550758555) (lf 12550758555)) (node (lf 122609976631495) (lf 891806195512819754) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980484285) (lf 8707745992987516633114) (lf 16980484285) (lf 16980484285))) (node (node (lf 99517413531813) (lf 8855355973274968883224) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 9150503904843137646664) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 666610817961197582) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 1044925281288912932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 1062957271984472132) (lf 13624369291)) (node (lf 15906218149) (lf 9298059819944828796958) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 1044923633766301710) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9150666052579048063176) (lf 8781388850795878055956) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182981059645284720644) (lf 6420178585559972954128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148056213) (lf 9298239969427482083368) (lf 12148056213) (lf 12148056213)) (node (lf 16174948497) (lf 945840589646340122) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 7453367393773962166294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 981886983952629915) (lf 9150341748868272947224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 963865986225324078) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1157536168062566468) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 8781596019677272358938) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 9150666008041444212760) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 1135017065716875336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 6125057700878335901710) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 8781532975879558823974) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 8781713119864653971494) (lf 1597579)) (node (lf 7046766629) (lf 8855211860285916020764) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 1080977168723214414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105553) (lf 7453250295785603809294) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732490) (lf 3441021) (lf 8781695125257353756746) (lf 918828892453732490)) (node (lf 131404458746027) (lf 7379481348182792060968) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556295) (lf 891801246838079508) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 8781532965983954173972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 8855355968876922372112) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1515577) (lf 918828890439909420) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1044925284308811812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15503909047) (lf 7305649328194964455450) (lf 15503909047) (lf 15503909047))) (node (node (lf 52228882915343) (lf 783709906502271000) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325111) (lf 9150666023434607001652) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 141300532674630) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7748398213060121411620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 7748542331546732412970) (lf 11208351879)) (node (lf 1342104577880981547) (lf 6420223629252828135454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8560262142083443769540) (lf 1135039055949430896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062977070777794724) (lf 8560235084195285319694) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 113811198713999) (lf 878294296783290396) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 7822239234749645635624) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 1157518572789252118) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007367613317292) (lf 8707556839604143472662) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677910037) (lf 6198817661073102192664) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 8043591159733843034158) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573102740) (lf 1157536166049300518) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16980336827) (lf 7231889373497756303386) (lf 16980336827) (lf 16980336827))) (node (node (lf 270361) (lf 7379535382582227583000) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 1080963974583681078) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1157554862176436328) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 8781541981979301953572) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188972293469110276) (lf 3490145) (lf 8707755023276515573828) (lf 1188972293469110276)) (node (lf 11068532865974057410596) (lf 8043564129339985739806) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 120410282221707) (lf 747686058359308302) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098120) (lf 7453178241490100633620) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 11879456911) (lf 136352529105016) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 8855337967672552390696) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 738678859909857306) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7748380190965030502422) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834273307) (lf 6346436649659320827928) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548349) (lf 7896134300734210031662) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 945849391041364010) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002892771967038) (lf 7748524308352129875994) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 125906229502117) (lf 7896134288639582126104) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 9150512912042392404040) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 8559964868217642598414) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 7305676356389798494246) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11611119755) (lf 3408241) (lf 8707773038774536716358) (lf 11611119755)) (node (lf 26941189349415) (lf 8855364983772758523934) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849541) (lf 1071945231530573838) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579047833768) (lf 7305658332095684329492) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117110136316053) (lf 711647914417700880) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 7527055302971760164908) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 1157554856941944858) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014896) (lf 7453376400973216923670) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537051025429) (lf 7379472332187444281368) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1157552660737228868) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1044919783730774042) (lf 3260675) (lf 3260675))) (node (node (lf 127005875314855) (lf 1134990677437808664) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 8043735291414593568844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761937) (lf 7453223274187839537166) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 8560181054193896308774) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 303109) (lf 3293509) (lf 7453367404769078444074) (lf 303109)) (node (lf 128104984289447) (lf 7600842270470639566876) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 1080980467258097748) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 765690009763528718) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3383707) (lf 1071967769774112842) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 9150368779262130241576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 945844442366623764) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441399271468) (lf 7748542319452104507412) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 100615582834823) (lf 8855364976076177129488) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639541) (lf 954857687458938924) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1071946882073083940) (lf 119311307530437) (lf 119311307530437)) (node (lf 136354878636214) (lf 8707601877799440515098) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 86441664369572614550798350) (lf 7822230218754297856024) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 1135006070600597556) (lf 12819292319) (lf 12819292319)) (node (lf 14967070875) (lf 1157552661139882058) (lf 14967070875) (lf 14967070875)) (node (lf 3408145) (lf 765702104391434276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 909820591002435626) (lf 13356032135)) (node (lf 163831125229611) (lf 7600815249972386922526) (lf 163831125229611) (lf 163831125229611)) (node (lf 1044953874766045382) (lf 141302814277665) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638257831) (lf 8781695092272004923406) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 900827139132686376) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 9150404808059149271080) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 1157533965952270358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 7231862349700968775702) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307280507029) (lf 6715326495137909162008) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414164371881811994) (lf 7822320302841473335342) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 52232641470487) (lf 1157552658723962918) (lf 52232641470487) (lf 52232641470487)) (node (lf 16913219770) (lf 8560054946807259938842) (lf 16913219770) (lf 16913219770))) (node (node (lf 1319065) (lf 7822320290746845429784) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 7896107285733515526202) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 141302814376040) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 8707773020082839044132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171595) (lf 3211625) (lf 8707773037675025088580) (lf 1171595)) (node (lf 12684992683) (lf 819742002056183838) (lf 12684992683) (lf 12684992683)) (node (lf 8634004080183119200394) (lf 882794047180668942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 8781343814799604269076) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944596496389) (lf 7379382255796850196496) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363464596172608667668) (lf 8855355982071061905448) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448521) (lf 765700457674129434) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 747680009300525078) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194837147) (lf 6862945483724127797272) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 1157554858015686698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056893) (lf 891797396399898650) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682362613892) (lf 9298086838244058185752) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459208065542299652) (lf 8043744296414825070664) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054815) (lf 7231817309306648477710) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 8707628905994274553894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11611021445) (lf 3506545) (lf 8707809067571555745862) (lf 11611021445)) (node (lf 34637770743823) (lf 8043735266125826129950) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906480331) (lf 725162013311025172) (lf 15906480331) (lf 15906480331)) (node (lf 15906726091) (lf 8781397857995132813332) (lf 15906726091) (lf 15906726091))) (node (node (lf 954848893111279748) (lf 774698309201002512) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639143) (lf 783720901618548780) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 141297579884570) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 958547) (lf 891795197376643094) (lf 958547) (lf 958547))) (node (node (lf 10478164998020239958042) (lf 6641611576436974796824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091037) (lf 1135002772065714222) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1157555959272161348) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 6272640672762163413028) (lf 3326211) (lf 3326211))) (node (node (lf 127005875298439) (lf 8043492070646436053020) (lf 127005875298439) (lf 127005875298439)) (node (lf 1468220762757857351) (lf 954875279644983372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 8781388847497343172622) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 7748542329347709157414) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 4630814725) (lf 3227975) (lf 8781532978078582079530) (lf 4630814725)) (node (lf 828759099802173604) (lf 9150485866255372320796) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047028805) (lf 1117010363788755030) (lf 7047028805) (lf 7047028805)) (node (lf 1925315) (lf 8560172033800502018062) (lf 1925315) (lf 1925315))) (node (node (lf 1215997190170869775) (lf 900827137522073616) (lf 8781713144053909782610) (lf 1215997190170869775)) (node (lf 8781505959783715618958) (lf 7379508369780556333096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 1157554856539291668) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590605) (lf 8781596016378737475604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 1116971880881782800) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 9150666019036560490540) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 141298250973220) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077785) (lf 7231871359099246788634) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7010483411371519295630) (lf 7527091320773662916632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516153) (lf 8855337975369133785142) (lf 516153) (lf 516153)) (node (lf 14698504347) (lf 111061479882826) (lf 14698504347) (lf 14698504347)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899086341) (lf 3424597) (lf 945849388021465130) (lf 4899086341)) (node (lf 1053944579064430763) (lf 7379472335485979164702) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486237360290627659) (lf 725160913396727822) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1892551) (lf 6124994653782087483412) (lf 1892551) (lf 1892551))) (node (node (lf 7600842263877932630150) (lf 954873085252239432) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 7822257249148155150376) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 1044923634303172630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 8560027923010472411158) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 972878685320454292) (lf 7600770210677578252312) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107371) (lf 9150485876150976970798) (lf 12685107371) (lf 12685107371)) (node (lf 119311441748167) (lf 1157555957258895398) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 7305793443383040573466) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1315079681447624741) (lf 9150485864056349065240) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 1080966173606936634) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 6051198666989325418510) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 8707809048879858073636) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403045515) (lf 3178861) (lf 8781596042767016542276) (lf 10403045515)) (node (lf 130304007577765) (lf 7822320294045380313118) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 909815644944941070) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 7231862348601457147924) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509573) (lf 7379400270195359711248) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416622757) (lf 9150512894450206359592) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 891801247240732698) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 7748398205363540017174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073901723) (lf 7822176175558769311768) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 9298113871936450363438) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 141298653626410) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 8781559990880253329434) (lf 2105593) (lf 2105593))) (node (node (lf 1324087980348211239) (lf 9150548914451132366872) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 9298239987019668127816) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 8559982882616152113166) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 7453367402570055188518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13758734481) (lf 3424633) (lf 8781695123058330501190) (lf 13758734481)) (node (lf 97318524510375) (lf 9298275992726942973982) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738501) (lf 738678859507204116) (lf 14832738501) (lf 14832738501)) (node (lf 16040943787) (lf 7453250299084138692628) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 8043564121643404345360) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 7527172396562072010796) (lf 12819292327) (lf 12819292327)) (node (lf 119861130453186) (lf 1157518573728776228) (lf 119861130453186) (lf 119861130453186)) (node (lf 8389566549) (lf 8781596017478249103382) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684861595) (lf 7527055291976643887128) (lf 12684861595) (lf 12684861595)) (node (lf 4228341791) (lf 7896107282434980642868) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1157536168196784198) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7748380198661611896868) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981128999046) (lf 6641584557038233780252) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393167559) (lf 9298239989218691383372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 7453232281387094294542) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 909818391979180070) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1597573) (lf 3473729) (lf 8707908129171172032550) (lf 1597573)) (node (lf 57727112241189) (lf 9150341751067296202780) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 8043744299713359953998) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777873) (lf 747675611254013966) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479498884) (lf 3375485) (lf 8560235117180634153034) (lf 774704907479498884)) (node (lf 105015105904807) (lf 9150359772062875484200) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139655) (lf 1157518572655034388) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 7305793440084505690132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252030385236410391) (lf 8043681215233716191248) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1499287) (lf 7600977387255553949740) (lf 1499287) (lf 1499287)) (node (lf 64327403610181) (lf 909817295487451172) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 6125057707475405668378) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 8855220865286147522584) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 918833288486420532) (lf 4228243487) (lf 4228243487)) (node (lf 14832853203) (lf 1071965573770756166) (lf 14832853203) (lf 14832853203)) (node (lf 3211529) (lf 7231889378995314442276) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8707755008982864412714) (lf 13221666949)) (node (lf 1044936280432255140) (lf 1116978477951549468) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107668906183) (lf 1135026961321525338) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 8707754993589701623822) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 878300893584719896) (lf 1071986461471785068) (lf 96216999387271)) (node (lf 7583703085) (lf 9150395800859894513704) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 747686058896179222) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 6051225692985136201750) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386017198214) (lf 7379400274593406222360) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 1135001672554086444) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217428) (lf 891803996489564198) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712016089) (lf 8707610884998695272474) (lf 16712016089) (lf 16712016089))) (node (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 954863185017077814) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1157555960211685458) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7748524313849688014884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899151889) (lf 3408225) (lf 7453376426261984362564) (lf 4899151889)) (node (lf 33538124898341) (lf 7600842271570151194654) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 1157509776159227918) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 6272586620770541846548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473615) (lf 112163273293900) (lf 3288473615) (lf 3288473615)) (node (lf 1491124) (lf 7822320299542938452008) (lf 1491124) (lf 1491124)) (node (lf 5436465169) (lf 1157555956185153558) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 7231871356900223533078) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50031738740763) (lf 9150296712871999160344) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532075) (lf 9150503890549486485550) (lf 1532075) (lf 1532075)) (node (lf 14967038163) (lf 1157533967294447658) (lf 14967038163) (lf 14967038163)) (node (lf 1153060608667254972) (lf 8781532969282489057306) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 125905692598437) (lf 9298077831044803428376) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 5682272792713718054926) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 1062939679798427684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624500363) (lf 3309935) (lf 1071964471239229508) (lf 13624500363)) (node (lf 15906349229) (lf 900806795349000222) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504260) (lf 1157552657113350158) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9150666052579048063144) (lf 738671710534139924) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 99516339658901) (lf 7379409277394614468624) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 1080956278002286632) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 945844442769276954) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 7748515298953851863062) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983818403978) (lf 9297915701458217795608) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 9150566940944269787182) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 945863684692525124) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 945840591928442906) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 1080947481909264408) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 8855365009061525962828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 6272631653468280750094) (lf 14966972575) (lf 14966972575)) (node (lf 3309867) (lf 882796794214907942) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 106661890015364) (lf 3178821) (lf 1062940779310055462) (lf 106661890015364)) (node (lf 97318121824421) (lf 9297933718055750565916) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 1117005965742243918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1712289) (lf 7748398200965493506062) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453683332) (lf 3473789) (lf 1044946172009840714) (lf 918828892453683332)) (node (lf 131403384971407) (lf 7600842277067709333544) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 1157533965818052628) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868428) (lf 882786898610257940) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87421443301511) (lf 9298077826646756917264) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 8855364991469339918380) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 1157552658589745188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16644882646) (lf 7453223280784909303834) (lf 16644882646) (lf 16644882646))) (node (node (lf 34636696838159) (lf 6715425574329711493144) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 14967070931) (lf 945866983227408458) (lf 14967070931) (lf 14967070931)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8560199070791429079082) (lf 13355835527)) (node (lf 1342104577880981547) (lf 6641584558137745408030) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819716) (lf 1135043453995942008) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040927463) (lf 8707809036785230168078) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 900827138327379996) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 7896026211044618059816) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 882794047717539862) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 8781343815899115896854) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 6346391613663047041048) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 819750798149206062) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 945847192018108454) (lf 1761367) (lf 1761367)) (node (lf 15772377275) (lf 7305676349792728727578) (lf 15772377275) (lf 15772377275))) (node (node (lf 270353) (lf 7600896311467144855576) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 1116992771602710582) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1071984265468428392) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 891802893958037540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989885655154692) (lf 3514795) (lf 8781541999571487998020) (lf 1188989885655154692)) (node (lf 11879686315) (lf 8855220868584682405918) (lf 11879686315) (lf 11879686315)) (node (lf 120410416439435) (lf 1157516373229092878) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621357445551554600) (lf 7748326146669990330388) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14026940559) (lf 138551552360572) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864341) (lf 9150485872852442087464) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 1157515274522755098) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946281) (lf 8560036930209727168534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270064576834289691) (lf 6420223625954293252120) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124085) (lf 8043708253324154880046) (lf 4094124085) (lf 4094124085)) (node (lf 14430134423) (lf 1157540564364312618) (lf 14430134423) (lf 14430134423)) (node (lf 14093889002892771967038) (lf 8560181047596826542106) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 810742502202318980) (lf 8043708241229526974488) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 927851482857455688) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 8707538820807587446798) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 7453250308979743342630) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13758603403) (lf 3441009) (lf 8781560015069509140550) (lf 13758603403)) (node (lf 34637770743847) (lf 9150512888952648220702) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 1157555955648282638) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052578913616040) (lf 7453232284685629177876) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117110136348821) (lf 6346436645261274316816) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7600842279266732589100) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 1071945232335880218) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 7748524306153106620438) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 51129237069845) (lf 7527046284777389129752) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 1080959576537169966) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 1062957275004371012) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 8781713113267584204826) (lf 3285391) (lf 3285391))) (node (node (lf 127004935774343) (lf 6198817663272125448220) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 7748371179367729233934) (lf 1056861) (lf 1056861)) (node (lf 3440941) (lf 8707755006783841157158) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 565253) (lf 3342661) (lf 7748515309948968140842) (lf 565253)) (node (lf 128105521160359) (lf 7379517370382741323804) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 1135023662786642004) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 7305793436785970806798) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3441023) (lf 8707908153360427843666) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 9297942731852075089960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 1157540562887917588) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307900154029) (lf 909808496374530068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879239) (lf 8043744265628499492880) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825541145) (lf 963864886713696300) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530389) (lf 1071946879925600292) (lf 119311307530389) (lf 119311307530389)) (node (lf 136354878636214) (lf 8781388854094412939290) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 86441664369572614550765582) (lf 7896017195049270280216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 7822320307239519846454) (lf 12819226783) (lf 12819226783)) (node (lf 14698569931) (lf 1157554860163170378) (lf 14698569931) (lf 14698569931)) (node (lf 3440913) (lf 7305793448880598712356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 891803995751956615) (lf 3227987) (lf 8560235099588448108586) (lf 891803995751956615)) (node (lf 102816082665643) (lf 7822176178857304195102) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045380) (lf 141303082745889) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1958119) (lf 1044913186661007374) (lf 1958119) (lf 1958119))) (node (node (lf 113811198697607) (lf 900827139535339566) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686289) (lf 819747499614322728) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 909815645481811990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 7305649325995941199894) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 828750302635278484) (lf 6862900447727854010392) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107371) (lf 7896107279136445759534) (lf 12685107371) (lf 12685107371)) (node (lf 47834326425623) (lf 1062940782329954342) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554170359994) (lf 8707628899397204787226) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1319057) (lf 7896107267041817853976) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 8043681238323460374586) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1157555961956515948) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 8781559996377811468324) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1269899) (lf 3228009) (lf 8781560013969997512772) (lf 1269899)) (node (lf 130304812884139) (lf 7379535385880762466334) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634058123378647646346) (lf 1157532865903755278) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789388489) (lf 693635714260353044) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004497941) (lf 7600743184681767469072) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716799950966136868) (lf 9298077839840896450600) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 1157518573057687578) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 7231889371298733047830) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603019) (lf 7379454317788934766616) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094074925) (lf 927837189206294574) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 1071950180607967274) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 7748542322750639390746) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682631049348) (lf 927825094578389016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463588810756) (lf 8855401035659521736776) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604047) (lf 7305604285601620901902) (lf 8523604047) (lf 8523604047)) (node (lf 3227943) (lf 8781415882289246978086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758505093) (lf 3252619) (lf 8781596043866528170054) (lf 13758505093)) (node (lf 61026049810447) (lf 954849990877544478) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323589) (lf 725164212334313492) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 747678909788897300) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087519273109) (lf 7379481334988652527632) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515703) (lf 7822230229749414133804) (lf 1515703) (lf 1515703)) (node (lf 981902380739748034) (lf 747687708901818404) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8389599349) (lf 8560199059796312801302) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164998020239958036) (lf 6715398552731947221016) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564735) (lf 819754096684089396) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 107762944999492) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 7231871364596804927524) (lf 3350935) (lf 3350935))) (node (node (lf 819750800968704134) (lf 711654511487467548) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179225630408775) (lf 8855419052257054507084) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 738668411999256590) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 8560199068592405823526) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1220741) (lf 3260743) (lf 882798993238163498) (lf 1220741)) (node (lf 8560118009301034123428) (lf 900805695837372444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 1135024762298269782) (lf 114912455614661) (lf 114912455614661)) (node (lf 128658297356482) (lf 8781532962685419290638) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 1216014782356914191) (lf 954870333050617872) (lf 1062964968565866578) (lf 1216014782356914191)) (node (lf 8781505959233624260750) (lf 7600869298665473605672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 1071945231933227028) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 8781695095570539806740) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145159) (lf 1134986279391297552) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639145) (lf 9298239971626505338924) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 765703206922960934) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305946681) (lf 7305658335394219212826) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191075032088930599054) (lf 7600878297068635340824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516145) (lf 9150485880549023481910) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 141300801110090) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668229) (lf 3359063) (lf 8707908131370195288106) (lf 2751668229)) (node (lf 1053937981860438154) (lf 7600833264370896437278) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1486237360290627659) (lf 1157506477624295438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1892519) (lf 6272568606372032331796) (lf 1892519) (lf 1892519))) (node (node (lf 7600842271574581174410) (lf 963880284506996808) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686353) (lf 7896044225443127574568) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1157552657650221078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407143362735) (lf 8707601875600417259542) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 1269787) (lf 1269787)) (node (lf 12819325099) (lf 9298059828740921819182) (lf 12819325099) (lf 12819325099)) (node (lf 14564384979) (lf 141298385190950) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025498824769596) (lf 7453367395972985421850) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1315075283132653572) (lf 9298059816646293913624) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105521) (lf 1135009369135480890) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 6124985643284297842702) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 8781596025174830497828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476787339) (lf 3244397) (lf 8781695121958818873412) (lf 11476787339)) (node (lf 15906250925) (lf 7896107270340352737310) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 1157536164438687758) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 7305649324896429572116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622741) (lf 8855401018067335692328) (lf 12416622741) (lf 12416622741)) (node (lf 14027432081) (lf 1157533966220705818) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 8781415873493153955862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120409073868939) (lf 7895963151853741735960) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 954858786970566702) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 891820489163980868) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 909811794909413402) (lf 2105585) (lf 2105585))) (node (node (lf 161631296618535) (lf 963853891597418520) (lf 161631296618535) (lf 161631296618535)) (node (lf 112713432342661) (lf 1080973870188331080) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 8707556835206096961550) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 7748515307749944885286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11611119749) (lf 3449251) (lf 1044943972986585158) (lf 11611119749)) (node (lf 131403519221931) (lf 1116979577463177246) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906480325) (lf 1157515274120101908) (lf 15906480325) (lf 15906480325)) (node (lf 1925323) (lf 7748398204264028389396) (lf 1925323) (lf 1925323))) (node (node (lf 30238650343447) (lf 819734305474789392) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292311) (lf 7822320301741961707564) (lf 12819292311) (lf 12819292311)) (node (lf 1744981) (lf 882795697723179044) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8781695096670051434518) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345243) (lf 7600842268271616311320) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 8043681235024925491252) (lf 8523341883) (lf 8523341883)) (node (lf 50033349713947) (lf 1157540566243360838) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 6715371533333206204444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 1080976069211586636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 7748380186566983991310) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 8560235097389424853030) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p41214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c22f863d0c6235d421a83e8a19b015405e421f8796180c1e083b5219a08cc3f38773105a110c22f821f1aea09c401183ed18de147402a8185011d433630183c1076a092468c802103ae074c1728201030a023c02a8c6f04e22a1487450b79b36184c0ec875f0eb6183430183bf0776116c221882d0ee61f9c11982450d4a36dc24190d10046074c3188224970b074430983310afa1d7c3ad8b850d461a9422d857d06622e14866876b0fae42dc2be845b217a1f9c3b9882d088609cc31881df04ca441285bc331219a1dac40e81d90eba352c221882f0eee18f46a3848d07f614bc38982eb058242da873c01d037d43363f18829217a110c6a54b8583b20eb41df82970ebe1d743ad860d0bf618f431884b5170a352c6aa8d471aba354c24686cf181242ce37b8c0a970b09cc85e87e70ee620b45c290b31b0636145ad8d8c970b365c6cf8d9516b71b3c8724af380aa43b2576cb5d0889087e3af875b21ce2bca0e8c3ad03b20efc14b8331079615f43af875d0c1a180c30f81d1219a087c312862309062d6c5768b852212355467e8d5d082a117c00e866d08860804407c8250ec61f1c40781c10e020f62576c3b5077e09a43af875b1a96365c5768d0aa2132e146aa8cfd08be007422190f507a92e1685e8b8521771f9c5aec84310592d6e1da83bf04d21d7c3ad8d431ae23404576c27315d9087e86681d9075a0efc14b857d043e2d7485d827316b63472882cd0b040e36525c2c443088a117c8824b5d8afa18ac5c28273217a1f9c3b9882d16b6367c6dc8d7908be110a5adc75d0eb62d6c5b886f90e1e13cc5ae4b5b8eba1bdc37e870f09e62d6a872c75f0eba1d6c8724b858c061834241875f0eba1d6c6a58d551aa635746a186cf08be2a665fe8a978dee2fea10fd0cd07961d7c3ae875b0c1a180c10f862b09062a5c6a58d551aa635746a186cf08be2ff45fd8ad50e0a072c5c24a9784e642f43f08a858ece1f540ef421f83b20eb41df82970ebe1d6c1dd83b504d2087c5428273217a2a4c54b8a9915061f9c35886890ee6365c4168444950b0eec1df81d9043e0ed413483ad052e1d7c3ad860d0c0617ec6aa8d530d9e2b9c5728a8515261a3413d86b715aa314c56d84830046015425a90ed805e003a866c1d9077e1d7430686090bf60eec31386290c42087c38890f705d612d421690cd1a96350c85d8d531a8e123420b8ac49a3b34741038db483bb1d9c3ea81dc95c71d7c3ae8ae915c61acc54a41d18796187c0ec83bf0776074431386290c4236ec68c821f1b62081c87b8db11aea1d743ad860d0c1236242168417159e2b443828a9d05821c420e8cd591b360cc41e5857d0eba36dc387871121ee13cc17582c103a2110c4138829105a1d9c3b587730faa1da43f381e1000243441198201002209140e741d18c1a182422d845f1aea188c011843507cd01063ad86730cfe1a040e887350082180c2fd859f0afa18648768d551b6e09cc8828445104e441e3b387d521d743ac1655105891a43dc6c250ed8082180c2fd859f0afa18643ae90ed1ab21c3c87b852f1a8e440e2469101888a43fe1fd90fda1ba209a87dc44307b243d641290f39106203a876c0410c0617ec2cf857d03b20eb41df82970c3a186430a90ed21e243cc22188270ece1f5487a50f980360f6287bc75d0a961c3a87ac75f0eba07841008667041236c2879c75d08b6117c6ba802307da13cc38750f185d60b2a876c57d21da0b2a877c245046143b613990e90ece1f54875c2eb03c543a63f088270462110c873c75f0eb61a2c3468b6c8083180c2fd859f0c321d746a58d9b04e61c3c388854f0a9614bc1758cb91afa078c3ea87d90fb61d9c3b787730eca1e9c4108001021601041fc4aed84922bb4579caf30d0e2bc20e8c6810cfe19cc30c875d0e5e074438850e596d61bdc5b650e38056003a870c1c121bf000486cc7c711061d82868d0bd0466092468c50b180aa003a678c45f07b12cb600c81c283a30cc430c861505d60b040e88cd719e243620e8c75d03b20eb4387852f05d60efc14b81d12162152c86782351aba352c6a7857f1659433e17590c8a163434486787730fce08d20e8c75d0e1e14bc86f82731b6e42c486887730fb61f9c0f082330402091412481d11a3142c6139875d1b761c3c2a586f52161437e2978d5d219e152c37a8d4ea19f35643af875d21a2351c3b990cf0fb60fec0f0881b04021d9c33387652176000400881d4a1bb221440d4cf199e209cc66b50db90ee1f8a86cd0c904692cae3ae875b16562d4c3828b54a1af36346cf848d1b7543561838554a1a7153427e4b6796ce36425b4c68b0d1a3082596c75d0eb62cb25b3c6f51b3d2cb65b38b690e0a2cb2868d0d11a8e43346c450d190421d7c3ae83fb07f2105433290cf083636c2867c48d1a96433613990cba17a43260f190c78fc2431644287d4a18712341fd50c1998e09cc65650bf8ebe0a2c36150bd84e608d285bc6130c3218c431b90b6a17309cc0f150b78fd21f7485b90b903c6078485d82731b62081c68c50bb9aa6081c67e50b98ebe1d6c6908cf90466091412486a51a7142de3f487dd0eea42dc69082330002091400881d6a16f0784100802103a942d66a982731b6142ce2468444a1631d7485590af860a42b631f8710a157369c1398d30a153183430483fd0859) (ReplayFast.packedGroup 6 0xbac27e82c71f1a453e1728e7e8b0300e40ec803d018a0044044845b10ba16048a5c3f71f3f206c741c767104e1102740c6370e3121763408e808b03005c2c09013202e1f661e3854b09f9160622d80fd0026005400883c50882209c3b387a3021214bc2c085390be318f42f7c037001d16061e283e30c5613d47c64539878a187c33c8e8322e640ea199c26b0b0205ac00b801500220ccc1fb885d0a72021c04485ef04a23e7c2258e808bdf17c41e3863d0fb2112c23884470d964072199c0131036207c3b3876f0f661e9c0a7810706a60ccc2f78777912a1ff22e8c3cb22e516062d2857d02d6004c00b8015002214e41fb88230eee1ea408481070b9214dc8b685810742210444a85ee8a73217404380890a7209447cf84710d063e5c1e385d108b13e7e7db867d1d030d1c121453990ba17c41e3863d0fb211c429c86928fb340cc7c587d920292176006805900b640848198f8b202a18f43ecc62b0bd719e430f45d188e212947d04539894a4072176c03b031245dc8b4857d007600e40c4914b05d6454c0b580c50026005c00a8011090a0bb47cf848f0afe077c3ec876f0f4e0424297885d0012003402c85d1012214e42f545d18ba21a54809485d810e217412882590d2a3eaa42ec5eb0d2b18f438c45eb9f12099481345d188fe40e48b98e8085db00ec8ac82ed06c20e848b48015002606bc0639153007600e40c4914b22f2174421d86948ba3169400a8013035e031c01d8039229645e40b581df090a00e406481af018a005c00887d90ede1e9c084852f0ba217ac8b346938cfe11622f8d01308e240822f5c009001a016402d90210a7318f420942eda2d2169400a8013035e031c8a9803b007206248a5917905de0bb40b591810bde05dc3c187bd0f8220fc3bc877d100620cc8b1803b031245dc3ac85f10bd600ec01c8189019203140098017002a00448c591570ec621743498f9f0a72453c0844539891e15fc29c518b8876118a8bbc0a320631e3c3b587d703bd3e7e8bb8087011240c412882591f3e11c47da517780b2016c8bb8f8b05ca39f2205c3c70815461e33c86c0a2d300ec0c4918722d1462643987c0a30f00ec01c914b22a30bac8a851858ea6175c3a75169a2d2053a8c1c7530e9d17be3dd88010bdd46063aa85b1074605dc401917f91161ef28bec7590daa45ee1d1887110e6201a8bcc35d04961fb43f887790efa200c3e085ef8bde458a818d03104ca11d47c55031a06211c480d517780b2016c7c59015206218ac8bac26503ad45ce28e84faa2e3053c3da876f105611128b7c88b10d945b629b85330b0245ae2f98841112a21128b3d167011117462e8848f0a6617cc42387791062118c34a5169950a1eca8b3c45b0d29459602c8251010d458e17682ef07454586441885ca2bf42ec2215153a2a600ec8aec27122b72a143f08230a2a700ec01c818904e2452c17782ed02d6031c0d780c500260054008824506ba454c0bb87bd0f821de43be88030fe20e8c12687550eb2024422d868f22b321743b191578fa6077a8aac2e503ad454e0c48039007609c48a582eb0b4a077c3ea87670f66053c8a8c3310595453e3d3876f0fb2077a8a6c7f50fee1de43bd88030f7e0e8c2f7c5ef02ed452e0ed8107228f1f6489bc8650f4d02c6139827b18a501060ec875f0eb6180c2fd83bf075a010433c87310e6615f41988347226e1b04361848504d60a5405880b70956167c1e5800f0022451a60ccc1907ed45264218820a28f450c6a59145970a11128a1d13504691da63b48000a28309c411a513fa1a21f4a89ec055221507463af875d03a144ee3bb87e8a2731ddc40b51378c6e010289ac7e7226700043b8c7730ee144c6222912fa17608d2896c7770fb944ae3ee83fb22531ddc41151278312053c05187b3224b22143c651238c1a17ec2cb84b7224315340198128a1571d7c3ae86650cce105410083f703be306641088430fb52eae012800e90531d7c3ae86490c962eaa0e8c6490c96306206ec877105101063ad80410e6201043ad81d101ba1ccc1a390ab2225447e00e87e38fc606fc3b587caa22720dc6d350cf8eee1f42855c331222607646a790ab219d444e1988b5b04e6433e3ae8711219e08d26bfc6f51b712d6e37a8d5c81bb180c2fd81d10b3e01040ec875b077e0eb4309873306620d1c14b80dd1b4e353c13990bd0fc21d9c3ea8dab1afe43946d1863116b63682872c75f0eb6444a6bfc75d0c1a18246b490e50c7a18c46bf842d1b42105c0ef8647167944761e4802308e20fb206ec0410eb61ccc1a380dca2371d7c3ad83bf076a016c01184710d4609a404751198386347686887de81bb037441bc6f51b75037619886130afa1d7437a8d5d19ea18c413990bd0fc21f8c3f287670ed61dbc3ea8769106e1ed40f181df0002053417582011a3a004438981d50a5e0b9427880dd1945436600090d903851e76441879ca22f219441c511584e608c2889c46f0d454446297870ea21f09ec0f141d180821d6c2cb8733068e0742886c41707ed442e011800e901f203c221510981b6328a882c02501f543a644287d503c1434644187c6a16f110c5c2c0011052087e43b876883a30cc41e5857d03b21d7c3ad860d0c120efc1da83ad052e07443098b851ab2366c85b86a31b6e087c1228269046600843f38773105a)) (q (ReplayFast.packedGroup 6 0x458c13b917305d6041c3d187670fc2209c8d15173a2e613ec28e8e65231639628b9cf7d23163efa458c093027e06240b582790afa05140f980991a1215fc74180fd007203140098017002a004445882eb020e1e8c3b387e1104e45cc8c791a384661104122845b012145ce00891730122116c22051738c5600340098011048a01c4130825b07da0fa42b7823322e60bd417e916d190e466e17280f2990f321464383c29163024c09f818902d609e42be814503e60264684857f1d060034004826b01fa00e401d80c50026005c00a8011058e22c4172809108b6466c8c79173234607da8cdc26b04ee110441387670f46042429784fd1ce23a748c5c63b03fd3a0e07e80c50026005c00a8011010e0224122845b1d0642ec8c7918b22c542ee22090bb04653a0e06280110112116c04380fd007200ec00988b105d6041c74187a291630b2c1639197038a22c48cd4d0983e609ac0a2827902d6062407e8013002e00540088d090012016c8a7918d1ef63e2c8d2c2771f6e18ec8cfc30503fd46362c091950c563a246b18fdd05ca46328cac1d703a60c7417082e51cde324c64882fd234d160616582c706c60b9416e8e6f192632442c081f6a29f00e40098015048a466417581070f461d9c3f0914f048a098412d82331f9e35246a5919185ea2912684c1f3028a09e40b581890072031400b80150022021c04482451a12441417581070f461d9c3f0919104663e1a8c8c471229f08cc7c5510584d60b2c1b291051f0e3e647bb827708ea3e84134863b056a07e2882c26b08e211fc7bd8f8b04d209dc15a8fb70c7607e2684c16b018a004404382450112051413c8189027e03f401e80390076024c0098017002a098412d878d05d6041c3d187670fc214e4119918e8a730f14238800f0a722aee18e82e51cde324c6488a4585fa0f0a29cc62b08e20b240ea853903d60c7c07991051a56453a3c6c2cb058e46448cb82e5038a0b742388a31125a32248cf453988e218ac7378c93192207541a18211078507ce684857f03e600340a2857d04f205ac0c4813f01fa00e401d80930026005c00a80110f1a0bac08387a30f4a1d9c3b587e10f1e028c21d8491046a463c8b991630c5629140e981ed0a7129160388a450582071455d4a45859207548cb81e514891e36684857f03e6003400481450afa09e40b58189027e03f401c80c50126004c00b801500220b2c16391970f1a024422d91a9234a08d48ca87e1090a124424787670f46042429784fd1efa3efc7d3863b082546a61638013002e0b948d48e8b09f613f42b385bb0a5946a616382dd05ca0b2c1b180110c56074c8d182350fc21d9c3d181090a5e13f47388c95192e16028d3c20f0785468e16382dd05ca0b2c1b19173190a321c2c0c20f0b011e36006857d007a00e401d8013002e0054008824500e2466c8d1843b01461e343b387e1045a46968b1918ea34728cc49d8a59064a46860da919f8aee04ea8cdc2dd2336071427d84fd125a159c8b6c1b5027534260f9805b028a09e40c48d091cfb00e400a82eb020e1e8c3b387e122da39f411a8f8a9cfb004c00b8e7d046a405273ec0110c56075c17282351cf945b6122822d1f9e35247c58d4b05ea0bf4130825b078534260f9805b001a00242d2814504f2062409f80fd007203240d780930026005c00a801105960b1c8cc919d1ef63e2c68482350fc21d9c3c687a30146042424285cb0a5e45b47d28641082546761b182e505ba324c7448c91026e0d0c315819d0786074c1578930a3330b2c163836323223dec6858d071cc20d0c16f83c3055a0ad40fb41f38b4a051413c816b031203f401c803b019206bc0628013002e00540088087011209140f9822d0fc21d9c3c687a30146042408382eb23320f141e383c9079646742bf848f209146768c88f98a33314bc2e584850afa003c34991990afe123c27e82cb058e466c7be80351f4d466e1b2825b05ca0b7464a8c970b0146668cc91918596464416351999ef6342401a916d1f4946461b2825b05ca0b746498c910b030d0c1e141f388b615f409f80930026005c00a8011231e0f14238800f0b0246442bf917303ea07cc0f782cb145a465e0d88391033946467e78f8b1cfa07d419945818afa004c00b80150022160430a91910afe46542488538a32b028c22091938f1a22144135173878a39a48b98fd0a32318547e78f8b1cfa0b9416381eb03a916061e2857d0b0215fc1e2861f0c56458a8c7cd411f963e1c73c82e5058e463688280f305ea453a2c0cf8b0b0240522f8c61b0c7e17c28c5c3c50796405a8c0c0a322f31e9c40e51778cf2454a8b4d0c5104d459e31c861ea2b30d848c051578cfa454e31b861ea29f15cc09d50f181461f5c3d3c8770f1d1606315861e86670b9416342ed87921a0c22c4279807206248a9816b007a031c06481af018a024c176826b04f609e404c83330b0214d68b884450662209c3b387a321e2041a298c5350a6217ca2c0c039018a004c00b8015002215f42bf8581001a01648ab80910f4e40746a18f871cf2405c33c826504c213ec28d87470e611e9e01c803d0026005400891630c5645641fb881f0ede1e9c08481070a5e0bac27e914f058d458e7c691731cb5456629c83ed0c7a408c28e8e7aa2af0164006845b0026005422088270ece1e8c08481070a5e) (q (ReplayFast.packedGroup 6 0x26449e91db23c6478449d51e38b4e1a2c3f951e189aa01bc007840123ba0854218843508e2477e2fb84b6a3bb100401b51db807200f407e803b125a24841b681b307860abc13c82bd128a004400a8017114224e407791cd125e24fc1a8835f126e05244a487b30b8a1d9c3d181090a5e0b943a384f90ce61cb44a1894b09d21acc7df86370d851fbe3ad875d0ebe25244a389450b520d7c381855f0d12144c126883d10fe1fba8e6c36d056a07140428d01044e472632e83ec8303005400b8013035e0324063803b007200f409f818903e628f40ce8939125a24840088933239206048e6834d06e20dd44978949106a475c49d85c323b224fc3848e6703ae18ac74751d987b614b28e6c1b3030a0f0c2e185c5056a24ec4a4892f06b620d20c0c1890072005400b8013035e031c01d803d027e07cc51e819d124206048e651d78aae15d42b78947127e0c5438385a9236120d62d6868d0fe7093423387f3109e20d28e6c1af018e00e40c481f3002a005c009803b007a04fc51e819d1266472449081b3127224b407e801107860ad415e82af125e251413c8099127a1d363a681b3030647323a6c75906ae00542e3894b07121acc8ea81070f461d9c3d981490456092c3a691cf0fd5475618791d38746460c8e8c801239f225444951cd89aa18448e5c56f01f1472600980150ea21d6c3ae894b1292251c1ad8705062a0b6c3fa877910060e8c1bf83850292041c8e3c7b3238b22143d151c38ea21d6c3ae894b1292251c1c491c186b60c5455dc7052369067600a8017002606bc063803b007200f409f818903e628f407e8093036206740cf8395072e2aec1bb83a50bea179c52c8185237646f43a991b314ca47044a7809912b526ce4bd8099136547061d482e5237f469410e51b3869e0c3c1d191b305a946f64c6809913ad46ee4bb8099133d46e61e2800f0bde46de1128035086917be10983c5084617ba532c9750132264a52cc925013224a251ec0fd012606d409b916d0aae17dc30485730aee15e40cf8a3114ba298c4f9875701ce2944383831504ea46c42d385a914b229941ba83c306ee021451e8357236b0b6c1d191b38fea222c40151b18eae144c41d91af8ef221ec3904275856a0abc51e827906ae0b6c3fa87f70ef21dec40187ef074609d412551ad802203ca680cd0119fe0f0a8d5c091010e075c26d805b0c56189474185ff086d46a631183eaa34f190430f51a586860bf416551a38cc61caa8c4d1890fe1467633986a6a3330d94164517386b245ca8cac26908fe39728c8c1b522da18241e1518f87b6148a8c6c17705b61efc43f87f6a3171a0430f517386f245368a682d4a2c7188430f514f86d60ad41e151058c52075a741c6290c56120a73ec1b103393426339861e95770eac049819f07220e5c2fb85e722da29164d7809912f128e63e183a30efe202251acc8119060f0a516c96723422b423f2c1b1036a24b23c6cd1f1a420f0a2c0c035001d14e633c916684f3290c8d0893083e709e40b581890072031400881f300b2021c044824f04b20954128845b002e0054008853505d6041c3d18767104e160429c84430afa1a041a387370edf1d6c2e0c5c10e8d160602c83c908e2003c7bb81f110b914e67bd8d0b1a0e464229ac347059507d637a8e8483e707cc13c816b031200e404981f50a7214d409f80fd007200ec062801500221dbc17581070f461d9c3d987e1104e053c19882c90b020c74122836b04623dd467d8cfd05fa06743c683c28edf04fc01d80c500220b2c1638331232e053c3da876f0fca20ac2c083630662004c00a82450f1a08b472d8cfb19fa0d0c16f83c28a7307d40f9827902d6062401c80930a7214d604c85348a7303f401c80c50026004429c82eb020e1e8c3b387b30fc2209c0a7833105920c7417082e50b02091412d82311cd20bf46434539827e00ec062801300220b2c1638331232e0b9416e814f0f6a1dbc3f2882b0a721606048845b088514e61b18331048a096c0e2822d145a0e3c64341f584f2005429c81f50012016c7c58f7b0b0209ac8d24581802a14e40fa805b04f23dec7c581f303120c142c0478d855a0ad4516458185960cc40a787b50ede1f9411a41f58a7207cc13c816b031204fc07e8039007603140498017002a00440438089048a07d47c38f9919fe3ddc1e4800f0b0208c404c910505fa07ac0ce8a39088e28d20fac245031204fc07e803d007200ec0498017002a00441e28471001e3e2c7bd8d070b0208c4882827705fa07d40f58fb7033a19e451883dd0c3d16063f087e50ece1dbc3d187b5020e45440a7453983e609e40b58189027e024c00980170a72002402d8581148a18ac74482e505920b1c1988e7c8b0303f40098017002209ac2c0918d04c2096c3c6914e948b03f401c8013002e004452281d7232a46741654a4580260054130825b233239f43c6c33115760b2229cc13f01fa00f401c803b018a004c00b8011010e0224130825b0f1a14e417581070f461d9c3d9814f06620b2418e82e5191639ac6448a44916315cc8b641f39a1215fc0f9809904d605142be827902d6062409f80fd0072024c0098017002a00447418009001a22c48b18f871cba33fc7bb8f9b04ee13ec7d085170c7607fc17a82fd22da067407982c1126d458e04c826b0072031400980150022) (ReplayFast.packedGroup 6 0x6bc0498013002e005400881f3061a0e9c1db832706560c841978e7d034a171c2fb85f90bc217942f381390fe613a40a980e90e9e1e8c2e08ab1155e168455647a3957e2b042d08abc8e9f2a9455085a1154513a601d87f3030200f406381af0126004c00a84e91066059c3a78a9d14020d643d18170906700240318295053618ec0fe47f38ea61d5c574474f830200ec06380c9035e024c0098015002213a43a787a302e228244fe89ff070a4754357834b05351e8e00980150f7a1efc3bc877b10061fdc1d182d515520e1454d474f87361e8c4568a09140a27f4503800f0ab60d5c4fc8237052a0a6c01a86af086a1d3c32188970f671c8c3bd887c8f470d645528aa7154616942ad871782e617262f987bd1116211a274c1af09d217241ac81710f7e1dec3fb82d48b93280c04c89fa89d32a2c04c8a9e83e706c407e813722da155c2fb85ff0c1215cc2bb85790ada067c0d2837707220e541cb84e902aa039c2e4871703e61d4c3ab8be283e71e8c2d181f316fa46cc5cc47a396fe46cc5cd471797a22dec5cb8757236517265dc875717662ed45db85a18b4607ca274c37709d22ae45678aab14020d4c3ab83110a1b28e40b844e981f60ea41bb84e91426285c50f8a1d14361d4c18885a1038a282c1a8822b0746092c401888b0fd913a61d483a509d205c43de87bf0f821de43bd877d108e20f43f885a1038a17242d5850d0a261e8c38b824d04961a141158747167a1c0c59f471796021c5c58147a3976a2ee438bc7570a61172657f8bb3166a08ac12545a1843a089c31a871689d30ea41a9835d15f607148df43a18b4216e42df8943127e07ce2e484e8830300ec01c803d031207cc0c0809301fa04fc1d38e7d074224b43a6c325063e0b1a2e9c3db011517061bc91b28a2308dc0f3829487430ee418680fd0026005c00a832706560cbc4f78a31145e28ec2bb813901d228dc383855f033a0d5c51580851466169c8d8419d8eae0b6c8d787f4830307cc0c4813f007a00e401d80c7019206bc0098017002a28f40ce8921125a24e40d98181074a0ea41d68511074206142df85c30b8a24fc49d894905d20714497835f0ba50e862888181075a0ea40c48039002a005c00981af0192031c01d803d027e07cc51e819d124224e4496801101de24fc3a6892f0b8224ec1d085d38b4e478c4a284e10cc21bcc34287f2874317040088015002e00e401e8013035e0324063803b027e06240f98a3d033a24844968181075214443a680ef127e24ec2d3892f07420d441af8937029225243d9894b0ece1e8c08485d309d21cb44a145c1831200e400a8017002606bc06480c7007600f409f81f3147a06740088921125a060428880ef127e24e445080fd012601bc00785c1111a24f420091dd03de07ac0f3883306620e62419c013002e05243d9894b0ece1d4c3d181090ba620cc26d84b7097a11c422484310cc21b0a446c3a906ee24e40d7809904f20e4c0f389351296089432186610cc625144a386b1062245f22e0c015002e004c0d780c9018e00ec01c803d027e06240f98a3d033a22844908511002206041d2806f001e24b41d4874d125e03bc49f83ad127203f404983a106a20d7c49b814912920e3c3d9894b04f21d9c04c87a3127a042420085d30b8220ce2ef89430b4613a22e0c4db096e11d42e0474d81de062449c88a101fa024c0e2821d044e194c32e808507da01b4007803503ce09e404c893d09aa10bc2fb84b7097a173633d861e8a2306041d281890072005400b8013035e0324063803b007a04fc0f98a3d033a24840d989330b9a06142d085b90b7e170c2e289430a2224fa2e6c015002e004c0d780c7007600e401e813f031207cc51e819d127203f40c0893323ca09e404c893d09aa0eb41d48921125a00442e6892f10661d344a248338cc2089c88286f28a2324ec4a491eb0eaa1c2439f888d111e1dec3be883d106614442bf84628b9b062401c819d002a005c00981af0192031c01d803d027e07cc51e91db127e24e407e818123ca09e404c893d09aa0eb449081b30306021449d85a723d647b4198894b07321d4c17581070f461d9c3d9814b0b9a13a44a085690bc61842274c55909d217cc28691f1908e47be445883aa3db0ddc49b8149071a1ecc49a894b0ece0c3c3a987a30746042440485590ba621363bf884d0be547961c791e5126d47ae2d3818106ee067400a8017002606bc06480c7007600e401e813f031207cc51e83a1069e05243d9894b0ece1e8c08485590ba647a62f9884523cf1e0c449874aa3b706040c48039002a005c00981af018e00ec01e813f03e628f40ce8921127224b445080fd01260044036800f23b60cc48f28279013224f48ee81eb073147961bb8393126a252c8f0c7532365476e00a8017002606bc063803b007200f409f818903e628f40ce89390ade060449680fd012624dc0a4838d071e1ecc13c876701321e8c49e810909aa10048ee852f086a07bc33187168303062401c8015002e004c0d780c9018e00ec01e813f03e628f40ce8921036624e449688a1002206041b691db030a16fc2e185c5239a24ec4a4892f06be20d28edc1890072005400b8013035e0324063803b007a04fc0f98a3d033a24840c0836d036624e449688a101fa024c00880ef127e473449787ef07860af4157894504f2)))) (q (q (ReplayFast.packedGroup 6 0xb5418a89fb09ef1d744ff4399871e0e4c3d1437f927a02544bf42fd99b63c2c66c837e8497085c0a88181007a00e40d7801304960ddc17e8939012a25ec1c787fc85fb092c1d683ab042e060401e8039018a024c0098017002a00441cc82fd1c8639240e29165078a021c0488e4700b6116c23e83db08fe39347298833090a27e422085df0bc6209c27b87671c9e206c43088411c9622b41358a1c908314dc1fa48338302004c17e80171c9200440628399002a390c0e28091010e016c1ed91651c8e092c10b8151007a00e40638841145e071463c83ad06ee03f40d78a591066286c1ae838d02e246ec3de87791006468c1d1831113f50bf610b80110732092c0c08017002a0bf22f7c3c50bde003c0f3822485fb03d417e8a2f871e28261c982ca85fb031417e82e51e150bf61d483db0112024400481c5043a0bf40f9439984960ea41d683ab042e060407e80c50126004c00b8015002203cc7218e490c5645941e291ab1c8e09141328a0909aa0e641f6911d08fa01c44fc85f723710e6626a81810026394c00b8e49002a390c1d480fd007a024c008856f2372016c1cc826b04621f843b3881b10c228bc2118a1d044a0a4425d4a2f890a0fdc7254a1d890a108c2568e511caa285e36786b88733024c0098181002e39242b7801101fa135400a8e43075246e40048151007a0e641c682c8915b135472983ad0752108c2568e510de6395413b86cf130d0e662428013002e39241d48399115a0cc421182331c961fa63f4912907ed282600980c70072085c1258181002203cc63c8309071e0e4c161474f820a267a184c3a906ee06bc52c8a6506b205c43de877910060e8c1878315237627ec33182e786120892125c21702a2060401e8039018e06bc0498013002e005400882e71272249c04a818f032225ec157874f049625b40e28ccf1411092e157835d02e21eec3e087830efa224c3f8824b04520a6c357918313811d3e0798c771c8631ec724862b078609840eb42e7842e05440c0803d007200ec0628013002e0054008874f142e12141738c771c8631ec8a79165010e0244723805b08b6393422088270ece1f5417083c3041e391413881de93f313544fc861092ef24d404a8976942f03143a780fd05ce31dc7218c7b22ca391c50b82e10785285e157820f1c8a09c450b48419c9a0f142b4842109f2392c4208e4e943720cc522822b142f09e404b897e85cf031407a82e7199e336c0e283db01210b9e0628a09012215bc26d83db1e1610dc66c82e704320f0a504c1c5199a453a3a7c0f318ee390c63d91ab056a0dfe13083c2842f05440c080fd007a024c00b8015002206d409b916d0bee181c2b985770ada0dfc10b8a090e9e282e1a08160941313a4428c38f00ae058210bc3a9042e0b9407d437f81fa45b42b98609036a04dc0a88181007a031400b801500220dfc42880fa86ff45b42bb85730c1206d409b80c50126282407d837f09d11d3e004800d00ca1d3a504d16d0ada15dc2b986090c0e17dc0da813701f6453c0438009001a016c3a7c4b7097618e420844e989d2026404b8a4289d3296c04a8b32842f3c2c1e2821686ff453c1578087001a45b42bb8573036a04dc8c882e7042f089c8d48f0a83e70874113863503fd056e1e283ea82a3060407e803d007200ec06380c9035e024c0098015002206c40f984e9061a0e9c73e81a50b8e17942f3815b02a6054410b896912aa1d4c1bf874f063a2544503c34f0e96223e8e883a28e9f25a43a989530b8225441948712842f17e41dd83b7074e06bc0498325063e0cb43d187f3042e223c3a7800e911f17e42fb83c5078e10ba3a7c1e7006e0a7414a84070cfa090436086610de6094c1104217835e29948dd85c11489056e07e809303620e9c0d285e50bc2171c0d7874f01fa024c0d883a7034a179c2f085f90bee39f41db830d035e0314192831f140e085c45487a302b6021c288800e842f015c1db83a702ce021c2888237052a085c4474a07835e46f452c8a6523760d641c2914c89d313a4502c39507220b2a501c1c5044d17c62f887108ffb249c4d6835302e21eec3c187fd066927fe2ba91a293f7274c04c89888f471e8c4e049f9884212da4f7c447011126ce1e38401001d266e25b84bd12e319ec36148ad89aa10d41ff81ff0449225e187917289d307cc0d880fd007a00e401d80c9035e03140498013002e004473e81a50bee17e42fd85e10bca179c274815102a60b241b683c3112e255c4b4896112be256c3a985a1013225744a780ef055a0acc4b1808b0d620f6c746842f0c72461a44bc36d078603f404982af1366468c446488f801e0f1c21a488d8be21c3a274c0fd012606c40d285e50bc2171c0f98181007200ec06481af002613a43a7c92312d225844af87530b4a1d3c0b944e9802203f427480c5012639f40d881a50bf621468a7883c908314dc24789cc907b015c043483392d602644b844e983e6060401c803b0192004c00884e88fe71d4c3ab89ea8f031e0442844e981fa024c0d881a50bca17842e381af09d22544491896912c2257c1ac81710ea616943a7c7bb0f7a1e0c3bc8841108e14c42c144e9812606c40d285e10bf639f406284e90e9d1e8e3a9899b132217044d6474f80ae059a274c1b102b6021c15a8365078507ce0d8818101fa00f401d80c70192) (q (ReplayFast.packedGroup 6 0x1e9645389930e2e1dae4cb8105131e0e261c983888e2f13542f183fd086a12f4318865d146d0d7604a80fd035e024c184897506ba155c2b485750ade260c4c489810eae0c5438385a1236226142d3897d0b8f01bc3fe435d812a22940c8818f035e024c1a789890eae0c541a98983020a25dc1ae875b131616961ad8aba86bb156c18a8757131a0d744bc8531056a0af44b5898706ae13de1d18801100620143c187790ef6224c3f6887d230609341d0c6cf0e450d7618a8757140d0d4e26a85e307fa0d4c21a84b7097a18c43af897084f3004400a801700260324063803b007200f40a8821704ea06bc04988a1126609e413582af23ca0e2449a835d09ee251a1aec2170366054401c80c7035e004c00a8757062a17041ae893701460d9c3c783c30ed61d6c3d2894902120d6c382855b03390e2615781e5052a0a74112862f0cfa286a1aec3150eae06cc2e0893706ce0f0c3ad875f129625244a2838506b61ac44479184869f1d748d14279926606cc07e81af01260c2413c835d069e155c2ff85690aea15bc8eb8941128e24fc4a48757062a1c1c2d083752362250c0c285a702ae1ff449d435da3960d3e0d98933238627fc4a3875709aa22841a98941069e0d741d0861086bb0c543ab85c712960e241ae8531140e24da298c1b306ce0e341e1435d87120c543ab82b5057a24bc4a283570d66474a1a9c4d50366178c1fe8611086a10bc2df85c323910d3e49991c313fe1c4a13ac1b301fa06bc09b916d2342039c07485570bee17fc2bc856d04ea02541a782af05920d9c1c79190869f06bc2748b35166e22dc5948b3d0e0e0c543ab91b10b42169c59c8b31088e05e416ac4f90b3d09d607e916d0ada15e40d9813701d2039c8d0816b14be297451e8a5114c61c1c0bd83150eae09d42d0919114c20ddc0ac8a57069e46d210bc151030200f401c803b018e06bc0098217061a0b541a9895714622804193832f031e2a742988ace86a70c34192832b065a264449c89270b4a26f216ac217076e0e9c1868151030203f401c803b018e06bc049801300220b541d7892d124602540c7894f0bde14341a9835906ba25544a8894d063a0ca411b8295053618ec0fe80090be117be3a98968875f0c9c19082c6870318ac0ea42ef8c4a075216ac217061a05440c08039018e004c00b801500220c9418f832b065a0b54177838106560c7c19283bb077206bc062809300ae20f404483af22ca08dc72e8165115a0f7404b8a4312510ebe1db83af074e0a541089194870306bc4bb85ef012a0e0449089330a62251a2f7c931124a25d44c485a5831e14c61ac87570a190bf604c809712610bbe195831f064a0edc1d3830d035e03140498e43042245947228e47052a09c44bb892512ea0bbc1ac914c85ab085c19583252359085e0a8818101fa00f401c803b019206bc009821705aa255c5188a0122da06442ab85730af22b1c56785ab0eae1c5a16ac21702a2060407e80390076031c06481af018a024c0098017002a00448d0892d012a063c0c88097129e256c16a82fc8a230e3c1e142fd8022005400b801301fa4684496892312b60bf426a88a300ae022428889510a620eac1d6838f072605944a985df0b6a0414308856912bd14c6008883d06d60ab40098015106645940e6829b0d7e28da288c92300260054288838f0726255444b89528a23004441e82ad00ae02242f7816085fb31dc7218c7b1c9231e43158a4312c216940b9896923ce1eea16ac0fd234224b407e91a10a220bf402b82d501e9144626a83ab075a0e4c4a9810512be15a42f183fd0c2210d421784b70c46148488e42fd81fa468449180f30a2225541a981710f7a1f043bc877d1006211c3f880fd2342248c079851112aa0d4c26a80f505aa016c298807105fa25643a8875d19ea16bc1d189650e3e17ca298c94d012209341ed85bb0d0a120a17ec05b09aa0ab417e836b00e228741e1851d12b212dc6738c330b5e0ff4298895e8a230d8c07a82e5199a333c78583c307b60ab404842d58ade13544d9808904970f6c217421782a200f401c80c50126085c12582d5127202544bd88a900220abc02b883d001e05841c7851085ab092c0a882d500ae282a51dc5df0c210c26184837e93f70ad451d42d593f60b5412580c5002600540088a45056a20f2522ca3b1079290e1e284d50bbe21044fc8611088e15bc1f64a3b838a0dac41949fb85aa092c10b80c5002e005400889fb01e928e62ee8610946f1af430f46f38ebe13843794a3383ce087250ec5fb0bfa0f0a50dc65d0c3d27ee02b883d01120ad40e2836b07b63402148c5df09aa0eb41d585b5088e184425d84b7084e0a4411249299252264c4d78897133d22b64908935126e225c49948518ebe1bca2f7c45b048a004c00b801500220cc41b2883322ca321c85d85ef0786324c2388c8a8bdf32242388c908613026404b827885ab004410b824b02a2060401c80c700260b544288057018a024c0b1830909aa26cc2ef89ef096d0c26184875323790b560088217049605440c080fd007203140498013002e005416a8057055e03cc0b0808706ca20cc2f78c8b19120f0a16ac05705a921062d985b507d90b5616a8162906731fc63e83c285ab024c062808905aa1ff626d89b30bbe1e8e22384b685ab06bc52c8a6506b205c43df877b0fee) (ReplayFast.packedGroup 6 0x171e3af875b077e0eec50186a48b8301c400745578eba155a2d3cba50bb229522d2c26522a9168e2d881768b430ba416345578c321c42298c6c90c321b1a288c345059513de30483c1077604f2227c34905950ffe6aa8db704e634e21d0c05d02d10e663af875b0ce21a8a1c4c001107221943b643778c6e1b021aec34902c10d5e31c817a869b18343048023086d0c3e4418784861b1d6c398859b00810c263ee912907f10b561df83ad006a00bc14a4291877e0eb4018802b052909e62a6817a84970174007421785a62cb20cec65f0e55060615a81c5043905ee1e3841282af136c12541518b9205da09bc5fb1335032626a800f13660f1421740c7875a17ec0d1403b807a00e401d80c9035e024c00980170022054410b80c7061a0eec1d7874d125a255c04a8097129e256c2f7813712ba09e42ab85690aea257c4b281050b42254c4b0831d12a21c1c8d885a70b8e256209bc4d511460eec0d980fd0b7e15bc30885e312be04144a98309076e0e9c007805905ea0a52063c21702a2060407e803d007200ec06380c9035e03140498013002e0054008819d026e24b44ab8095031e064404b894f12b605ec0ab87510eb61d74516896505220c3c4ae42918ebe258c0778c7f191618ac1ed81d312b209943438c9c82af0db445181b301fa17bc148895d04f217dc2ff856912be04142d0895312c20e4c1e182ad05aa055c007830983e2477216ac2d5089e111c045429186da13540d985bf0ade03bc30881850bc6015c4af810512a60e4c1e182ad01160f6c21b8e5d0c4a074a0bdc0fd12a205ec3a8875b0eba28b48e0896482f725444ab84d5114606cc2f7817b12ba09e42ab85f70bfe15a42ba895f12ca168418a870712c246c42d485a712ce256422384b7097627e424183ff0d7a1a7430f427992ba13544518279052225842d0895e82f7255c2b7817a852313540d985e307fa184421a842f0b8607a631183ec82f725444ab84d5036603f42df86110bc625a44af8753020a254c1c9817b07860ab415981cf129a258c1ab81e912ca0c542ad84f683d316fc0f4817923b209d602b808a83d3390c785851d1e221cac29b84231e1905ee2df8957069a0dc41ba81cf129a28b441a895907b647640bd8f0a826f06cc07e81af012604dc8b691a101ce03a42ab85f70bfe15e42b68a31116a2a745638acf1592025c3838757062a168456291b11596169c561844705aa055c446419d842e05440c0803d007200ec06380c9035e03140098017002a004413a819d127202540c7819112f607a414887510eb61d744df89bd061203bc18789b486131d7c4dd875b137e0eb463d8c8b13f6015c4b6808b0d1211fc64e429186da0abc0d98a2f078507a615781b313220e640f483c30ea21d6c3ae89bf238226f20f4c367059106760088015002e004c06480c7007600e401e8151042e09d40d9818101fa06741b681e9052217dc2ff86090ad215d42b78309055e0f0c1c987128613025407e81af01260c24452898313122604082875712ee16841ae89848523025c0c8818f01fa06bc062809305220ddc3a8875b0eba0e241d0871713a627544e5830f8abe0c3a1d0c75d01fa223c3ae871287130eb40778c7b191627ec02b85d286ef0abc1b681b301fa0f0c1c991a30fe60ddc38b89d7133e274c18885a51396157c2d189cf0b72177430884db09c2270c4e885a70be6211442388490f061de43bd8893106221f48c183a108cd0dde1b681b3055e0f0c1c7839323461fcc3a784d504f20ddc1c489dd13be27644ed855f0b450e2608289a10b4226921bbc36d036616fc077818506a7015c0b442918322025407e81af01260c244528353130604144bb85111302156414887510eb61d744c58989061f1c0c2d485f323e2144a148c4d504f226142d08757234626220f4c1af01262284187838903d215a42ba871283d322841c481e9127a1c5c14841e991420e2449a82af03d21d443ad875d0ebe252c4a48947128a175c1c283110d62460c4498783100221ac1d186d506be190c501892e83d322841c482af06da06cc1e183771296175c0f491a3128e169449f855f0a62168c4a185b91471168e3a985a323d116961b681b30b7e03bc0c280570be107a6450838903d21c4a298c5d70ea6136c270893b128a169c35885f32306473c42241e9855e198c11281e90e310c3e45081af01260c2418785f70bfe15a42ba856f1282251c49f87570b42250c389835d86ba055c22782d4861f1354450835312820c3c1a789470eae144449f85a1128609e41d687ef239a24ba288c36d036616fc077818500ae0d764d9800f03d600da187c8a106a60a461a7871284f306cc3fe419d8022005400b80130192031c01d8039007a054410b8275035e024c13c818f012e0d7415785a50aae18242b485750ade1dac3a7819d0a620b220cec2af03660a444d189dd13b20c3c3ab87070b8206744d8834d0a210a4615781b3020a269c4d08757062a1fc438385a1078646c44d285a7052226723a7c8ab139a0e243a7476b914e1daa2d2c0fd0f4a16941a787170e26223e1c4800d11191c5e2f183fd0e2e0f2c2aa47fd8b7228ea3f8c3150eae0d341ba83a31352200c38287790fea0b6a2d2c2af036622ac1c4899f061e1fc41a789d30eae17044d7836707861d6c2d289d48fe30e3c4eb91e1135d))) (q (ReplayFast.packedGroup 6 0x2eb43ae8baf07be2e8432285630eb62ec43a887a50bde1a1c47f807d1745119e3af8bad0eba2ebc1ef8ba10c8a1d6c5d888b9174e1c0c2338023235236d2233c75b17621d745d78ba70e061d7c5d683df174219142ab88b90c1a182430183bb08ce2e8c241805b1b721a2457c807d0106021447f8a19106a0c6418d8315156e26ac5bb800f22da00c40c044678d0e0f3c6b843df8aae1d745d7875f175a1d6c5d883df17461a1c2338ba70a271c0c6dc44678ebe2eb41ef8ba309921d6c5d886870b5a1d4430686090b020f3428984350c86156c2d388ff05561b5c43687791062119a2d3c75f175a1d6c5d883df17461a1c2ab860d07820efc06880a701522cbc5d285310d6a36da2adc60d0c12144c21a86430b020f343af8bad07be2e8c264875b17621a1c2d688b90ea20f041df846710621de443686d7055623fc89e80d08a2716041f083cd0aae1d7c5d6875b17620f7c5d18687186e13242d6875d175e1d441df83bb075a108c2898dad0c8e2adc11382250c8207fc3f984670ab620c43bc8795108e21b42f985a711fe022c15580cb04a217222d3c60d07820efc06880ad0156169a2c0c8390c12183421787f30b0120e6304860d085e144c3af8bad0eb62ec41ef8ba30d0e155c30183c10776327409e8525135604b4661854d024d1fce289875f175a1d6c5d883df17461a1c2ab860d07820efc02b8055018e33b40688c6b14aa23fc0c4809719862e941fe81288b03007c304860d085e144c45c800e8a271d7c5d6875b17620f7c5d186870aae17ec1e083bf07760ed41d6802f006610140d2919119862ea452a810113550f7e2ab88b90c1a182430183c1077e0eec1da83ad07be2adc28983db02ae120c02d852d003e003c017803301a2464447f80451355144e3af8bad0eba2ebc1ef8ab70c8e0c642ab875b176222e43a8860d0c12180c1e083bb174e1c0c2af85a90e4a21ec3bc883b0b021a2457c807d11fe01144d5813d22da034c28983cd090610bc02d80830066003a2c0c75b17621d745d78ba70e06155c6dc43df8aae0f7c6dc85570eba2ebc3ad8bb111721834304860307820efc1dd87030e0a2e9c5bb83db02ae14b40778483003e016c007802f006a03440c0808687bf155c3ae8baf0ebe2eb43ad8bb111721834304860307761a243f98af900fa23fc1ef8483086e10bc02d8083010a190c50c855b0bde1c145bb85810301156e3ae8baf1172156c5d48405001d17be3ad8bb106c216c43af8bad09a20aac0d7875d175e1d441e085ee906b1d6c5d883610b621d7c5d684d1055606bc3ae8baf0ea20f04381855f0bdf1c9443d887d0ef21dec3de8797109205d406585f3027e063404980c714a90f7e3af8bad0eb62ec43448af90fe61d745d787510c120f041dd83cd07b62e9c381855f0b520f7c321872510f61de441d851301a604f44d580d90bdd0f7e3ad8bb107be1d7c5d6868915f222e43068609077e0eec21a8225006a17023fec06f001d064e07e875b17621d442fd83c1075a16c41b085f302ea0e8c0c9813f034229523f9c75f175a1d6c5d8868717461a2457c875d175e22e430483c107760c6418d8315156e26ac5bb8181027a45b407580310b811fc61fc87d187ae174e87988188aaf1d742ab85c78c261c422abc5570eba2ebc3af875b0c12180c35185c70ba6157c2b18ba7231e2e822e9c75b0ba61a143ae8baf17621d443e887f10e061c145d38b7701da03bc4d58a190b620d843f9877911121d023f9c75d175e0c6c3a8887b0e451fc63e880d30d0a1d6c5d887510fe228640d585b106c21d0e3a188910efe1f0c0bb47f18fa21d7c3ad85570d461a942e986850eba2ebc5d687510fe21c9443e877b10de01f447f82ab09a21b5a3f8c31b062a26ac0738b768fa3171c3af875b0aae1a8c35287d10bde174c342875d175e1d6c5d887510c120f041dd87a5063604f44d547d18eba2ebc3ad8bb10c12180c3818527174d1e961b085b10e4a1d0c3c2c87b111622222e3c75f0eb6155c35186a50ba61a143ae8baf175a1d442e38ab706320aa43e887a50f0a1c923d2c7a501a61d7c3ad85570d461d745d786090c06157c2b18ba723b22e823e8c75b0eba2ebc37b8bb08f4b1d745d785c7156e0c64273875f0eb6155c35186a50ba62ec43a8860907820eec2878ba70f4a1f44392870516ee01f447f804513561fbe076813c8fa31d443ad8bb10eba2ebc2e984e70b8e2adc18c850f174e1d7c2ab86a311721834304855b0ac62ea45d083db0c3e100c21747a58ebe2eb4154875b0aae1a8c35285d30d0a1d443c2c87d0ef621bc36b84d10ed701f447f450f8e06157c2d487250a1e47bc43d4717803a1c5c1ec474f8c62199a38bc817219e070a363d13f03c1198e3e7865f908620522e3c75d175e171c3af82010eb6155c351845b0d4a09142e98bb111720eec1da865f16ee0714174861f0cc61c0c5d3851d0d8e343c6b681bd0d9300743e8913907b11b1e3ad85570ebe1a941dd86350301198e3188db48cbf1d745d78ba10ac61d7c3ad85570d461a942e9868517621d44382835b062a1c9443d877911121d0c2d885ef810a28622e3c5571172171c329861e8b8f155c3ad85d30eba2ebc5d88db50e0a171c5bb45d38ebe2eb43ae8baf0c8a2e843238ab70c86155c3068609058e171c31384368b931b4c04986af0535) (q (ReplayFast.packedGroup 6 0x14b43d2808901a200bc21747a581a60464321875d18061d6c60287510f491efe03982d70b921d7c5ff875b180a0c543448b0d0ab6231c00781190c861d7460187510c12180c2d1873d17ea14b406985a701121e9607480ef13922e1c2b282d88b4f18341e083bf0776169c10e42d98e0a0d6c16c87738e4a1fd4445887a8e7b0b5c3ad8c0509ce0464321875d18061d441dd83b50a1e034c27b82e91392036c5c345a38eba300c30483bb06360c444e48193022a45b2286c3d9069b198c0e043158a1a01cc16b85c9118e180c1e083b5062a0d34181800f0ab6015c02a87bf030a031c09080e7058d0d362868073118e42c41a6450d862a00c4016834c862b172416b8d13077e0eec18a434d8232190c3af8bff0c1a0efc1e080d112220aac3a884d10dae21c43be884b100e21bc3bd887d0b9231ac61b875d18061d6c60285fb07760ed41d68cc3232206944e48a690aca0c6c0c8818f0e4a17cc39e83a2862b087469c820515b101ce16b85c90eb630143af8bff0c120f041dd83b5003e04f44e48315122201d40398b0d14421a2464e80d705d22e1a18ac75d18060f041dd8609003e04f44e4831b0aca008c08c83150022190c2e4875b180a1d7c5ff82ab09a2011c1a68b0d00fe28842868b870e0a035c651450d876a0b5c1dd82e8869b1d4434487ed0dae35c443783d50ef6205443e87730e4a1f3c38281c0862b1d7460183190232190c16b875b180a1d7c5ff87510c120f041dd83b5003e04f44e48565008a2444174807500e62e1c5868a210e0a1a243d24119862a168c56c8119069a01d45e480491221046608c875d18061d7c5ff85a315b2191c64d82d71a1e172418a855b118e003c27b89c90a1a04b465f450d80620de208cc2d70eba300c3af8bff0b462b643238d0f0b920c542ad88c7003e003c08c813f0fee0de61028d3482330b5c2e483150ab6231c1da83bf003e003c069875d18061d7c5ff85a315b2191c61a82a9063209a43ad8c050ea217ec1e083ad19d605e41a28a2101122eec0b083610a1a0de40528193023206923fbc75d18061d7c5ff85a315b2191c67585fb07820eb4018802d197e0684633818914d11d060c48c668b470b5c2b1c3bf0776089a18ac2d70b921d74601875b180a1d7c5ff83bf07762c343448dad0c8e089c56c42d78b921d74601875b180a1d7c5ff802105ae2b643238315161a074c34486251b590c563ae8c030eb6301437b8315039a09443ae8c030ebe2ffc16b8ad90c8e36d43f986670c5e1d0218ac75d18061d7c5ff82d715b2191c010875b180a2e1c0ea87050c4a36d216bc1b90eba300c3ad8c050ebe2ffc3a885a31792158c26686450fda2c340e28b870e0a0d6c18a872505ae21ea3f6c2a70d120d7c12686d722de1fb22d1c0210b92231c3ae8c030eb630143af8bff0c1a182430183c1077e0eec1da85a30e0a1c0c5c38bf5038a2c3434487bf01de04f40c28c9d1392015c096808b001e330c01580d08f7f18341e083bf0122023c02a80d08b4700840dc875d18061d6c602860d0c120f041df83bb0b46244406880550f7e288404785b106c207145c383150fee034c06b88348fef06ac8c647bf8b921d6c602875f17fe01e441c45a38b921d6c602875f17fe168c0e288388b471d7c5ff84d1055606bc0dc875d18061d6c60287510c120f041dd8b8706b60c5443689c9027a034c16d87f50fee1de43bd879510061efc06583a31112168c510488981260f040bc80c714d2062c67a486d8eba300c18a875b180a0d6c01081b90c060f041da856510da034c06b8a21030a015c44482d78ef21fd416b48898eba300c18a88c70ea221ec3928643108a003a436c75d1806159418a875b180a0d6c3af8bff09a20aac0d781b90ea217ec1e083ad05b61fd43bc87950f5a200c06581330746024c07e818f034a29a2435c67d217d21163068609077e0eec8db483b806a089241ccb0d0d1236e241ac13d13911fce312875f0eba18d410986668fdf1bdc6da476b805a003a3a0cdbb1aba0efc1d682971a7e09cc5a446ad87aa1aa633181be8cdf1ef444587ac8b931d74601875b180a19bc38285c9170d19be3ad875f0b0209943ae8c0317fe0efc1dd866f044e2b643238db48cdf1d6c3af86210cdb19cc35145ef8152003a2e4c75b180a1d74601870317ea0eec3af858104ca0ed417480ef14420d8434285b10ea206ac06981770f861dfc44887408b4f00b406845818d5a1854354455b877e0ed402c82688aaf19bc309866c88cf099435243df877e0eec11241938ebe2eb41ef8ba1099a1d745d786450eb62ec42c08af90d121d4415386d710e21df4425880710de1dec3d7886d0ef21fb43de85571b721c145bb835f0ab626ac18d81ad08ce158c1dd83b5049a06e417480d301de04cc0c98a188b03156c4d584670ebe2eb43ae8baf07be2e8432285570eb62ec445c860d07820efc1dd83b50b4e1c145bb858117461a1c6d685c905d209a407880ef00b2003c044804b01a22adc01681808b931d7c3ae81cd038a19ba2d3c75f175a155c3ad8bb11b721a1c5d185818ab626ac1ef8ba1008e1daa2adc4670eba2ebc2c085a709ee03b40748b7714320c542ad45a788ce1d745d7875b17621c145bb80ed09ed1606233875f175a1d745d785570eb62ec430483c107762be43448db90e0a1fbc5bb455b8ebe) (ReplayFast.packedGroup 6 0x1d7461587030e0a30540768b908623144c233875f1196003c02a805700b603a4512855d03150bc613b8d3c83171d6c3af8c2d06c216c41e080c714f603f43ae8c2b0ea233d4639818b00821cfc69f888706061e0c0c987f906220bc22aec75f0782031c53d875b185a1d7461586090c061c0c3828c151722149c2ae812906060b045de80410282334a2aec75f0782031c53d860d0bf613cc2a68c23096e050c6068c4719c6123c66f45138c120f041dd801f0279119e1df83bb076a0eb48c842a9822a045c38940e98eb61d7c616875d1856180c1e083b500ae01bc036818500e6160459080e90d1a144c60a40f181e20a9c20b90b51a690a9e6948d4704e63622073c75f0eba1834304855d085e039c310810e81e3350c6ba82731a4903ae20c8d7881cf1824306855d085e039c069875f0eba0f041df839911862f7c5f18bd308ce30d46da8705170203bc07680f1143e172418d80eb15a60aa4022890b01a201548ac800f014a029c5338387168103ae2ae83990c121834217875d17c6119c6da870517021d7c3ad83bf0776089c0758629054e1a92233c55d0c12183421783990eba2f8c3af875b077e0eec22682270c520a9c233476b80c21daa153c0e70c1218342ae842f17a61d745f185fb0ce219d425a8bcf054e2e0438290d6854f06e43af8bdf01a603bc0e28a1f160a06ac2d88361054e09348c485a28abb183430483c5004e189c2ae843508fe0fa23a7c75f0c760a4c36147438eba1c42384cd831b2a12346d8455d8c4e1d7c3ae855d021d169e5a08b5707e22d922d1c36102ed1576313875f0eb6182426281570cd913063af84c909823032262c3c508fe1d3a1ccc5a71ac2106c6b640e789fe0e643fb80e70e061824306842f0ebe0efc1dd8d791b1a10645ef84c50aba2b4c1138621023115763af875d0402191c2ab8db4898b009431482e501f602140eb444d8ebe113432287ec889b1d7c3d28bde821f18c433240eb877e0eec50140e78fee0e642d484ff0ebe1d7430686091856205407389eb0ac203ac00180f501f2043c23a808500f605e4592891d054e1314016844d085e168c1ef86150c321992262c75d0ea218342fd83c1018e12dc53f8c0f0bb2025c2f980cb099a212a226c75f0eb60eec01685a307be060431086a4821f11d426240eb8eba23341cc801f0ffa13fc07a40e7902a1d7446687f7073216a406983c101ce289c1b087430e122e4c075810f001e113453f807100d620f402a80c6899b1df43cc444d8eba1d7c61587510c1a18242fd842f17c61574266844d00aa054425b85d9181d11363ae86090c1a10bc5f18065089a336c20c8cde821f1d74513875f18561d443068609077e0eec1da83ad021e29fc217919117c6045c2ae84cd183a17540a8410f8c120eec08747438eba1fdc0738a2706c220542d480d30ea21d0a226c13f0eba0f042268061184a031c0a18a7e81cf1d740738b930e1236346bc860d0c1210bc3ae841917c520563ae81ab035a289c4f580e718761c245c947f788fe0e623e3c7c50329043e087916c898b1d743af8c2b0c1a17ec26284d1181e247405484b68ecf1d9c40d83f6873313fc1cc8763878a1d3a1ccc76300e6183430483bf07760e643148621085a1f1c3818d791b6a0f3c323822715a51f1e3fb86fd1af10e663ad875f00e61d7430685fb0d460e6430c8675096a1f1c3818c0f102a1fdc6b08d75091a359240ac75f0eba1834304842f0cc91f1e30685fb096a18246c68d791b76367c1e7848d085e2f3a3b1c07309fe1d7c3ae860d0c12232c61587030e9e35e41e7842f17bd1d3e313880287a31d6c3ae8c2f182e157c2648db90ea218343048d71079e14041e88be51b4610b4321874f0cba2bac15483190dae1ecc437474f8eb636e43ae8c2f182e1c1c5ca88cf1b0a1d7c1728d1309f214bc1fc88190ec61f1c0e082010e9d200e01383ec83d3009c0f447f78eba183430483cd079e10b45f1473d8eba1cf23fac057018d1cf62a9870e8b4f10742d342d78ebe1d6c16b873d18591fb63258ae68f4b191c56945c98c1a182421b875f0eba279c4f585c913811cf63458b2685af1d7c16b45c98c8a35b42d3c4191b05168e3ae86090c1a10bc5f189eb00962ba218ac75f13ce2b9c0258bde85af1a1c3468b2082331d7c3ae860d0c120efc1dd821d085e18d4332407385ae17243af8bff0eb6301418a8689161a156c03988c7001e168c3af8bff0eb6301418a8689161a169c03c891109a20aac0d7873d02f2034c08c86430eba300c3a885fb07820eb43d28bf50abe1c0c16c872519ea2e1c43e888101ce1dec3bf89c90f2e1ec409980cb01fa06240d08a688b4f01cc16b85c90ebe2ffc3ad8c05062a1a24586855b118e1cf400780d30eba300c3a8860d07820efc5108089035616c41b081770f7a169c3bc8ad910060aa406880a7014a2d24534838706320e8a39ec73d05ae1d6c602875d1806182430183bb076a0ba427b8527170e27245fa87bf8e0a442239ec2d70b921d7c5ff875b180a0c543448b0d076a0efc13480730232190c463875d18061d4430183c107761cf431183ed0a3a13dc17489c9170e0b242b2831b068a0b640c280d714411cf603982d70b921d7c5ff875b180a0c543448b0d0ab6231c00781190eba300c30686090c060f041df87bf15b2155c18c873d17ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d74319866689270f1c8694463a2f61b5a1f5c6390d810e7e02e90ec870f025c635435f86c216c439f87850e410d6e279852486ab189418ac6310c3d0b6631583ea85af153c1838712814b0294151c75d215d07a602b800e832f21fc3d741938c1a0f041df80ad01a103ae0758d8c831b007c00740e9900a0e8a073c3c100aa1fd2052c75f01d20294465800f0ebe1d6c1e083bf075a016402a8057031a0a540638b6f14f6025448c806b00d201cc2c082d71aaa039c69c40e98ebe03a44f3875b185a1d7461586090c060eec1da8021003e008c29682e9182a1efc5c8418d80aa015c0208c4e82a7188c33241518c4a187a073c75f077e0eb40498271052a2dba053c021001d02963af88cb0012054c0c5802f005600b405380a916de303429880a5196a32a466390c1091a32e4341823f00fa1152052c75f02a603a44f3818b014a29ec0548c0d0bb2029c5b78387005e00b40a886430126039c3ae8c2b063615940d6875b185a1d4430183c1076a03fc0c9872310f221ec3c187790f8a1ef40ca813f030a28942d881410b462ef406b82c11721062e30683c1077e03420c0c75f0c1a04dc29841538ebe246407489e702a606320abc75f0eba0efc1dd862f0cca18543128a330d85043e10e8625021d054e0f481530ebe2464073875d185603a44f3831b0aca06b43ad8c2d0ea2180c1e083bb076a2114321818b012600b40ab8c0d098e0a8c5b780b314f617640cb839f054a2c840c08b910e0a035c3928a2510f206143c1813f0f8d065e3ae875f185603a44f3831b0aca06b43a8819685471d743af8c2b01d2279c18d8565035a1d44151819781961ecc3cb4157831600b404981e9108a190c3af80e913ce246416c81530eba30ac18d8565035a1d6c61687510c1202d405b8a7b16de0e1c1518315019617a4265812d00e6065c0ab87c5182a1e0c38188790e490c563ae875f18560c6c2b281ad0eb630b43a883bb0f2e1e643bd877d10fa201c39283a30e0a0d7c5c881811641062e3af80e913ce24640f482d90c12183421788450ca6002400185fb077e0eec1d6818b062a12dc09b847103ce0a54045825104390c560f4875f12321d7461580e913ce15940d6875b185a1d44606831116de14c404c82a318de316c0658493091a1e6462f877d08e2212c03985ad0be50c463af83bf075a079c14a829d05b719f436042d98012000c3af875d0bf60f041df83bb075a00cc0178035034a089410e8a7b0c6618942ae8665183626cc0808c0d012e310a0f4c75f123203a44f3804515cd054e3af891901ce0024001875d185603a44f3875b185a1824301804717be054c0458ca30e06476460a415387760efc3af804515ce07a410e81b9008e2f7c42286430eba30ac18d85650eb630b43a8815303022e44382877305b507a63af85fb07820eb4016803103ce30fc0d28b6f012a29ea0a9c75b0ebe30b430183c107760ed41b0835b06aa28945c88bbd030a06040a9802d03ce29ec61f809516dd039e3af80e913ce1d6c61688cb0776039c1b0835b06be28945c88b2101de021403c8919008e01145ef8ae7108a06040e281e90cba00d408c40e781a61d743af8c2b01d2279c18d85650eb630b43a883c101ce17b42d885a90b5a289460a807302f203bc042807b17222c8448c8705054a0b640638a7b06221c943218047008a2f7c4228ae6862306b443e88810ef61dfc3cb88050f62032c1d1818f02650b663af89e70c1200bc0ab818d808e2f7a073c75d0ebe30ac07489e7063615943a8831101ce00bc01681510c861c8c069875d0ebe30ac07489e7063615940d6875b185a1d4430485fb07820eb443d88810ef21dfc3de87b10b4604cc5128179034229ec0808c1b0aaa139c28782d9182a03bc5c841518c1a18241df83bb044a10d418a40e78622034c3ae875f185603a44f38565035a1d4430686090c0617ec1e083ad034a29ec0c68463099e040460d855d096e155460680e70b9213cc28e8c23090601cc21d84c11b2e317c0a882d7012e289403c89188b93000c074875b0ebe30b43ae8c2b182a03d4381817919ea062463940e78ebe1d6c616868501cd118e3af85fb06220eb41e081a514f603a44f384631836040426744638bf61d7c07489e7075a0f040d28a7b0aba002430684cf01fe064c231870d0b9204dc0f880368b931d7c46586928abb1d7c30683c1077e10140688bdf008e2462267c0d30eba1d7c61580e913ce0c6c2b281ad0eb630b466581330e061c143d68c1517221de407787bd0b462892231c75f0bf60eb41e081a514f61d6c616875d185618242aa84f30b3230543818cf518e60624665418d8ebe17ec1d683c1034a29ec3ad8c2d0eba30ac30686090b9e17642ea8c23181a306c2048555096e13cc2cc8c150e0633d40c68c728623034c3ae875f185603a44f3831b0aca06b43ad8c2d0ea2183430485fb07820efc1dd80fd006200ac019813301a21eb43d789190ef21dec3de8831100a21242d18a2502f2031c53d818b0be6173c2ec85d51846303460d84b7097a111c08f843900e6064c2318383079a0e8c21782a317be0c545b78399043a1afc154c6250cc9062e3af860d077e0f0406889190c1217ec26384cf099630345ef8073096e11c421740e98eba119c15484670a261d7c465800f0622015402b80e9144a062c3ad875f185a) (q (ReplayFast.packedGroup 6 0x108c0a9411380da0f44089423b8d520f5a089c0eb18ae31cc3ad86090c06173c63140eb8eba0f0430483bb06f204ec07581130ba904de00f81e881d703fc03680eb0476108c15483c10eb618341df80d1123e04dc46783ad150202545ba8413052a14ee00f850f80b2003a209c75b150203ac036860d077e0f04068891f012e30441fe83bb0c120de409d813708250de63ad860d077e0f04068891f01fe0eec4f6804515d60c46151821c85b7007c07c42a98eb60f04304860307760ed4174813d062214b45ca89ed1946036c60b423b8eb61d7461780a50476191c57580ff0ac508ee07f875b077e0eec687822705460de457541579b6a343c3ad83bb076a143a075c75b17ca03fc03681370eba233c3af83c10c1a18241df83bb01a2247c023804901d627b4575813b044e18cc20886650a9a18543ad8137119e180c2fd801f03d2003c02d859f0e6103fe03681370eb61d7461788cf014a180c2fd8157004a003c07f8be5055219142e481e900b615746d040ff847604ac0ab806d0eb61d74617875f082a0b6c31986250846199c10080ff18e6315c00b80530f161ffc40b83d70e0e0b945ca40ff81fe04dc3ad88cf02ae0094007860d077e0f04068891f075a039c02c8a81052a02545ba42db81fe08ec09b875b119e055c012800f0c1a0efc30483bb086e089431581d503a603b403883ec81ff08ec07f806d0eba0b6c1fe853b0bab0444389453b826e03fc209c30b02510b6e036864101fe1d6c09b88cf0aa6104a11dc1370eb6233c0ab802501fe003c30683bf0782034448f806d13da011c0228be515d608ec2f483fd05b60794073812084771d6c30683bf0782034448f81af02ae034c07f80fd0eba30bc2b2831b02661ec44278875008a2bac09b88cf004a003c05284d105561d442fd83bb075a089432186d50d5e0a7416d805b097503fe3ad860d077e0f04068891f035e055c01280d300da0fbc09b88cf0c1217ec1dd83ad027606944f68a81008e01145f28aeb0a760ff460882db012e310c07f8bb103ca0b9414a800f04760b2229dc75b0eba30bc2b2831b183e04042ea81330f56225441f853a8b9f148c2808c168b93055c012806d026e1d6c467860d0bf61724007840d0822016c31c84ba8b9301b415480a50eb61d746178be50c8a055c0128137119e153400785c9197d0aa63af875d0551055e3ad83c10c1a0efc0ab80d1123d0aa631982a887a318f487b4157826e1d6c46783c10c120eec09e89ed0042055c0228aeb07a21fcc641800f00ae01021e8c3bf07760a46151822482af1d6c0758be507820eec304813d13da031409b86030d2628a406c8c170a5a0f442e740eb8eb60f041dd8609027a0a42036c1370eb6233c1e085fb075a01b454081a301ce07a40c680ea80db04dc3ad88cf02ae007c036817180b6003a036c15701a61d6c0368a29014a18341df83c101a2247c26882ab0ebe17ec25b8c11012e05c462f813f028605046138bbf18b61234020872f18de313c31d86c0880311c41c3c05b0111055e3ad806d0c1a0efc1e080d1123e18242fd83bb027a27b40758157008e2f9421a8623008a2bac32983d1187e323c04a809708022dd460890ab194212dc35e8c8310d61fcc88d41578eb60f041dd8609027a27b4306842f008e2f92075c75b0c1a18240118021085e0c440758be480db04dc3ad88cf0c12180c1c38a8100da003c011801f02ad0e1e09b875b119e0f0430486030bf60eb40d180e703d206340118157810201fc2968157164d01b63ad860d077e0f04068891f014a1d7c2fd805b00da01bc25b8b270b023014608868b070d1a4e3ad88cf0782180c1da80d303d206121e8c0d30eb60eec1da8a2901b2035c60b8b9507b60ba40e2809082af1d6c60280a50ebe091434585811b7235c41e88157193917c6035800e8a1f326c17482d3172910063ad860d0bf61abc24a84bd1821055e3ad86090c060f34285815686231d6c3ae8c2f0c12180c1dd83b505d214b45ca8707182d055e2968c16826f1d6c09b8be50782183430483bf0776034448f8157006604ec148c04713d9055e052875b0eba30bc09b8be50c8a18342fd815718ce360c1488d95096e123c60841578eb618341df83c101a2247c09b875f0eba17ec1d6855702ae12f416d81e705390b6e3ad8c11014a2dd435a872285231d6c30683bf0782034448f813717ca000c467850f073218ac23883e882af1d7c3ae81570aad04de3af860d0c1217ec1488401096e1a4c21a862f026e062c3af875d0c1a18241df83bb075a10d421786230cce079c10e829500060024128847101150a463ad818b123e1d7c3068609077e0eb460885f1062200cc01884350e460a74148862f05b51c8e3ad8c110ebe2dd4298809918dd0c463ad8c110be2062c48f875f078218242fd83bb075a04ec0d289ed1502025c63780450a622bac422865306211b5e43a884f0f3517c600180090eb602943ae83bf075a1abc35a8b75053a07c401885f08d2718342fd8401097917b615584d1019517a607381228bb31d74318870e8b9f011457545c98eb6039c02b805515021d04675455d9b2a167c675857f184d065629b8c1e82e306bc04b85d901961e4c3cc889510e61f143e08195073605c2287c75b0c1a18241df83bb044e10d4575804917c9133e1248d0e8997213c3e144c18ebe) (ReplayFast.packedGroup 6 0x36c23b8c75d0ee11e8e04983ad077e0a742fd860d097a1d7c3ae8d3d1a6a1f54329844d0f361acc3d1479b8ebe1d743cd47c58b3a1cc23b9c2f30c6e18c43fd87c50a5e1c3416583df06621dcc3e187d59a52125469e477385e60bc404983ad077e0a742fd860d097a1d7c3ae8b5116a62a3c32387731aa51f1617986370ff60bc404983ad077e0a742fd860d097a18643ae875b07821c4c1758307034a20843e281e30faa22143f0873305e618dc2fd860d012612f41e083ad0eba1c4c18381a510420cc4160882916561fd48a08d468feb12543fa4829a28235723e2c7c51a51208604983c10c1a0efc5a68a4b012e034447d480d8f0620346c447718ee21efc54a86451519206e3af875b100b2d443448b5485e30bc4138827b1ab10bc61788d2083a31d740e88804902b0fec3ccd0dd0fc11e0e24884951af907463ae879903a21e0a406c48f1b35201e3af80730d662f0a402c79917b2191c56442f385e61fee30c87f98eb61c923fbc45f1ad9194e3af86528feb369c29b8cc68f7b21dc43147a5a18a20423d1c64b18111dc63af875d0f79169e00087710fb50e166078b530d663022179c2f30c7e18643ad8733077e0eec1da83ad0f861e32179c6190eb61ccc1df83ad0c6e18fc14b83490082313c31b86310c7e18f43d186190eb61ccc1a480411a7a34a469a82f305d60c1c38687c50b4d0bce318863d0ef218fc69a861b01ce0f7c2268d290eba1d4430485fb0e261e942978555070a03f401582f3001e1fec008880d11361d2c2eb87ac8f4718643ad87330692010469e8d291a6a1cc42be83310ebe1d7430685fb0b2e12d469683df0ef2123422687a322611e663af87988fdb365438491308fbb14dc3d647c79a7a1f0e1a480408b4f1d7c3bc83df0b4e113435987988efb1d7c3ae875b0ef91e6656f81d117ad11363ae80a5089a1e643248be28b4f1ec43af87c50f8612141f885a70d622cea3e2cca90a6e34c23e1c1e30fb61f7442187ff104221a41fb86b90c8a192457147b18ebe1d743d847bf8c8e192459e47738c32184c3af875b1b060fec40d88850fc208bc12286a50ee51ef65b58a930c962cea3d9c4750d451ec65b18a910c8e2d823d7c52f0f5b0fec3d5c001103622143b247a58ebe1d743d28829173a191c5cf47a58ebe1d745598ab50c8a2aaa3d1c6b315b630243258bca8f372b6c56e864515891e663ae844d15d11e5e44288608f1f12142224785a256078a3c1c64515c11dfe29783fa8efb30a4572864b17b91de6306860908691dce12286131b5a0924687802103a51d066db848d1b09172630d861300460fa20afc45f19b5039e02d815f008218643ad873306620efc3a08093075a01642e4829b0ef2039c3af875d0ee6366c69682770c6a190411a8d951afa1f8424a888516a22d4c40d864507ed1dee57886b115dd17263a0809300b2016c2e4477980ae1d0404980590872172407386190eb601043998731066215f43bc8445105a210c3f3823504ee18fc69e47798922123c69e86411b111dce30685fb0b9212ea3a0c05500ae01043a046b7a2be08ca35ac6b70d6a02923a0c63f189d1c961a387328e471c8c475809b11f91c8e04b809914991b563af8a7314da1acc523415f8c321d6c399815f0e611aa65fc8bf70d122c22349c0730ebe1d6c5f386b1160e1a245f540e78d2618342fd83bf075a016c02a8d4b18a617246ac84bb053612443548d5500d61b3c3188d5280d7039c3af875b16a229b46058095122a01ac0348be70d1a2c3a354c6190c261d7c3ad847f0d45172630c860d0bf61722349c6190c1a17ec02d80550d2617262e48639096d1a4e02a8c5300b6352c3188d531a861d7c30686090bf60efc1d68d5909760a6c248863d1a8e10b420b865396662f3c3598bca8bd3190414b45d589d224022e7c189043f028c000821f0f1d17263af83bf075a14c4360863b0529157635c844116ba219a27bd0c7045d10ce17f82cb07220482218c4e5057e0342209c4310c0e10ca177c4d30f450aa626d85b50c21065631383e882af189c1f6410f805602e2075c02505dd01b6075806d0ebe1d743ad860d0c120efc1dd8157005e00b42178be50732043c2ab4157832a01b402a8156832b03ac010801f0551055e3ad88cf001d04ee6d882731a6903ae036802300aa1d6c467800f032a1d6c1e083bb00da00ac304813b13da00b407581530c461d7c3ae815705d618c433386650bb2080420a852f082613dc1bc812d195113de0968cb48827320c6478379861207820cac3c1077601b40158609027600b407581530c461d7c3ae85fb077e18c433385d9043a1554172851d01f1055e075875d0c621c42075c75b0eba30bc052860d0c1203ac209837901d61d6c46781571936009c007806d0eb60f043068609077e0eec016802b086a089409d8be515d6012c4f641578eb6065407588cf0c1a18240698157005210d416c419586f201b43ad88cf0aba06540ab8c9b0052003c01584f7197e04b44f6419581d615746c1837900da1d6c46786090bf6009c28e800f1b4200ac65f855503291576075875b0eba30bc052860d0c12104e322843517c90de602a806c82270a2412140ff86060b1a075c06d005e01b43ad88cf227901b63ad875d185e02941df83bb00da03fc075811302a6319c323822715d5054e3af875d0c66))) (q (ReplayFast.packedGroup 6 0x18e420749b38e721ccc2db8984936344d411849af89ba21424d5c5011ced26a617088fc934f00048798cf08b0745ac2c149a585d607824d1c41d116d268606e8442919b0914466499f864a0892455c01b124a22aa4cec0212161266e00d850b19e125564aa882e932f110434586b89327184c207498fa27621a20fbc035005e37fa0f9c1f303ed109e2a6827908221354213498d802e1da2213c41109fa109c4b6498b8ed2258c06e88768123005c0098e5c811b0244002808c931309ac2e74987a1be06fa1b4c7390e620da43a3498586de1d1a4c1c419116d2196247886507ed26060a380a292fb188c21183e892f713fc4bcc92507b125de28d84fa90ef105443b49758afa14bc27e4971882a0fa24b6c5870b1e18424b5c0191cd525a601183e892cf43444534965819a021a4b1c92507a92586009876c92bf0d24429495d8d9e193a4adc163036605fc308495983921f9a4aad13b0461254e20f840e929f18cc211840e914f0814453494d84ee08c24a4c4d307d124d63198934928f12341f94945802a44ca4a0c57d088924ee13881e2926f4324118493588461042499c623004620d41f485670b761842498cd1d046124a61e286230c3d24968798000924709c4118476f86de1dba490c41b07f12476014862b048a247448fc20103a5247622d868b07d2105432749198fce08c248ac48f21fe1102488c12d0026242e08591370ed92406417844091ff004c3ba48fd86760b2247dc62b10e5233e2bc80f8919b0cc411948cb88fa0fb2463c395034922e60099132916f117c00b83d4916b092445448ad802e3ad243bc877081d22ae22f850321f122a610688a7802a06fa452c2eb089d228e297848502f522863b4800121b6434444dc2330386225e19887fe912b015c8854893852607ea1b9c3730e8d223e0ff81fd04d608043f18230911b09ac36686c491170c0c1654889802a070a443c231110b080413581fa9107015c01183c5001d21fe426889890fb1b34347487b8c560fb243cc62b00520fb2421c033078e210a43bc485088121d61a482c890e700a40eb4871891e3e7c1fc48658882217e20a845b07d121563b290dd07f1214e02b817902cd1d561e38754908700840f447ff859a0b223aac03303d10dfe24783fa86bf1d541af40f18ff203c217ec2fd06fd1d5e06390aa854f1fe415345a38356168a0cec75d033905d60d5817482e706ac0b94177835605da3a5c7530e951d263a987488e431d5c39040cb835e032a099c1ad02651cfe3aa873e8da71d6436947758ffe1dd23dcc7ff0f711ea63ff87a88f431ffc3d0478b8ffe1e2a3dbc8430f6d1e2642187889063222c41847b590ca1ed23cfc8650f3d211e43b885e9013221442a4787910a1e1a3b0c88310a517ce42385f2874720241d140018ec200023bac77500011d963b2800090df1d7c06386c090db0f1489e44078d02101a435c67f05e50bbe2ef82ee8803008c20042d980520b620cac3c50329055e1e281568bdb06bc2f64803878a200a13cc03304f1060606381808e7b031c39e4841878a2102431c02122c920d61e291a881a306dc0684185836606121f4c3c507d111561e48454834b06c40d241a183620682378c75f0de11bbe3af86ee8ddb1d7c37646eb8ebe1baa1f3c3c507cd0fb61e283ec89f30f2c27c44f5879613d21f2c3c507c910461e38410881b0f1c206440f878e103a27dc3cb09f513f61e584fc88a30f2422844598792116209ec1b5027904e60da813888a70f2422944578792115a405c67521c91d1e3ad87468e571d74395419f8362067a0d1c1b10345200602c8834886306dc2184743818e1d0a176c06705d91e063fc8d468eef0e8c2f9878110150cd61d183350eee200225fc639096200bc0bd44b984f609dc7e6429f897e17e425c429985320ea414f4861892a173a08cc7f3018e1d7c3ae81190ccd213e0c48a46909743743e4484988be3582089c05f022521160318345048520fe063875d0e1d1fe634087f8906b19dc12c8240905b0fec2be87d48ff7174c1fc47d5a1fa11123b6c76d00011f16144802d03fd1e8e37b86ff17191e6e3ae80c70e1e1c4430485fb21a91e463e883f68ef300741eb477383c2143617582c6880f01041a584038eb61cca1f0c0c70c3d0bce3ad87c485af031c3ae87110e1e07be175852f0f0907b687881e28393210c3c840e7803a1432063c0c701ce186c1df83bb05ae18d40f781ed001e0b1c0e4822685af031c1df83bb05ae190c11240c78c7e031c16bc631106a34d2063c643077e0eb416b82f301260a543b980e70c36183430480c70c720bc41f040c78ee60efc1d682d705e6024c14a80e70c36186430685fb018e18dc25e82f1105a1fea063c643077e0eb416b82f301260a5431b82f1018d0f863b884070806003c27c83e1086d19266c486cf1b090b5e31f82f301260eb41df82d70c6e0a721e0c75f0f360f04325864717950f063af875d181219245e642d78c7a18643d180e704860d1431b8631018f17ec30682f3012612f41e080c70ee61d743bc87711b621f5467586d503120b5c65f47a385e6183430488350c6e18c421a87a2907308240f048358ee61864186482d901a166422c48298eb6165c3984821803a0f623b9c63d0ee51fee3af875d151e2d4c3238b508feb167402047738c7e1dca3eacd83092a) (q (ReplayFast.packedGroup 6 0x1a3e3478a9f87a22d9a54dcb5b1a9d1a3e1e380c70c96187c20a868f0eba031c38882eb078e0efc1dd83b5075a462c33c8d591536121415184450f1a43a44134a9b8c86031c41d840f05aa194a548c6f717f91a3e1e386451522105403a80c70ebe1d6c30686030d1e280c24182a30c3e19e454a86f70df2304a54ac3bf04520eb414b875f1af234fc6dd845f04e62d12347c0c70eba1c3c29783d10c8a2a4420a86090c0613fc54a8523004e0fa422d8443104a20ac8b091170d1e1bdc2788daa952b0f4430486030a4d2a4603a8a9115270f446bf8da2952301d420d8d849077031c1df83bb1076103a0afc15f19c52a2e1e88da2950307141344a7f80823492530c75b14c129ee897844094e7081c0ef4a6986060482530c7310e6615f41989130947311fc51c4a4d85a60702525c0b11b69291667e86ad802e1ab2058c3d1016101d63fc8074880729346bc82d7949635a42828c8a80eb29a4201833105ae01d4135875b077e0eec1da83ad0e6215f41518a45052e0c345308d2d0f1a29b624291308807100c534c075077e0eb433882a3052d29161518a450f35299625d840e94c744b442d4a61818e1d7c50f4a5f995a0c0c8914a5d85d60b341634a5b8e661cc452cc3490b3d2956338861e92ab25542204a4580ea031c3af83bf075a0a5c14a867109621b0251cc02303291306063875f077e0eb414b829509561b0216bc67509820b5a435c1890145203e253879485af01d41df83ad0f2a0b5c25284a7101d0b5e3ca84851b1a01d413582a305ae34fa407c2a3053913261df83ad005e00d414e407580ea13241518d3f10d60102264c0750cea13063ad86f50e62165c3fa82a31a61113637a8d6883d3081c0f040f184f6077a03ac0750cee096402c823e81631bd46d0407581e2132430686090c0617ec1df83bb14b211344078a3914b6087426084370a4601d425d80b10ca6291452a8d6c80eb03c43ad86730e661cc430185fb14b6167c0ae8057078e00bc05c807503d1296e1e880f0947319cc40780f1078e031c1df83bb006a07ec30f8621044d203e07883c7018e16063148d08889b296407883c70992031c3ad8d9b1ab235d433987330e620cc42be844d144e3462226c4c9089a1604122911f0465160600e875f0eb6160422d880f1b75113607884c90402083451c40758ebe1d6c03a80770b010e16226875f0eba0e1252cc0f1078e189c0638d0894af1ac45b64a559b4214046da4a4d949636ac2818ca2949714042858c96948b1d7c5af8b590d622d2a058c3bf07760ed41d680b102321e3251ecd5d04ee31ca51dc035043928e62608db0946f169c0f0466d8ff220343364a33891a452a405c491091a316a336c2f10ead046613b8273189d03c63ae875f018e03c431086670cca04643af875b0c1a18241df83bb085e087423f880a82331d7c07886210eb6046423f866c83d707ac3884a2f8f16208a510c799046120c6016886c8ef71d7c3bd40f181e2189c3068609004611fc2d2c43507d1113635a875f0eba2dac3588b7281e31134304860d085a13242fd80f1096a0e642f7444d81e213246ba8d9b1b1236c420b844d1a3218a44188a2107aa004400d85a5194128863ad881301ba110c2be86730e6120c63af875b08b6202e1328580889b13246ba8d89082e1fe46ac80f11b3611346dd80c70dea369c1e58d08889b00743af875b0c2a36ec226845b0b02091440583d709fe14046d384f90a5e20c48a483f890631f3c38081c290171d6c40990db0466201e1988732889b1d6c1ea881301ba110c2be873081e3113407887948ef71ecc3bd8af48f671ad43af8b0f0d662c4a3cac67500b611d422a46538ee21ad41e045ef8ebe194c35a8b3b0d622d02226c6750ebe1d6c31087b281e3113407885ef0c52158a1f9d0dd22220fca2f7c3c90cea0f82232c02d07bd1136313880a81e3119426487f9018e17bc0fd88310f2a201c51086090c1a10b43af8771089a03c43598acc8f2b1824306842d1aea36246d884170f2920c62f786090c1a10b433a87f908ea20c2516c41707aa28a62e983f69443354c6c1813b144120c6264875f0eb61a8c31488309443121416b4807818e17bc0fd86090c1a10b423286750eb6349469a8d290ee2105c40384470e6117be304860d085a11942fd84c9097a19d41e487f9018e00b41cc8a210bde289e314861e944b36c41048d3c944316b43cac475158511962fd860d099212f433a87f90ebe1d6c304845b0d4618a4313842d08ca158c418802d0f2920c606381fb0f2b16b42f7ccf91a1e346467e82730ee116b6102820d1a691326063875f0ce21b0a232c75f0eb6116c2c08685079210e403086750d4618a42b1846500ea17ba232c6090c1a10b404983990ebe1d6c5668ad111e213242d685ed08ca20c43ca4a1f8ce21b0250dc67508a9130631084c0943300a41f44a0b806a07fa503c56f0ace102a501c02302b527fe62a8c570c2127ee2cd84fa93f31eac1fb49ed882a19a24f5c2c9058e0cc417590ca93cf123422049df891a1eb24eeccbf197a0f0a4ecc7bd01ba436c2488277132e08c24ebc45f07b2275622184ff0afa13ea4e9c2e50591274629789cf89fe13e24e6c62f0c3d272e2cd84fc8bcf179c0d1491f848a247a4e4c3cb03d1270e1e5824a82971db43da814a937b0dac15683c29377) (ReplayFast.packedGroup 6 0x354a323c75b0c2a1ccc19887310afa0a441da83bf00ea1fe413482f30c1a17ec25a831914ae1d7c30187b3161e1b3c34386930906188c3f68d528baf1d7c3ad806d0d622c7a18cc07505e6295c30a8d9706321fe43a08d5514c201d46aa80c704d609dc1ff8c6b005a07ea2d4c50107ad157e1358a6c863301d4549429180ea0bcc3158625052236e43a480751b5a365c30686090bf612d4216874107810a4630682f30c063a0c312862b14ae1d7c3ae82911b3e365436783190abe1a3437b86ff163a07345c6455f9b2a367c6b2875f0eb6183430486030efa10b41e88d910a46140460943198ebe1d7454b8646852318943158a57052202c66da8d6d08be02c430682f30c063a0c3128db50eba1d6c2fd84b50e122fac37b8be8852318ac18c845f1af20a44244c61505e60f4452d43198d9e029430682f30c063a0c312862b018e1d7c3ae87510c12191c5fd8ad50632192c5e1842d156a30ec55b8bef0abe16a4390870f110242a45f385d70912213255bc6090c060f442914ab58ebe1d7454b46478ebe1d743ad8bfd15ae191c6004ab180ae05e40474a578c2a36ec37a8da705460c3469e4a3b877e0eec51d44cf80ea133c6d6482980da1d7c3ad8a5716a91fd600f817901f51306052868700d90bce3ad86150e621d74063871105d61c3c297857d105218543ad86090bf60eb439987f505e60cc4558855503421fe415184c119a632a45598c4f094e018401780c2956706240a791c702192ac6063875d060e1c42179c61505e52a8e1028378953307240514a8b80b6115a540c959014520a630a8828947b019c1204a038042007c174490980ce090a424c05b08e211523c9c269010d0a4636786af0c1a180c21c82910f26123443f8e830c56212454c487f8f021fe403a875f0eba1d6c1df83b504d234141248b1f0f371bdc58e47938d5e10e430685fb096a1b3c540474980ea1bd4545473b8c1a17ec25d807518d61b3c5408c728c93183422d85fb0976110441387970c921b3c50b871d950228f2324c60d0c0601d424183bf075a0a6c2fd84bb076a1924311862b1aa6343c13482490ef51926306860300ea120c22d83bf075a0a6c2fd84bb018e1d7c3ae8649103609dc6a981530cca1e0420a83f28c93183430180750906116c1df83ad053617ec25d83bb076a1dec134864912aa354c0a987f30f0219b43c6464985e209dc3f98d528b4b116c6ac8c6f12aa0a8c178443b87a2369a053c291014e2aa21f9c48f2295029e21d80a714060f7c32184850b4a116c1f945a58046183430485a488770a44063875f230e0a445018485018e1d7c33c86c304d610ea148c60d0bf612d43cd80a714062ac41ef86430ebe1d743ad8609004610d41f4845b0c9221c461c83f3090e123c245871d05222f8c5f08689160601f448485ed0f26473c3a442918c86183430484351872008c1f4845b07e6121c245871d0eb60efc1dd86470dee0a44568471d8ebe1d743ad8751014a2f745ed873b0e3a21fc3a4464980ea1d7c3ae875b0c922f7437b8bda953301d43af875d0eb6192454c4a818ebe1d7454043f3818e1d741f94a81954630223cdc6430c1a182421a80a714062ac41ef8a810f3625a622d8968950336343af860d0bf612d46dd88718d9e12345e5479b9b1a031c3ae8aa9090a0fce22083f3104d029e55783df15621834301807509061824321842d14061fe43cd83cb014e21c422f87f9018e18342fd83bf075a187c33c82a3096a0a5c2f78d7490e301d43af875d0eb60efc1da8bc3178e2f1455587050c8e2bf45408b78814f0f2c304860d0c8610b43fc80750ebe1d741df83b51b1a35e422f8bc3178a2aac438864715fa31cc561826900aa11940534ab187be2abc3cd87f900ea3614063875d07961c4417583f9104644b4151861f1a7219e41ff81e2955f031c3ae9110955b117c555c75f0eb62f0c3448bc695032a045614a03940612146be83df1556031c3ae870f0a5e0fe2555c7f91a96031c3af875d104644b438882eb054634b40f1826b04e614c46cd4a0380ea365c1ef86430ebe183430485fb140612d46cd86cf086a2f2a501c60d0bf6280c25b8aa98cf221ba501c6790e9e34b43e3c30d14b510ee530878087bf0f7c3fc843b018e1d743ad860d0bf60efc1d68aa90796187c33c84b505461c3c50182970e6a0e143e34aa987be1e6a52dc75b0c0617ec52d4a9b806a10421efc83b07a2444c21d83df07a20f1c55382a30d9e1d7c3ae83bf075a0a5c5b58aa904e62a6a554cd310dea34fa41dc0c7078e17aa3dfc64310760f02347c2f118dd0f7e15183c708761054063918b00ea190c3ae83bf075a2a4414b8db707fe1a3c3df83df15c52a46063875f0cf22a44360468f80ea1d7c3ae83bf075a0a5c1ff8b6a88770a8c21d868f0afa1d6c39a87c307a20d240208cd30afe34c23e1c7c31a592a9e063918a9523031c3af83bf075a12c433c82950d8510ee21d879a8c8b009c1f4443b8d1e15f4322843b09f5191620d8d8c8877031c3ae870f0a9e18342fd875b0d1e15f43988679096a14bc38882eb0c8a106c6be8cb5154e2a8c3af875b08762a42553c60d00ea180c241851d154b24446474aa38ebe1d6c859468f818e1d74387868f0c8a1d7c3ad879b0546280c39a8c2106921bdc0208d3e94071054279859b1406010453f84171a51)))) (q (q (ReplayFast.packedGroup 6 0x105432e8829101611941fb8d8488cb25543438b50863302c4053815900ea360c6338dad0e1221943fb844083d708a41da83bf00ea047c134824502b202c43068609006a00b43f980a71b0610d46338dad091e0744135895508b6117c50c8d6c83a302c40538d8302b2319c24780751b5a183430484350bf612dc0c08db10bde192450c8398823f000c05880750c1a17ec18c8465023e00d405384b703a2074c3f981e718ce36b40c0880d1b6209dc40d41d18162047c01a80a70632031c3af875d099e07ac333411f955e047c23283190162074405385ac83a308a41df83ad052a1d7c0198a3b0b5a194c08c8531081247740e846538ee210143d8411984520464347411f88ca0efc0018009016201d430686030776074c32980c70eba1c3c2328037023e1d0a232c319000602c4063875f0eba00b4017802b014e16b40e981d7040211945578665082a1c4417282eb0e4116b605880c70ebe1d741df83bb099e08743334319863200bc058875f018e1d7400185ad03a611943328415005600b410081d70e221c3c17282eb0a5e1c863908379154a32d2390c3bf07760ed41d68ca9122228d2354cd3d0d272abc1bc82eb0e8519760ef8d3c863302c400185ad03a6002403a860d0c060efc1dd8319006a194e068822502a6120c04545ad845202c4063875f0eba16b43298319189600d416a8a3b19f2199c1388d0f04122a0a329c0b1018e1d7c3ae83bf077600b401780a7043a199c68745ad8162031c3af875d0eb60efc1dd8653005a00bc053821d0cce16b454487ef150d194e11480b1018e1d7c3ae860d0bf60efc1d68319006a00cc16a8a3b034a034433385ad145623bc5418095189e191e45385a5802a437a18cc229018e1d741df83ad0632060414a81f10e210c66001800902b20c64637880d03161694045415981622a7c0ac80a71b2a1fcc68580150ebe031c3ae8667040201d46cb87f91a9609244c343118cbe0f5a179c0b11075056618883bf075a056414b82f30bb30f1c2b1c0b1154d0566179815906220a3c54842f3862209ac69680b1018e1d7c3ae82f2862334b405880c70ebe1d741888a9f0ff235f40538d4b1b2a09cc33386651b36080420a8531090a0fdc411912d03c20bac38845138d022112188cd2d0162031c3af875d153e0bce6be80a71b2a199c3328201082a077c3ed914907f214bc2ec415998be1fe46a58d2d04e201d46cb83bf075a0a543ad860d0bf601041a4844f0e660bac33c8d9b0976443c3eb90db0462206c54f878281631d6c30a873302b2185405882f30622317c3a787c286230564179860d0c2a031c3af80b10d8217ec0498a9f096d0a4612488a08327061404641598ff218543af80c701621b0c13586c1090a29840ac80210ac5056614883111a861834179860300ea120c0ac8d550c2a1d7c06380b10d861b0430485630a26064c323865d0d1227144868047008a2aac3298ad48cbb1854063875f01621b0436181930c1a0bcc301807509061d6c30489c7121e011c0228aab15ae194e32e84368c8f0ed41df807504d223cc4b78047008a29122b1c29100ae158c30b800e86230eec1da83bf075a185c2b18137190e01d46aa875f0eb618ac011831119fa09a46ae82e913920f8c1698d4f0a0a2e245c5868915ed158e30a875f018e02c436186c105e618342fd82d5016e12da0acc0751aaa0efc1da845b08be350c315802304d20562188c3b5077e01d43158269004618543af80c701621b0c360819304e90c3629383e682b318543ad87310e660a4402b8159011d0a463ad86150e660cc4398857d0ebe031c05886c304d61b0424282f30c0617ec1df83bb076a0eb4020859f0ff2335c3c6874f0346314c8938a5e83971d7c3ad86a881630a4403a83bf076a02c40e387f904d102c63fc82f300ea02c46cb8d9b05220c3431281cb1b3e36543678646861b0bcc0588d4b00ea0bcc0588d971a1609246cd875f0eba1d6c1868d950d9e2c7c1888b1c863318342fd83bf075a12ec14d877a86230bcc37b8d9e861b01d417980b11b2e342c12482910402188c6b28d9f21ce1f2c86d831905e6366c30a875b0c1a17ec25a87b3100e08ba058c0b10c4a0a441df83bb062102c603a85630c560c340588dac8c971d743ad8c010d122c2a186c2910ac6072c30682f30c063a0c315861500ea295c151830d1b721b3c54a87f91ab90c3603a86f50c8e1b3c6d1830d1a71191e3af875d0eb6191c5c786fb1851158e2b1829089130064526429189120a42323c75f0eba1e8a2ebc02f10d90f7600e83d48783031c20784c90ca50c6637a83d11b210a4618c829100ea0bcc52b86150eb60efc1da87f904d21cc4399857d06620f0435a83dd0c8e09242eb822f0fce1f7c5ae90d10c961a4c6b2801d03861bfc6cf46938eb61854399833114ae0f0435a807505e6191c18c829107ba092411787310afa1f9c5ae864b076a0efc3fc82690bae1d7c3ae86230e12367c367879a8c970ed41df80750ff209a417983dd0c8e09242eb848d08861a1c43f8d8c8c8f1fe46a5848d0f010f76685848d1a090f0614883b5077e01d43fc826905e618342fd84b50632295c3af875b0c060f045888c0b0d9e1a2c5f584830c46192a1e0c291076a0efc03a87f904d20bcc30685fb096a0c6452b86030c8e1a34349848307ba188c1e0864b899e) (q (ReplayFast.packedGroup 6 0x262c2268d7880db01b40e842d58bb2029a036c06d054f0bcc053406d80aa015c05382a700da10ea153c041014e02dc063860d0bf612ec0bd852f02b21d743ad860309ce167c39a871106620bac1518cd3189e15fc559406d80ae010403641eb89e6167a036c055077e0eb402c829b0c1a17ec25d805702ea01b40c5815900ea07ac122855b054e1b5416a818900d6335c359865c85ab1cec62787f318cd0a9e0ac875f0eb61ad424886b116da1bdc63941eb877e0eb414d860d0bf612ec05381590ef607ac24883d118c507ae1df83ad053618342fd84bb0316206c359871c83cf10ec05341cb8d020d2c12041918d0e28320bac0fd0bf60eb40d281a100ba0744052c01f00420eec1da807d85d221d203dc705170501be306860300ea01ba036c0fd0bf60eb4233806d034a01d43068603031601cc037c1e7090501b60c58073014a01b43448751039601bc03d894b125625cc0d483610b6205d403e87c1099645fc46c84cd11220aac26885ed0e7e063c0c883a30e3e17ca03dc06f039601d43068603031601cc24180a500da1a243a881ad0636159403d81eb031e064415382d506c216c40ba84cb22fe0e8c36885f285ab284403e88e0854f05640c584c1012e1104417803b0ee907ae52089f700fa0d842d888ed02ea011c2658a6711220f6c39f870314ed01ee03781cb031601cc03d80710c1a180c03a818b00e6120c01181d1814e0f1c05b800e80f718343018075031601cc2418023014a01b434480a7078e02dc50883610b6205d43e084cd0bda17c447a406f8c1a180c03a818b00e6120c052806d0d12029c05b806f010a01ec520897311ea04040238b17160a0ff41ed8b1301762c5404b870318e5072e306860300ea062c03984830046029c1e380b70ffa04fc301806d014e05642fd86f707a2167c0e5857f1446278c18d856506bd072e053860d0c0601d40c580730906054c05280b11b4220ec3678da6831701d454980a680e7130403941818ebe1d6c0c08b0916361a1c58c4181848a1d7c3ad8b69039504ee01481d2823301d46d1845f1ad1029e0c080a70cf21f1a053c11903a206040ec80b1014e1fe41df83ad052e062c6a984cf054d04660c081d90ff20564058860d0bf612dc554813b03d604643c0866d18a504663fc81d9077e0eb414a80b100ea1d7c3ad81190eae2d445aa8d850d1211920f5c15910162034637413b8ff206040ec83bf075a0a5430685fb096e02c4053815900ea354c6d687090276206c17841d18302010402e80b70042003c4e1861d14b50606058875f018e1d740e886650c1a17ec0c081eb096d074605880a7054634d20c0c0b1014e0b5469a831903020742178cdb100ea36b46a983bf075a319c14d82770cb9074603a80b1014e36b40ac860d0c12180c241842d1ada117c1cc8bc083030c6417880750162029c6d687f91aa602dc0ac875f0eb60efc1da81d104d22c44587868712aa09ac3d9886d030236c218cc0b1014e360c0ac875f0e12123c298829318cd074617880290162029c6c187f91aa602dc0ac860d0c1210d41f4845b10da319c0e8848f04d62552178c0b1014e1fe46a980b7077e0eb426782f110da0744554829a85e31834304843500ea02c40538dad02b2180c2418d6d07322ab216ac0b702b202c4063875f0eba18343048665054610bc16a886d1a5201d469c87f9077e0eb414a8c4f0302123c178881a85ab0a8c69480751a720eb41dd83b5077e1fe43c6815905aa0a546278181091e0bc432e42d58eba1d7c06380b10c1a19940f5c609085e079e05b886c831702c43af80c70eba199c1df83bb0439047e00a888e816f05640588075018e1d7c3ae83bf07760ed41d68009000602dc0f5811f0ff2029c3c08d550f1a354c01686670fe6062c62981e704d2123c0c08d590c92022a08fc1eb016e02c4063875f0eba0efc1dd83b5075a00d43c6883f081210143328d3507be0b5408f41eb8162031c3af875d03d6199418c80b10ebe031c3ae81eb0cca10543338201016e1a4c3c041eb816e02c40f587f9014e354a0f5c1eb0633101441f42d58cfa21ba0f5c0b703d6101c6a941eb83b220fc20483bf005e002c05880c70ebe0eb41ef861f023e14c433e8294823f1efc1df83bb044a00bc2fd83ad0066069426483c10ee22894637809b146102de3af822903d602dc16a802f023e04642988409107d047e05b822905aa07ac08f824502b20efc1dd82310fce197c18c86531a6a08942f7465380ea34e405880c70ebe1d743328153082a22dc6924319816e08a416a81eb077e0eec18c8225149617be55786528633047c12282310fc2431405880c70ebe1d7435440b783d608a41df83ad063217bc14b80b715511aa6333820103bd17be0f5811f048a031c3af85ad054d0ffe20a83f6854f17bc0ac80b1014e0ffc063875f0eba1d6c30685fb096a197409d82a70cca10541fb881d21b60374119844506621a3e2be87348cbb1d7c3ad846516a917be05880a702b2031c3af875d090a14c438486670cca080420a85ef1a520a9c8ad45ef891a1aa21ffc0750ebe36b46c283ff090a14c43a043ff81621d7c06380751a7208a43ab83ff0b5b19e4361431983d6047c12281590452000c0588075018e1d7c3ae860d0bf60efc1d68295096e060408c82310fc21f9c86e90c516ba0c6433386650402) (ReplayFast.packedGroup 6 0x36e0088005000600843cd81b703661dd40008963102e434422d83d7011a036c12281c28f370ee40db81b103660ef40da812d008a3294090879b13e6280410e81e501721e84509479b836a06c40968ca5024201141dc81b7077a035c3cd8a9d14a208740f280b916521e8604a8c488f3706d40d88121077206cc1de842d058208740b08ab914620504666478b8c7e07f21adc60b0c0a0d6a3c1c52d12051e063c387648efb0c140fe477b86761cca3b8c325063a07f20f5c02122e903ae17280ea818316cc2ee81ea817f02fc00480c08ebf0b1c3aec36305951d6e31089cc8eaf123c3d64751892a44323a7c31f055e079411241a38ea20b2c8cb8391034615243a74751872a04740d1874f8bc213f22e4c4710b911d262b7856708211d0e38c87110a821caa131c26304ba01ea130c25b04c201ea3a0c65f10b11cf603084a708a91cee016863b11251c8631a86688e3f18fc30f471d8cf612ac22a4709861e0142382c7a1102d1c0e26c85df09791b5626b86ea8da3008423a826501151ad654c88668d67016412882408d6310dc20846a98c4a18c48c546938aea15c416c468d8d060e4c1c689088d171b04365868985662142343c0290c5621ec22b8a190ade177c2d984d500f919be34185f305da103c0bd80a78bba029a336c26b047d199e33e823e8cbb075c19281d28ca710741ea464b8f7220ba324c4e10de118762ba872a8c2300b431d829303fd18362dd807c8c13154c0934603842618d40e9800303f917ee01a817a8be7019c22a45f18e221c642b5872a8bdf1e2c40b45ed88320f52026c095009917663208a0a8b6304b4029456587a219422b1c5df0bc613f22adc59709f9029e2b480a68a37124422244cd8c8200d426644cf86461caa12bc257067b0cf412044cd83f6090c264c23f071a0c7c1b244c184860d9411f411d872a0474233c5e5034911962488461888a464c051445d8d0628f21b2c2b506ca01ea226c50b07ad10ee0168402885b06c40da8a68884f06c40d9834502c110260db81b10805101e01281b3036a466a201c28901710f8628183d8820b08140ef89670fa5040e0d881b521ba43141fd81e10206041449643df804e03d21edc1b3036a03d21e8d14910b10f0e30c86130d561a9426e86f08783138437543bf8bca067a1ddc10d07f61ea441143b58ace0eb62f1807c873318dc38743858b2e115a1afc45f088108ee00e823a869f0dc40c240ad8d8202b4361434d80c219fc22b431b8a9e13e218cc32d069d0bc62378a1a85af08243288a6303c10b562b48577024d0aa600f80f2854f19bc09942a38af21caa0f3c951154203644fe41d18b2e13ea0d6c62f0db21b120c5c5b50b7613ea0c0c08f01120adc06841758bfe060c28d815f81f603d4193916c82b31b643534153a24a471405188a3021904c63399162808301044de41198082109a063c041126502de020895a816301044b640a780820aa2052c041148501f6020861080f701041e14075924a0f5a020c0410cfe0f2405883e080e714bc1fa406f88b601b6242845480d743440df4069803a0d341eb4041814e010403583d100d101ae03a860d0c06008c24140698082056430185fb0046007c01080690b3e01ac03686090c0614942018dab19ea15fc5f6406d8c12180c292875d0eb60eec1da82d705d22fcc03d8bf080d7180c2fd80690b3e010401080230316029c1e38159016201d406383bf076a057c08c857f0302462c1344069814a0106020873d014d0106020818b02b2074416a82a7198e01ac034806f00fa310a035c04105aa0a9c663818b014e05641df83ad08be32c402a81530546310c14d8cbf09221b3c03540698082074416a82a7198e32b40ac860d0bf60efc1d68055188612ec14d849104ee2d0a020c18b014e0f1c03a875f0eba1d6c1df83b500da01040398c290ac61a2c59182690042074403680730eba1d6c0ba8a7d014e0f1c2b183bf031601043af8c290d162c8c058883b075a015403482f10536246c637809516e101ce07e806d0082062c30483bb22da079c0d680a7078e1d74036875f0082062c3438563077e0ed403a868d163a09a4010815908c2117426080b70ea204b4098807314f2176c1c5884d1132460c007805505e101ce05383c701fa01040c5815908be02dc2fd83ad034201cc09b8c8a85e7176c1c591e883cf1d7c3ae875b13ca1a1c4f4404180820bcc05380b109ce20ec0f342f380820a9c88940418c1a180c03a8041090602dc43682f18d5e01b405383c70162031c30685fb077e0eb425d838523160a6a03ec4910c9101ce2fd83ad10da0692020c159031601cc036875f0eba2fec3ad8c010d12010416a80b1014e20ec03e82f1106e079a178c6b10d66255203ec75f0eba2fec03983bf075a356436786b31aa62d1c3f9829680831834301807500fa120c05380b7018e010420782a3816e18342fd82f080830eec053860d0c0601d403e848302a60efc113806d05460bcc1fe8aa9014e0f1c05b80c7077e0eb44368895053601041c281fb1a790bce05380b7018e18342fd817b05e321b415384ba8547183430180750906008c05383c7016e143a03ec06d031601d43af875d077e0ed45fd864b05aa09a2036c06d004601b40c5815907760ed415182f108be29fc00f802100f90bc60368011014e0f440638159016e))) (q (ReplayFast.packedGroup 6 0x25ce2d985bb08ad25be30a86130cae1b024b6c41707f1126602d849908d611524adc12b00a5252e1a382c88cdb091433643b58b2e0e141da8458928f16cc03e4939928213f2499c71b0731232e2bf90b691630d14164452b8aa600cc20845298a5617fc29448298f4a0f5a403c6150c261b0432a871080d310641028068867b095419e447388e601f23a1c0a708b11a1e07988b101f5093e127827f047d118e13989ea835f06bc23142f38c7a1d0a0d4c1a905e504663198118816f015c05b43a380460e8a266c4cd0bb105d600f8174861b1a1c22a42ab89a60c32065c2ab01951cfe237873e825f016c09747a38cee232a1dbc02d1051088e33a88068443088c1db822086ef19e41bb442b88561e8a496c01f15611b4602d86d0835b19c40d642578d02095a1c2c67f0709180e31286028813017c204443b80be10ea47ac62911e924ae2b8880c8ffb017c3fe435980c20d620f5c62903d5249e3208a9a865f018c21343198aea0c62151c32f05451a4e1e286928397018c0e549098d06242248dc62b1431244e00b841d07ad243e0e98005048124361e391a6867b1a0419e46d7882e0f72369c771058d0c36300860709aa0c32268c49504f61e12065c4d101961b5c36949078f7a1f5a481c307058d0ab6156829491eb008413281d291e7389471a848d1c5523be30c861308d20fa426a845491db04c43a345fb8c7a17ea470c631026123760d9808c88c70aac268846291b319c48a948d5877a0eac120823d00be0a72465c253047922de13580be914718bc49442838fde0a0a44cc1b7036229ac4898095169d225633886d90c5e1b0a3adc6710eb5224e1de83ab052a18ec14d46d385561b4a448c67500b611d422b48818c1e18141e483c5090521fe66c860b0c1e082c43dc42f01b521be5c284408cb7123c13889548c23124413b8954858b19e439c42838e6a0ecc3028746842b19fc30f419d860a0b1c1828679058a18ec3888e81065208544328731068606742ee83290ad618ec0fe81f90006002c01a80310506187c2aa807b09e61cac1ed862505d1085631d8679060a3a044328343058a1c442b5872b033a07f40fc800b050604c403d86051309067631d83050e223a042b5872b0cf221941a182c50c22196c0ce82150c3e0ddc03d8a1d07920f1c30784b690cb0c1416542c586761dec1b782c4909b12340ad83ed082a116c7cf89468f270ef41d981b3036e1e4a2dcc5b9030920ee41d8e670a063e8a41fc5b9069d20ee28085051cb90ce619c82c8906f0cdc16446b18fee1ac209ec32701da15cc09e4829851207ea40dc2770d7117ce34185f2901b0ca4395480b8ae6148a403c46f08ad1ff633e828f04850d5e1ab80a713751fe624884450f76209c01d912501411186248827b08c11fde20884d502f51fce88c82328fdf19cc39c47ed950208d23e3c45709a611623e1c2e105911f0620e820d1152193c3dfc8090f9117b600b85ec8f7712448a247b98046232a3d9c2c90f630c7416547a98cfe0da21dac4d3031613f41da84fa8f47145441a42d9878a0b623d0c3430f370c0416547838f3e1f3239fc2f10bbe115a2d1c6311251158601780ba899706dc0d983b30c1e18141de8483011a100c134442d852e02e2201c1b70366008404443ff8b3a33621d1c6050c1e17f430589ff086e107406d439d836e06c41de83ab017e02ec0168296873706c40da803114d10df620a82010cd50d864ab810114610d6e8a483fe86b306dc0d8802f094e02ea082ccff020a348a18bd13f037d0a9e10286ac8417106466e41a7803e02220cbc41901b5063e2a584f882ef0814652417388323512099cd2b114e341a097c1b7036206cc05c80bf000627ba074c60b0bfa183c30289ff0a06318206dc60b036e06cc30281b50046007c06d88dd11aa03a406c878281d306dc06d81b511aa06cc46e801f0042008c001800500220ee41d983bd075630c4644883302e6063c1ad812f120616ac2b08177036e06d446a81b311ba069c1b0879b062e082c1ac8133032e03a20bbc39b073a0a9c0bb418f836e06c447381b311ba058c483814318ed04be00183b9003e0ecc1d583bd004220cc008800501b6008c644842d040a28d4100820d193218d40fd826b041606dc0d888e7036a23540978173186206cc46e81a706b6240c2d587690f36436c1ac81bb02ee132c1d1818f06fa30f41168403190905ce0db81b111ce06d446a8123120a040463a40db803e036c0b9804507660ee401083bd075620cc0118c8900220d82216c3b307720ef41d5883306c306dc0d9800112c6434422d842d037d05ce00f802301b600440d981b5124e0d842d580db02e606d40d889390366249c0a18141135a06d44dc81b1127206cc493872d138226fc2ed838b0b461eec8e7874a86c301d46444173836206cc002801f01b631dc0b1859b000a06cc0d8801f01b631dc0b08163036a249c0118c890c16181464a8525136a16ac28081730996224439689bf06c21cfa06dc0db0046008400f81b50366249c30586050f42037c29689b48f430ee41d981b505d226423cdc00121a206dc0d989630386116c216c2450119036e00f80210046000c0d881b501b604b40228caf02460484175842d0a5e04b4657860b077206cc30283bd1a4608741bc8a011abe03642a68525158d16861dc83b30b41) (q (ReplayFast.packedGroup 6 0x2dee3d289128813081c5bd42db825613fc16682da822700b420481129737437c4534b9980be0902089c05f0225128e33f8d1509451d0e03084a7005e1d0a3b5c3c90ed51ae635c89ec972f19cc38f4b95891a2a4a4f6d0dd218a0fdc4f681de964719fc5914ab38cfe2aca574c6f520811f4620b87d115d12e4e31f918a89ef07540eb8201048a13dc0ef466b8cd60af43774b9185d62dd25c7c49115252a165428764971b15fc2224b8b89b22e2615d80d093db08044f64b8784e238c235cc6cd0d712e0e2d3910e82a706240a94b818426074a4e1c0d301fa04b44e14b7f802e44ca5bec189029d2c9631e8b2496f71b1c0df46918d2206fa18bca9710ba0914135831696f31bd481a4b7784e62cfa5bac18916ea1db23a1c40f0e8605ea58dc18916361db25bad13702192dce33f845894f3006c53c4b6d84e644cc3ed87e716d91d0e1ac84a70e861cf22f7c01b083a082448985ef0b612dc637a8ea496df09cc5b6c231123e077a5b5c68104852da633f84a286af19ec1ab4b678d023f3a4c6d0db13192d962488b3896c744d485e4b5f9f4e18948394b5b9f5e189483f4b598afe2d5e22f90fa8e831d044ae4b518a06244c47f8816969f081c59647158c26154c38a4b4d84f6028a35ac18909221ad25a5c017169310744b14b478a16297a5a2c41509fe0f5a5a1c2770fd9290623d8a40910f21dc4434b41886e103a59fc24904612cf61af90f519e12cee2858e7e967309dc2e74b37a08618848204b3589fe0f62599ce390c4238da598c7bf12b921de22f8876965f09dc11a4b2d8b4e03c2257c4af093e01f22a8c551095e05ea595c49120ed21de32f8b5d10ee0f72594c5b70b3d192e221864b029d2c9e37a8f70964b1544256817a9647167422b4b218dea3d5258fc6f51e751ad613d86b4944b092458e44a38946164c2c58a24963b09dc4d846b58d6a285a58dc7b5029d128e22c84a308ad2c661c98294962f15042084b15883604b41048052962708240ef4b118dea3a3a52bc4170afe117c52b4b0f803601d2586ca9d1e212c2e54d8fb095e31bd45784b0988be2c1e00d850b12f1295e22190fd14ad2c16247914496071bd47af4b018dea3db257fc719099e1c3a57ec3910341067e30a819e8fab1f545354afb891e440257cc62920352bde57b862b0c4e3ed2379c37714ee1b8c3794af7a0aa18a47cc4a6794ce188c31390a295eb123c2e7419f833e465c39c4ae595ca18a43108fc495e33ee4312908e95df3c143108f0095d7403c310900a95d3105c52b4ae7a08618a47ca4ae59f8e18948514ae39d4618847504ae1a11e188484949018eea123c4804adf8eea208c3a84add9f82189484d4adb8032132256cc4850efd2b5e7b686211ee12b5684d8621213d2b4e775862b1d850c5e103831714e52b0e2818ac2959f0ae44284acd9be218ac70e4ac79f1e18ac80c4ac38a023a12560c3930d852afe8c083f692f7116c4bd4abd9d1e00647d14abb803a006c72c4ab9803a006c7334ab7892a09dc0c487ec956b062475d4ab38b3a1162514c419145129fe00a8a7e956309243f9488784921f3c3f3888721cd01b622d806d07ed2abe20b8823102e0fdc03786d6955b44cc3f38922955712543d64a67a0ca188483047c5840e18543e787db037e19b453944c985a643621ddca6707ed0ede17583ba85130b340e041138c2a184c14487c5076e13240894a29945217b2423c6f51f090f461fb83d112b91a4642386909553139c52647838f061222553c6f51de92a9683f862121052a8637a8fae953f004c20c844c8ba7106428185d2953b1bd478c4a9b8dea3ee254cc41907ed2a5e1a38240952b1bd474b4a938afe4512548c6f51d852a2637a8f94950f1bd47e24a838dea3e8a410c53710a91c1600c82d30a160394382882095030b4c50649078d72241c5394a7fa1be22d253ec503003a083453cc12d083a244c2f7805294ef1854309868a94db006420d820d0b6129ae29b83fa94d309cc4d84a67882a0f9a530c6f520a1297e492891293430e5c0d044f19342204a1c4c57f071213c252dc305111d174e1eb85d314af14dc1fc4a519c421bd470d4a4d9bee1bd46f74a4b851607fa522cdff0dea381a521c5670a49170e043808b0b86061250ec07b143a182c2aa4a41890201f251ec4150a5e249a51dc29b0bb128ae0bc80f4944b016c235807d092e1152511c2b9057e022a50dc00308e5286630a833f05960e4c1214a13866e0dac12044a3894611aa508c36b04d1283612490d894170c9c2b6916c93ff06cc0db8086829b05ac0a6447386da0dac23983b106da0dac068808693fb159c29649f7860a07e2423c8470f951ec617483470f6127ce42583f693df0c1c22749eb872601020c1c183011d27a620c896288e7023c26f808688d711ac239434f869e022a4f2c38d13c91f1e30987c693cb0e3c2ec436786ce06123e3c53d0e9213e21d6c4590f8e0eb22fac5f50bee14b24f1c6010c0e14b24e6c6150c261b0434c8730833f17840cf49c78c2a184c36086990e65271630a86130dba1b021b8c08906e2022a4e0c4f9138213f24e1c139132903ce0da81b301e527062d9852c937f0bac0fc433d80b20cf24dec563096d099e133825f00f526e62bf844286af129422c835708a926d618282c6935b09cc539499184e6383a4c3c3471001) (ReplayFast.packedGroup 6 0x340c6248d1510c232923b5c28b0ed5220600b89e91a4d1f2e16680f28ed71a0c30783bd17991a860b983cd0d2f183c3028259090518260b985d3868e0a0a1f0c20d041233da153c5fd0c1e18cc31784bc852706dc0d88292845f18f430f41f189560a5a0b9c17303e201c41e682650106091422d860b0c0a08bc15383e10a5a13ea1f0c3cd04ca165c26542a7880e05ca117c3cd045e13a400b82a707c234bc5568c6087c31dd43b4881721b60f841dc83b3077a0eac61e892314690a9e1dc83b3077a0eac6a68c870a0625e2117c3cd099606dc0d88359045e12ac05f80bb04d600ac274801722661f9c11882a71a9913a630581b30c0a06d429180f4845f0f3426583590c1606dc0d88605077a0eac14b810f025e0a0c1988407002e149410a82a709d208bc1398d27174a174c65344e99b0e327c2e98cc4854f0ee41d983bd0756351465585d3190d08be89a822e842b34bc6a68b631b4907c603883cd02e6099426580830ed60a9c0b982651102020c03883cd0996224c00781f1042a073416342a782e601c41e68265099619fc1538641006a07ec0e3890c854f05cc03883cd04ca132c33f82a70c4a116c27485d5883a10646c044e9802e258a153c17304ca220438f429389d20a4c47b809b11cd0a4e0db81b10ba905ce0b9845b07660ef413484750d2e1a8434d860882e70f34122845b0bfa183c302843909061a1413282590d2e1a8434d8071054e24340b98cfb1a0607946118c49096e123c4aa826b0c761b120f2c5fd036e06c4307802d017202ec14984b482e724340db81b10e3e186c00587cb02e60a4c05c41738d5e183c1e6860b085e002c30d84390bfa06dc0d884b70d8a09ac0f2866902e622cc44e88c11176025c065417382e610744aa8c65091e36020f2c01d04020794356888f02e51f2e21c85fd0c1e0ef41d584b5073a0a6c0fd820121ce1ab43e787cb02e62d7486d8c21888608cc4c6c57d06620a0a32dccc51956184462042a78c0a183c1e6843900e2120c34d86a10d2e0964132824508b617f41d58c21131a0ab415384b7078e459a153c1ad0d8a18e432d801d054e30a41198331050615f422190fb104a434487981c3184a0f52614c01d0fce1f7c32f90d107aa0f640e18c258e0210746d9465b99ee33ec624865b1a052636302860f079a10e4038848304b20994122845b036e06c461280bf017609ac0178c2919f626341184c29803a26c41534c2588b6183c30283cd0872120c132825900e23084258848508b630946818c278832452a612c48508b600744374c21887217f40db81b10c1e0ef41d58297184202e405f802f0969308612283b9077a308c10e8c20984733ec68a8611189130862fe860f087212ec1de83ab052e0ee41d98c211aae1e34628849104f608145474c219842184469d88a71a3a248a610cc6d189a09cc49888a6854f0ee41d983bd07561e340b982a6983f1c846368c4d182709cc24689548e43123c308895504e234ea304c2451a0e182448683cd0c16183c2178d7b08321ab4100820d0e42364a304cd0707720ef410e8d2b054e105420e84191b26304c6bd45218a3e148403e43818066182218cc6930632108c4068380983b108c1124c1b8b76149a60bc2dd058d233e2b888ce982b16fc1b34c138c6619a23aec3050eba26d24fbc63f13ed30463a385870b7a13ea607c57109f11aee24a86ba981b07f415781fe8adb15b42b984f8981742b45ec8c098ad62032462cdfd1c0a12346fd45af8ace16f403e45ab8b5e16ac4624c058ada1552158c2b10a611a8e30986190d45300e34f874698030db41644bff8c56074a0b2c2b70576073a08ec2c109fa13ec077816502ce017408e4115822a003a5fec01d082e27e20c1c05b13fe01f42358182942709cc0ef49eb863a2a5c4f5885c906f185402c8a13106d2fee17b82df058d2fe63c4865f00a60f5c0958bf789fe03e25fac30b006207f25f9c33105912fc6319861e97df24444b082eb0f3e0b1c5f6c2cd17852fae31184290cd109fe146827e97d327f427d438180520e025f3c54709f92f9615e81d2977f25cc5df4be385ba2f8617b82c697bf18a43524bdd860e1c6218dc31b0a9e0c1c4818bdb827a04925ecc3050c7e1c625ebc9b305912f4e6fb8ec303123c625e8c9ab1fbe3f9c2828e6a93572f444d58e7097a3142c2819004979f12141784bcd8d9614c43178850979705841ca82ca979316fc0c24bc787260acc03d4bc5811213640548180978704b400980e497830e648bb8e810646188c3954bbf8ace0eb25dec6790e612eee20d89f8977312340654bb78b66159c2ee807c976b056c1f680a709f518360ad83e90ace18325d9d01d04f63f2a5d8c27104ee400a59dc50116752ebe3108bac8cdb0814453866d03bd2c5605a816895471894820475988322a8a3a9c0131629174e00d85d2835f1d640d741a98ea606a208cc03302312eb61e482148b63004c2d84abd95722af250dc02f14350ed633f83b48747190c1d14ba98796462a2a8c02f0aa1292e31d8a4a952f1a0454b424f80b2093a39fc6750e7d2c8e0328b229567019455944998cf61262295c63d0a552e9e00d9132974b06d40d980f519012e8e0bc81609743028c2be8331173f061c0b44af3878e2bca1abc05b06ad09fe13f807a96532ca43994b6b84d62daa5cec00d2315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502265c071012e06b41ce85c1077206dc0d881b307660ef41d580b9017609ac35f86bd09960a0c0b18331080e226430b8007078a0f2c50e856109ee0b047404561995633546428d411a9a0e2600d85370a060e22265c5fd0c0a1584265859e8ac306c40d981610f96132e1e58898835b025c1ce80710b8206dc0d88d7b035a09ac05f80b9090a132c2038c908997002c0098bbb1b2610b63129176835b35242e090ef0fce101c2b04097812e31742168d2b04e20914118809718ba10b4695827100e235ec2fe860f096e0eac156839d0b8206dc0d881b50fc21f9c86e90c51276077c17582091b2606b426583c50f82049429783f90096012446947c1806e2eac2b0c8b91921025e2e08561012d1ade1e29176812f1704038839d07560ab42fe860f096e10b404b82450c0a23042be86b70662236c2cf86790f81236e0d881b302c1230612281b103660a0c19882330fce058c5ae8c450cf226e463087c18796050631b8898812f09140db81b1036605042478d27124609c43f38b5d012e239446d8561088615f40a1816319b9025e138848f036206cc0da82fd012e27c455680d5080e32320a0c245028215844aa844104e2209c69390dd036206d417e8721808e0fda0a0c245036e06c40d988f911d2237c13881410ac3116c2014141836206cc85d833102820584668442d80e217f430784b707560ab42e083b9036e06c40d983b3077a06d46a4878d1a8a3144247842d11d2235c010808908b60fcc48a84410a5e04044138cab218a0494175804b03c110b60d881b505fa06dc0d980210112116c02383f2873b17f43078071096a0e741de83ab052e170412281b703660084044845b085a0ef41d582970bfa183c25a83b9036e0ecc0da8d491aae1e346a28c510ed609ec1f9897f008e23e2216c42d1b0e36643908c6c885b17f430784b5085a184460f8c58885b06dc0da8d7b1a56317424a827b155a25fc01c88f880e306dc0d883bd075601c401780550ac210b2038c3ab055a17042038071048a1f0429c8d57193e31b40098aad1a7514e61e385388f8317041de88c10c1e184c30a86250f82214436148c18b821c8e1e38722911f18ac8bb48818ce2289a2b0c1b7036212c42b047c18b820f1c30585fd0c1e187c44c862b0c4a002402a84bb168101c63e0805500e11c8e339863d144d01c612280710b82101c39147c1848a01c42e084070f820ef41d586af052e06dc0d880b90e451f06017872398a23134116cc3d002629a2038c3bd07561abc14b83c70b82091430585fd0c1e181404984bb0c7a101c44787c105061c8c1988349045a0bac03888990c2a19cc265871100420c64293815a80e322042e08407048a182c30282c700e207143648527155a21e400b8cd91ac615fc6b347c18bfa18142cf88750f82113a447c63d0b82182c307854b081605ec004888f086e0c6438748998b82289c30f862b0995223e1e381310846132a116c4c91102078c3eb90db045a35246a6857f19a922066958d2f0afe33423e5c5fd0c0a29623e0c2eb0992170412281c50d9208c43f087e7218a2d74160910f050634ac2be851a89930ee41d983bd07561322364c5fd0c1e1abc04984bb077a0eac14b83b9076635243c6849104f6089a2e0c3b3077a09a40f383c50c4e28e4339861f0c7a189c33983c50c16183c18a8434899309dc13d878c844f06dc0da897f11f2011454741e78d9217041de83b304d209140db81b30992079c044800d00aa19cc30f87cb11261a1430585fd077206dc30783bd044e10dc31e85d5096e0a4c6248c5d18ca31643e0820d11e22ee45624723836e06c439188988f970ef41d985c1036e06cc0f38089001a09a433984c906291dae246849118b1079e00381e7077a0ecc470826883cf007c364860b0c1e10dc06d841d07720ef41138c991a1a182c1dc81b3076618140da852d05d2079c6d944c98d9217041de83b304d2182c1dc81b70366183c30281b50c421324044801f044e10dc29682e901b610746868db31932079e169850b132a012c0f34767883a3542264c3bd076609a431086c9048a0ee40d983ab036a00143b587cb1102356c3b380f50992321a3b3c6211aa213fc3b387cf0cbe244a440c245077a0ecc36482690c4200143b588a10f95218686d8bf304651f2e6868d1b036606d43e580f5168e31f23e5c4ff14bd1dae00b86c9848a1b246a047678c1618140e187cb0a591b2667f88a10d43005467f45c184160ef41d9826908fe33fc00a85c08c130ecc1de847504d107ce1dc83bd03e51706105824508b60ecc1de826908fe358c6a08775226620bc3f38c2084a3020c2e04237987a31c410b850b0d91082e3508609088e05cc341806707920944122845b0106003c1058035005e00cc11b80670792003c01a80170ece437c453832f19a11d9e1978ccc846f0ef41dc821d0afa005c11b8c49194a2c6c0c4833112c61da412187a704d6027402380490fc908de00b81b7036206d44b1800121a2229c8738c4d194e0124025818911a1082e12c8245036e06c4105843b002e08dc440420b8416091400b8237846e005c5cd423793d2340a105c32f046e334466e8c4504161dac2f68cef102212543b34237802e019c1e4800f0afa2204018876b046e242419889e918b22c6c65942378062005c122826b046e21843ff90d890c3) (ReplayFast.packedGroup 6 0x1a7c4c2410387720ef4112403980720f1c1ac81030c661a0430786051252462c09884830c4a06dc0d983b30112252c00f87b0820700e41ac802f0c1617f4302832f068e0a0c31e859f0a9621b43584039836e02540d981030072218c65240398ba60ef41d583b9012a0ecc08185ab13ba106c0db86810c1206c421d8225194e082447881b512ae00e418b41038b56174c1b0841b036e06c421d83b9077a08940e381430992343400a8765036e06c4862810303be121445b46a9812a182c2fe86050d51050e0db81b310c6050a354c55509e61ea21b0c6810c1206dc0d8843b07720ecc30283bd0b5608943548347152e1c841b0814304a61d1c3994361836206d41b04721836e06d448289b7008a2b22354c681012a182c2fe83b30c0a15541e585350e1a0d1c54b918b18061cca2d5c6310d020ecc3028347050616ac47687328c13182c30784350b4610ba2d5c4270b55174e0db81b10876349c197834710ba0a0c13585ab0ba61f6c0ef8209040a36043548d028ba722e44a28c8d080e340a2d5c5fd0c0a0f241e5859e899306dc0d9886282df15f42e9416d82de05b43bb43e188b6246a1cdc60b0c1e008c43d4095812a0c1c29a4073890a01ca184c30903c5048e2488b8c812b02540048122812b025403881230527000c4ff41f183ae073c312822482a331346288c3d18da043e0098b6c812b07c42fe81b70366183c1e4810f0736048c0048003006619fc22b8459097a054414984070802182c307843507720ef4112845b036206cc0b183ab052a132c04a83e102e6082469143e19ad632645838db28527182c09180330c1e0f240878009000607c41d581b10366058c33f84590bfa12f40a8843507720e6c1de8225052a132411184cb012a050e14983e11a6502560d881b31462280456580950286311204ac1b703622a34518809511e113260f886050f5105460a8875b0f2505461538150838f071c693422d899208b2149c20504123432087c1b703620ef41d5802b00c2043c05d84ab07360a5a0f8c1b703620ef41d5839b0b560a4c0158061021e07c405d42938526000c0914293877a0eac1cd82950b5606d4183890302460e0400483c90c1606dc0d9860f080206044ff8173085e1824223844b039a3154149861f0c62132a2d5c5fd0c0a16ac4f7859e8de3209c41790c50d7b44ec34dc93b22a245022e0c01b0ee916ae0d8831a873b0e748a04559803a0702263c45b21f5065e305860f07de065a0b9c1b7036627fc0b98088832f10bc0cb43df8c4a2e02109c071011907f60d981b50a3a0f7a0cac46f0329079631a8928838f106c69941c5a06202820d6cd230cda33fa0d4c423106906460c88a0e812f45dc04b807107720ecc1de83ab000e0f1c00583cb03ae048c50e85fd036206cc302835d1d02167c1608282824706c40da81ac812f00348bb40718b8201c431f81c5012e06a439d81e5038e048a0d4c097038a01c42fe860f096e07f40d481fd038a17f430784b7012e17043148a768353182c30784350c7e0ee40db81b103660ecc30283bd075645dc33c8377000e0f141e5839b0d961a2427485250996287434d88bb113a22bc45988bd118622fc2d584c70ab206a20fec0710c7e1704109877d0b82189404b800b22ed025e0e280710b8217f430783bd075612d40fe829b012e084c4fb40978f96000c1de83ab0bfa183c0e284b503fa0a6c2e082450c1610d437882930e42132c31583e908b61af430880968d7b1af46bd46f18b82183c0e285fd096a07f413286f08f970ef41d585fd0c1e071425a81fd053601c43e0c63f233d025e6c380971b5d1c861de83ab0bfa183c0e284b503fa0a6c6a280971aa11bc630783bd0de2182c21a85fd096a31746328c6d18d2316420d887083fb01c40db81b1005a015405d41c580e200d431f85c1060a07f40e289b48d930ee41d983bd075632448988c868cb7196c65b44cb899617546af42ad855a363a35ec0971b251586109863503f10ab637a8d9c824700342f540978c1617f430783ef083612dc21a829280e3170420381230ac218dc04b86bd001a002400280710b8217f430783bd07561b240ea86150c5221444ce82ad096e1b12364c5c1039a17aa35ec00d085a17022b0c5c1012e00341dc83bd038e089427bc62f0bd5132e2ea841b1ad5048e04b8071048a048a116c2711aad048e004822d036206d427b8123099614bc6958d1f1a76349c1bf84c9144113de0db81b10bfa183c25a83bd07560a5c05f822d09a2040427b856104e209dc69d4561836e06d4118897f11f21f8486e872089ef0ef41d58297036606d46c384b9191a28544bf80d5163913462688d7b0ed6361a268c48f092a3662080c3bd07560a5c2fe860f096a06c40d981b51a92355c6a28cab190a123c2648a1512fe291c06a81010f59132e0d881b50242048c175852f0996355c2688d448997248c1ced0c7127508b60db81b10bfa183c25a83bd07560a5c05f822d18990e263648d56845b31b41168c50828331b462884631899025e0d881b5012e050401581ad860e04820a0c141194e0eac1d983bd077217042038a3500e2349c0d6839d036206cc33c835d19a218dc44c83c50796348c1c48d2e828301c404b839d0b8209140db81b10996351433c8407191a22e43f3823104d602e400581408997132c005839d0cf2)) (q (ReplayFast.packedGroup 6 0x11604c8d6300b6020c2be81b1036600043b4876521a2436c86280d9008a058c66c40d981b611d402d80f70c160ecc30281b501b227fc00f8021191233fc0968d770d3e14b43a382d313861bf44cc40d980b6020c2be8283066206dc0d881b3048a08cc6a0868310c610ec0d640458132358c3b291c50ed2436c3d3800121a2020c2be8283066203dc0db81b318aa173c0c4826b013e036412282331a82218c1768cff037e080407b88a9114e01146b58d23020e0a9c4df40d981b611d46b7805b01ee06c40da89ff003e00846448cff025a24f44978449049208fc6a0409981b6116c43740838132315406d808301e605dc2428d6301ae116c06c40838132315402a80d70106359c1ac8d5f01be19fc22c84fd090a1eba06fc0830b2e359a04cc0d70106359c04980df0ba6026206fc0d701b6116c85b8d6281af004c64484070d41026618b83310b2e0a0a041c0db0c1617f40d8860f0106035c04c80f3020a037c05b8cd8820b03dc0db81b3107a27fc66c805510e103ce34b807081bf03dc06b80990312315402a80831ac6036c22d81b70362004400180bb090a03665c2843e81af181404184e70bfa06c40d983870b3d02662738099003e139c2744099836606c44fa81b51286182c3028c890a4a036453a40838132020c30585fd0362183c05b8c5505060cc407b81b70362336418b8189007623aa04cc08309ce03dc04a860b0bfa06dc30781b506b2357c2aa8537122e276c217804717a9020e2738083002213a40098c888107036c223844b08ea016c0db81b30c1e0ef40418863004235044ff82450132315458e91331ae61f9c118826b17990266097826b1361020e06d844700b606dc0d8808318aa04bc05d817704d600b4122810481070ffc07b91330fce036c23a8cff088e139c0a4818916360cc404c845d048a020c86c82cd01e6182c0d88605036a322429280d701be24fa04cccff1ade06dc0d883b3077a35041348249046228fc04c88e281b706dc0d980db0286132c122805b034e02242018c89002233fc89987cf042e35da0a1c0db036e06cc0a18c550072084a0a1c4cb00e20d1c141857d01ee036c2518cd9099601c46b183a300b200440a184c9091e357a265c1b711b9128e0d881b3070f015c1ae414981ee1db43da814881b7036c0088387074706dc0d9808d01120164038438781b600440db81b3070d0e6e5b182730eca0cc48834133808a027206dc133164619fc0db81b307660ef4046805b034e2a2c12286090e760e1422a857d0f1609a41cd83a301ee182c307843701b61d9c2ea84a5163a128c64f8daf14fa36921d1c0930fe604ca1cdc3bd00b61cec0db81b3011a0ecc134867f08aa182454583ab074604bc1ac871d052e0e6c2658635175d0e8e1d18c650fe718841538bac8f17091401c848500b6182439d80f7000243440a1887f099230f463882170fe5132658d85cf06622daa099c1b7036604cc264808d00e20164304814310fd1326197878a846f09ac0b7c331228505260c48149131a052a099c78b036e06cc4318039026606dc0d9808d00b209643048245003e05bc62e8c4918d2117c11b416f81ee05bc58d413386621e2c4328283000243443ba8817105e17f4302813f0b3e06dc0d984c9011a0964122889d13ae04ca44ecd11114e34da44cc72b0e1d21961988864912718d4098487b8c7e1602144d0cf05111c76030871c90e3062462a4835860a1762402c41913f11fce6248359032e340a3e5c27722851e2e0db81b304251dde319875b14c91bbe3389166829706240a546bf99aa09cc67746b199aa24ec62241a7836e06cc02d81a68cb713fc87d4609836e06cc3bb40f7812a03dc6644173836e06cc038808d0c1e18141de83ab0cf219cc14d848300aa05ca2f4c0710bfa183c1de83ab112605dc35f85e909690a4e006800713fd05de0db81b100aa0a4c05d4173804627fa07bc095077206dc0d983b301ee1a7c0b9805910c602244ff82e904161ac4657417381ee025434f82cd036e06cc0da81730012016c65b8071011a116c32d80f509fe1bd465d81fd195e101c652801d01ce43ec100857d050605dc16086088cb706dc0d9809501ee1a7c0b9805b00e2023422d8055001a0ee41d9860f0c0a0ba463a8e83160e32bc23f874722ee02546608cb7188232ac2fe860f077a0eac662865b09761bbc14d849104ee201234fc3b90766280a0b9c095036e06cc0b989ff0d3e32ba3bec3310fe51ac60fe877c8c131e2c65345d3836206cc35841e7891e27e207bc60901ee079c22d8095195e06dc0d985d300b6023463a873b048a329410b8ba70f9d079e22d8095195e06dc0d98cb708be330404681eb04b2079a07bc5d301ee02543048caf18ea006c1ec8817012a31d430485c1195d1df637a8cba81ef02543048caf036606d427f850b01ee31d23bbc089041627fa39dc1b70366008443181728c1302543048c750e760b4c3908ca48e7702543048c750e42329400c8095036606dc01190d9048a27fc046805908fe32ac5068cc08e43008c0d981b7080218ac0eb886300e100e602f80388d63166403281628d3f10040384609804e03ca2e9c01f01e516ae0db81b308010d863058605231d0c5e04a8cd918aa2c6c65741438286071e1a38864828700e43408605077a0eac1a38a9710ba0a7429c87331296) (q (ReplayFast.packedGroup 6 0x12d404a82e90052011c0e9872f04020b2c1758305146e02da04ac5fd01b6037c30780390cf212d43408083036e06c41de83ab058e26d41758297016e44cc05f87db028208b40f1404781b6011427d803905060cc42fe80df0c1e19e425a868100e2185430c809503fa020c014887305821c4449583df016e05dc89981510fce4504080403981b6037c02281fd078a0ee41d985a300720a0c27e83470a5e01c407082e90c5600a438f810303a500e602280db03fa020c06f809f17b21dd441791330fb6168c30583b90e561c4c175857d0072011c1d980e9068e23544a587b104a626ca074c1b703620ef41d58297017e02dc0f1822d18ba31b43b58444816f06dc0d883bd07560a5c05f80b71899027e06d80df008a07f41dc83b30a5e13cc07082e905b221e420a845b0afa020c3ba882f10aa027a070c0450b46036c01c804701be020c07b81b703620ef41d582c7136a252c1758297226602fc3ed814116ea1ac405b4047808a0f1430791770c4e29da01cc0450b46037c0fe83c501ee182c2fe83b90766183c1de8485096a26f431b804722ee03a401c82e90c4e15f45e08bd7058e2144297833105d61b0c13589110d91037e2fe860f0b2e19fc2ad84fb01d2152c06f8451069a12f206fc04508de1aa206dc045036e06cc20080db19ce03dc04185fd0c0a167c67080e919de037c66e853713bd037e06d85fd0c0a167c0748283068e33541988083228609ac35f883519a1036e04180950c1617f430280df01b6167c14180e906620d1c6a680e10429036e06f843901b5037e06f85ab0089037e2fe86050b3e037c074c045078a0ecc3029177177a189c3a340df85060d1c1988083012a182c2fe80df1a9236645b18d2b01c30c145ec85550bb209ac8a140df85060d1c038857f01be1214041914481bf0a0c1a3817701ee0a0c19880830afe2c6c04a83b907660ef41d5829b18a231b45b18c4d060a176450e876b18b214dc60340db808a06dc0d984011b1d035631b85cc813f110c6bd408381b603541418347013e0c140088083008a06cc0db8401074611fc3c98009013e0f1406f83db07c607cc2f481730c3d037e04185a081b7020c0228011036606dc20083a308fe015c197879281ab01140d981b7080217f4302859f03fa035204fc0d501b6004402c89ff0bfa181402281b3036e100421381fd0b3e0a0c11c809f01260e8c1e2809507b609441f1822f006d036e02280d503fa17f402281b3036e100400883bd074611fc04183b304d220f43c980090756027c04982950772183c0da80f506c2087406d84bb071202dc138822709a218f420740db802201140d981b708020e8c0da80f507c61ada06ac08307720ecc1de83ab002a004c419409f8106011400881b3036e10041d1847f013e015401c8792813f020c00a8c488107011400881b3036e1004431807113fe015404181fd013e004c61e409f802201140d981b70802218c03889ff00aa002441e809f008a06dc0d98863080217f430783bd0756011c25d829b0f8202de07b83b903620ecc1de83ab1a5633443c68d3b0922062413b8a46813f011404181fd036e06cc4318011080201c44ff883d00aa002431581d301ee17f40d8860f077a0eac0da81d9052a011c25d822d01321344523897f142a062406a8c76813301141dc83bd0c7a152c60e8410812f12442204083808e01140d981b70802218c315801100e2074c41e89ff00aa1c842fe86050b3e0a0c16084070c16149c0ad8083082a0cc41d1845b012e02641fb881d01ba11041564099802201140d981b7080201c44ff80550746116c6a28d7b1b0e316413b8a7a812f01140d981b70802218c315801100e2074c41e89ff00aa1c842fe86050b3e0a0c16084070c16149c0ad808301ee134462c8c6118ba31b429b884c810701141dc83bd075614e451d8c1c808f011431583c50c6e455c30f867b012d0116041804500ca06c40d9835c808b020c06d80450416116c30585fd0c1e02640238c77160e33ca023c0450106183c06d805b0c16082c2fe8099002e02dc1ac845b12c610543b291c50ed21e9c4bc89ff000603dc5a580df193230f43198189081e03842428047013d037e20a80f7025a03840c480de81c3105407b81b7036206d408488d10a5e012420889270fca18cc08140df89fe020c1ac80db01d2319427d8633088e103a05bc08301b60114105860b0bfa183c02d809913fe1cec0cb8c8d016e340a06cc12d12c21e7c07040d78c4219d405cc3c9062902de02280db08b603dc09681970e0a362a04cc01f0305020e022808301b6116c58386050c1e036c06b8045002e082c149848308b62d2c4b18c99083204c43198c8c81070264302860f01b6015c24180b7036206cc0b08331036e0114105883d0006005c149845b0bfa020c6a481971696258c8a18d7b1b26105413580b881070264041857d01b6116c2218045002e2e1205cc0b90eed02de197809981b6011400b845b0ed2037405b84ff1b3a33cc04c88cb0afa13ec6d440b7808a005c05b80da81af011400b80db008a007c0da81b312f603d205bc45b12f102662218d9c808b035c02240838c1617f40d8860f016d01160228485010615f406d860f0c0a02646b1848301e60a4c0bb8c550ce612442478d731abe18e430f869d177902660228485010615f433f805b08b1) (ReplayFast.packedGroup 6 0x84e1c5874a814f029c2ee802308f2084a363c03106061aaa063c023018d1afe234807c8d6f105c226468b8d16274a358c20708a517861e5839911b2133c74045df800600142ef85e101851aae1c482c6870f18bc1c34087892e021a267c6210e16303c26741ff981a07fc3b883628d53188c14946a185c623f2154c17905511a7e03081828d3b151434bc51900f91a36013862b0d170b9409dc13b058d1a0e044883f011519be182844e8cc300643ba465b8afe2c12324c417088e25b2282c6230822103c13186230a090fd620c801707ea1114297857d07ae13fc27a4109a26e0422307c59117cd18360118038809f1e04027460b805621b2197c4ad065d0ace33c83770d960acc58c439d85920b1c19882eb07391826172890282c30e341ca816084cf0234355827504cd10c6338843088c30624230460580aa2592218c6290f2a11d413286d1095610c435345fd80f605242fdc21903a517a61e584f685cf0ea417345e5802e004c74545d58dea3d222e9c4951671173681185c58dea40aa2d7c2f5182d16b616e80408b57181c8ef45a18006167e31e854b09fa166627c817b82f61fdc2ef85b30e9201f22aac54b1381065e02d81968a4b177c269807c8a433cbc20d8f348a0b178c10941a7884618cc311854b0822102c00181a9034e13f2280c3c717e113a602d818282770e340eb81d5063e04ea270c571073113461d283b10529133631b85ac889b006c22644cb868e1176164845d059512be49a894f0846178c25742ab89f613e42c2853f00f906564a684950fd1055e44887950bbe11d401181950c4e0aac0ab856f108201f2264c2af052a0e9c112445d863a242422e868d0081130633c83770d161b8c4d744bb883627cc45444af804e0fa40ad84d30415128e517805288d7106420e8f4e88a71b1c0e0444b80ce060a0dac61512ee06d21c8c1630722059a224c41d041a15643df8650888f14bc4e783d6887f197c59a41cb89f215f432d411b823605a203fc0630b36072c1a5807f02cd0fce22f83f2887b081c2ac443ba292197c037c3f700de0f52188c83905ae1f6c3838310884f000c21341b78b3206dc27e442f819e0222212c54d0849063e28e818e81c3038427e40f5941603d20dbc6150b3201940db442782f22f12212c4fd0066038218dc4fd036f06dc27d415d82ba068c18d440785921ecc020440380c6113c0d988b087ff0af418f807a85db19fc17643fd89c603421acc56907fa0d621efc3430e710f6e0048003011d0ef62ef84ba877311442298615000a0fb21dac38d02750cb630b861b0cd21994157832d00f50ece15e86610c910ac615f82b0875b007c8584391872206921d5d025204e1b3c81443a39bfe2ec47e8438983fe30343b882cb06c70d8c1c7807a870f1b6450f4375800607041eb82cd17ed088e1788627044602940ca43658a2a01f21b0c20d166222d21acc4d508690416238810486af12341399130838b125413d81c484f318e413c434d89aa01f2197c49d00f90c8e23f83ec863309c413980ca862f1bd47c6430d90763e6c7e0850b1cc50bb62c5845685b3007467842ad9676405c2828e78854f2b0c80f429ba0b215fc7a442979ee2092479d4293804e147401c411d8b36113c08e8874850719042fd87f70bbe01f20d3c5df0b6614540d3807d014a25220aec31b0a9e01c40ae84fc84ff17842f284fc821b078c8a3810c84cf17141ba818484c7134c130c42907d109763f1823284a30f2c09840c78c460fa423c80c6847309c43f6422f8cfe1d0a01cc03909f108b689581de844f13542708376843b001c30f421785960b1c4f2836300f500e601c8bb4842b00e413f421380721832105c0390a4107f601c85ae83e700e45e341b780722efa0dac039075906ce01c89ea836300e45db41ad807229020d3c039095d065e01c8b68830700e41da4177807211aa0b9c03906ad054601c8266829300e413041438072098a053c039014d050601c84c0827700e41b2412f807219ba08cc0390999041601c830c808300e4020410380720462063c039018d02c601c80b0814b00e4052407d807201f203dc03900f503de0818f89151203dc7c641038c2a184c7c789291f0e04147c58017020504167ca86f50b2e3e32081cf8f0c423e447ca857d020612142468f9308be110c87d86fd104a458443e837682073e3c3108f9108be3e5421e8827104a437487983d909fe14047c6877f09f103de2a584fd0afa152c30984f901c213fc07b80e9020315c438740f7805e379c0198eb3006a3dd430980f70816125c24e8f8b1f2609ec3fc40f7883e10947c38f8f01e7244c00b892481d300e42d9861300fa177c38c80db08160c8c32c872a81c300e4309817b0bbe1fdc27c87c7128d021e2348087000a1152043c41f08d211541f48009132501c618382ca808b097415e8bfe807301140d981b7080200e402b8023010e0cbc03840df8eea208c1fa404d809a041a06dc63d0e1d02de315813a813f152c4e540998c4e295204ac48f0881020e27c859e808f18cc0984039808a182c1dc83b301b607f401c863d0a9613f402382e905921cbc2d18898808f182c02283c50a962f045ec863d01be17f4307862b0052462c038870f03a60c6404c840b005e12ea01cc0db01be01140fe80830bfa0ee41d9860f00721854340867900e2)))) (q (q (ReplayFast.packedGroup 6 0x185c309821711ee0bac577814f15c604dc0a98ad6829f06ec5728a67003a013c44b9142809b04bc575806f16662b94533801d0c2e09ac2ec86fd05d6080447b8aef029e2b5c09b8ae3025a25840009137061e01320a7c12f15d623dc577826b0bb20bac0338ae100de2ccc5728a67003a2dd40c4876d114214bc3da822b01c206dc0a74303966e09c411fd13322861f3c19887ff038106ee5728615047e2cdc02c89450f9e1f6c0dd88f0847f01bc5998ae514ce007418181bb80ce2b845728a67003a184c01a898a836f15fc56a411380122b94533801d006a2bac89987cf036d01be037812f15d600b40338ae115ca299c00e86130fe6262c552406f80de2a945338419025e2bac016861700aa003c00f8ae302262cdc572801d11ee2bbc027800111420c3c0dd85b080df04bc575802d0c2e0154007801f15c6044c59b8ae514ce0074309806f15de0004187804f042e228417581bb122228f42d8404f88b6007486c885101b209141e7816b009e0314046406f825e01ba0dbcae5040a299c00e8615114e070412282cd047e09ac16382eb0b4e076a097cae514ce081400e807380021d9486890c5120a0702037c8f715d5019e0378b3711f2205c5728a67003a185c0338aeb00e62b540978aa508321fcc1eb845b0a0617cc57184850fba2bbc018853a825f01bc59b81131666185c01a81b70a762b8a039c06f166e044c59988f9102e208c5728a67003a01cc5528035036e1f1c0978ae280e710643f983d708b613fc2f9807309f1019e572806f166e019c533801d0c2a00043b290d1218a19b2484c7cf0fb619b2286c271084b44cc3ed816f83c60bac0b782ca80df016c4848b3315ca299c00e806f06072bac10288de80df2424599861700de2a9401a800f036e007c57141b7806a23e440b8ae514ce00740db8ad50a060f5c20a850d0606249c1758aef0a5e24420dbc1b7084a038456b8aef0a5e0422037c8f9102e208c5728a67003a185420c806e921323e440b882315ca299c30a86130e860184552841900db01b41ee4707a25a433c383490594ba078247ccae514ce00743ba48f780620c0e181850c91e319b457541ff805a07fa476c61312060c1c46948eb803a23a63b4877501ba239e40b89d691cb008c23c83e68a1b184c3554363864a0d8a193c32700810c46166850d06210566338862102b1109e213813691c7015c5d148df84e22a1246ec49104ee44c246dc33f17f601ea46bc57d16f90da630a836891ab188c53b86070fed1b4e3098802842f00d460686d3042d234e74088d198121c42461c2cb0e6e0b241b7831d00f523064b9856f117f12a403e4411884214f420848bd8412284a45dc6f51f9104260c4812d0212258245bc4710e3922ce37a8f2a91631bd482248af85a61692454c959014122762108b168dab11f41f343c187821b54207489b8dea3f7a44ccfdf0dea3f9a43fc55109621bca43ecaf91f0d21e6530904882d309240b44873892205a22d2c5a50ff121c686f848890c726b48638b76909b18544264857866215f4162485192c21e7c5e1484d964a2ca4162415382a61d9241fc6f520b520ee37a90668cd71bd480f4665841203c21c7c66b0cc906d60da838f1bf106d65d9827104ee3f9207ac0f501f504be07085450c26019c09781b5092e20d62c2807c906718f4401c0350e9326d42f3c30507110ed600a820508a502be05785e6850716cc3a48282827704ec16440eb804a189417289d301d60b1c1da81d68ff3083400a81c08fef0f145e042d185a20b1a059c59b0165130631b84c08fe7005c4f4442780ae109a3f6c30518151fa60048bc485cf0e9c1734283806a0a0a3f2c3411795176e5518f94876718ac1d942138bb6084a289c01f0a2512be31184ae84c7188c13140458052011206ac3c901a91f0e19b87c28e57002450d43b5863e0ed22a8c4b10e5514962da8524894718f42a8424f8cfa093a08fc249023d0ece51c847f04ca23d41d9919c86f7138c5c4433580f6052410c80b68627106c10484a312410b4601584f903462f6a027c01b025a013a0b8c3c902e10a8600e82490f9e1f9c87381c3046608c418982a105a20dec19a44678c66119a272c3b1030902ee25084e501751f8e26b86ca871f387c1398e08817702ec259838e8f83150403e44e589ca1b023dfc0b109f90e3e250807c85fb0e3c020409b85fa235c468809b11a51ec631e854b08151ebe417913b104a4344124889a8f270c1c2a7878a8f1b26d4182863f07111e2e16384f90e261c64318892a880f14d40d9c1b312950d160318345108a101c1204695860e1a523bfc41907f10be617c807a81eb03d427c4777802e1dc620c84478eea215440b84468ed719fc2cb84508e7f12444c0851a85e3189c23782f10e7e1d9e401864509aa082a2aec857123a15723a5c4190e7712344fc472f957625ac7bb445d868a1172395c02f13751c8640b90cf10224314383c1e10e0b29742ac4663953e198c24440d98026036237ec0350c8207ea289c17910790dd686391148257005c18790d121e6014c09583748a0b004c5dd4467884614121f0c41507c102f605d89a101790e5e1e588d882d309dc4a6898f142d02ce1e5806300fe0d2c289800f02d202cc1cb84668d933e741048f7687173ddc7bf84171ef10ab67c2820d20150a9e15682a72079) (q (ReplayFast.packedGroup 6 0x3d2c29784190fe105ee2978f211e1e05ec05787591e9505ee78780af1e963c8417582c701e30b343bf884b0e29036e02f8406815f3d5c219863d1eae03c42498f3f015e00a4315854b09f204ec28a880d01b502be0788f211e1e08847ab84931e7e03c42a58f5f1eb2082427c84fd047613fc28e851502f63aac7268139000604b416980af12a1124e7ab8493086710cc141449381e23d5c79084330c7a124a2a6cb7b1071124e7ac84f909fa08ec27f817b0b663aac0178dd9083a082453c891304f209c4726881104f63cc428b90c510123d7433e832f0b1510ce2a58f5684f3244c3d28b12847715340198599092503c67ab80f1034e3cfa078cf5701e21f0479040f1879a3d5c0788f0f024303ac2a587d909f217d42d989e30d2e036a078cf5702063aac0ec86330a961f6427c84ff0b6605ec1028121001200bc28b8dd904763d7407887d321a21c5420382cd073a3cc211dc3cb0eb60cbc7ad87b1082a25bc11d915704923cc2090ce4d1e423d5c090879f086609e445c87da88670bac27c82c709fe2fb213cc20503c104867908205024102be7268205059a04f40578eab17861e7c090c7cd09123d7a057cf5f1c9a08147ab83cb09121f2486e90c51262003c2198121034602bc02f8f3114263d7413c8f4b0cc6078479f82eb024e14bc33c892111463d62090c9a5024124c6015815c8a7b107429e48d58c4e23521f9c41707e524be78986230c423c2c78a801702323c3c48bc45f039513b658689171e0e13b4493c52f17b113b648b8f0709da3c34490881d21b6248e18282cb06621e340168dd3033a14d478b8b2f1e11245e2768f0d0836082448b852f12420de440c882305d61d84896871716261b341358535099a3c2445e8f16922f13e42768f0d0c86156c78789151e2e123448883891e1209ec203805f1ba5245631b83990ae22bfa488c48d09e309cc1c444ed8c861f0431e854b0fb23c1c27c817b0afa00240178dd30ab6101c7878f09073a1bc4495851b07323c5a1e9c4ed07f213ac27784f107a513b640c881d21e603741e984ed088520a60f08417105123ce2798a42917f23cc45f908d091e41f245fc495092241aa18bc3171f290e2620d8c19162500c6182863f00620e2407f48b584a62e6232bcf8d1d66124c7c444378cae10da2d6c26502b1163650485ac892f2cfc68e88b4881f107c24b8087081e22fa155c2ab0b1a13ea341c0230d05023e011808e917f18541f4449b893622fa478c6af11e1103e001800508aa186420748f1874609ec4c842238046016c11143658b760d9236ac5b50b7613d234ec4fd09f216441b2469780fa15ac6074545940a068229ec6cf11e111b601790cc88a3159c34b43b98a7a1514236869d08a218541dc469d8a7a125c34e84a509f50ee62a2853d08da114430c83b9083e1b544a943b98a8a14f4236869d094a0ee2228c087094a1142482c02302e123e601081708dab000c1f4443580fa1ee436a86230869114e16984528dab008c28c86d483270ec415a81928f7314643dc43e58c02181c1f248f784924572478cb130a4f298c38b43e58a4e0f9212ec24904b9026e726809b1bb10f9620f815b07ca000c26989528ed719fc2538848871f18cc2118623071d0d3623685190ed60d341f446bf897a1daa04dc12d013511b623686be91cf07f439b48978c6609423b3c46f0c4e1e543b38156911b17742f1845090c314642c384fa906b20bc40b844309da33c240ac9e721fa430a3ffc82f11cd072e2a581cb0fb10a0e32084f9050613f23e0c63f0fb2152c14184f88d7b44b435e4653802637022c5cb13111a1c5a2bac0170f4a194a252c58d106910165888e8a82e712940b9800916e6162c33d84550b261ffc03e87c1080a15d41cc47c1894a18e420584a502e600245b9858b0b2619ec22a87c10fff13741bb47c79c1e1bd470a476d8dea378a38bc2090c9d17ee2fd807a8e2b08142ac41bd849224c40de4211841e084403d43d987b21c5c40982cd10c1179e00485e68e0b11e401182748dfb056c60d83e8821b0624138810c8db718544d9466d8c2a0d0c5eb461d8cb21872324c27f15f917ce19b836b047906f612481bc8387092449881c28b63184c188c8d1058d0a0e01a828285af0b5c18886f912250b5e4088817218a433c0f4c2070e0a07a2144c01505ae1944175885b05120b1a188c01d083a0c4422445858b1a16141b284f88a771fe41ebc84b12410c968a4865f064a0fe21e7c6fb0ca10e062798bd8867f185410b873086731c1c41143258a5e273c3bc43038012038217cc4850f610a2e1c082a30e290a1e103801d04fb1c1c390822b9046192210bcc1106de23f20b3c2c5177a0cec6084081800a0d24591859d0102059a0a0c3050282455c0058a4a82830a2c30a830513ee292c16382cb064a002419f814083770b8c19c41b7892a205459741538a5e053e2be8afa825f081450941198b2e1f62070c54b01c1044e2f083770a7e273436d80b080df1dd4417844512ea1eb2026c06715c201bc599804d154a123c5728a67003a45142be806f16660134552806715c2123c5728a67003a1eb429784ef09fa2b52026c06f16662b94533801d009a00d457582050606044c026c6150c2604bc575804d166e016408c828704fa20dc17c8216809b01340978aeb00de2ccc5728a67003a) (ReplayFast.packedGroup 6 0xcfc214827d050e0b5c475801d1ea2105c19281e70f8a017c6ef428785ae0a1c1ec8432850f0a1c7a842d791d63da213ec27d0bc214bc16b432f85d614d216bc2d7065d0ce630a869909ae02c439842d7840e0b5c19c896c85af0b5c7aa427d930e09f2249c4df0a6909f6034832f0926081c00e84c304fa3d4a261c273040e007411f4493840e3cbc79c8417091a0ce41fb432f9eda0cbc7a7442987962ea42f5861f0ce610a47a28f3d1e863d1c3458f2c88530074249845f0852081c26182490d5a1a4420b86cf1ea5130e7978f39091a28b2214cf351ed610a47a744939ed23dbc7a8843d891a2ff219fc06901c2072c2a5833f06ea072c316833e86eb1e2c267870e867f0f2c5d485eb0c3e19cc19f8f451e5a3d0c4318f4686bf0dd44d6433f8b42152c390833e839713b478941bd80b2101a070c06901c23d047888ce519d23d9c0de8f4d06be3d8c0e58f3307bf1a041eec34717ad0d7e310835f08a23cca1afc2d905423d9216cc6210db20e1c44a848504d627b43f08827046a215c22242a18c4219cc139848d0d1a1f844138235222a11042228331048a116c2be919d07be1b9c46141bd99d2339403483c702623d8c0de81cb036706cc79942338aa614ac32c8398836701a429a834705d606cc004849300be21343ed8ddb221e3d920e5c45f0542197c5ae82d907ba0d7c22185070a12130c2e58582837b117c1e38ce919ca45dc8c58f651e66092415086110ac10386321806904a2072c07081bd0c2a10f42a680690c2a23ac7968249042e1ccc19882330fbe43442d3469584e6445449b87e105d643743c585598a5e430a21ecf451ea20134197c20508321c1c19288170f9e098c3808558837b09441e58ba90bd606f421e86b8837b09445d483cb0bd61a52070c069039606f40708009005e0cbc20387211e5a375412482710dae2cfa197c7d90b0e03840178009080e152c2d08251067e3a041cc82b30e4e0cba0dec54b0b4209440e583cb175217ac19f87211e5a3d1c1248273126e0bac0de4721803a245a19fcf6f1e6e081450987db09fa2d74579857d0a36377a0e5c2510c863c2c0e5892f067d153610b8724867f3c5422f833f0afa110c41290f30a991c5622f870b891a28a20e5c2511e2a117c1e58ba90bd63c2478b827303963c3424689e70d1a209a0e5c45f002e072a228c4510a691b5e68e88a68d2b3d147a88f6f1e6e007434a46b99e5a3d1c79e869784e6123459f868d0fc110f61ec843c8d2b123413987650d1b1e5c35c44099c9612247aa4099878a02621fcc01508120bac1fc468b8d9e123413989068cc73da47b78f3712223d42323c2731426431c59f412f9ede04bc79b4297852e191a301c3c50c4e34222d3c249114d16662d38a12812b117c04a456190ee00bc6ed454d9e1a260c78a44df85d60d1c16482cd0d610f66124845f003a0f6226ecddb0f9e00bc43b44af88be00743ba88348927002443b4451973a06ca21ecf371e5e3ce41c0c45f13ce2054412852f21e60e0427c43d98f5e27541ec44339e6e3cd4797845f040e1c8436b44298492304a1b1c45b06c50fe616382cb07af0b343be438189fe0b620decf0b1e3a3d14796820504e60b1c16681bc86fb0b341da4069960601a2093c1270402256a1b1c24502b10c4e34689d2813718c404d87108623154c34a40af806612ba04dc72905d101a67ab809b09f213fc27e80af1e961e4c3c583811d560bac79080691eb2153441c8f3f0fb614743c487531c9901a67ab809b0f263aac03484f909fa16cc31880eb1c9a0c442fa89e30d2e1c3a188c0690c4a3d5c04d84f909fe00a409d82d1859a214209ec0250d1501a67ab809b09f213f41c08f0f027a3aac7ab809b09f213fc0578f4b1e4208147af80691e7e147472682d30f062f0a034c20504c601a440882cd218a1dca09ec4f912060c1c168813c84c710643bc413d827a049a04dc09b060a026c29780af1e963d5c16382cb059a098c2d782e51ebe393417e8f5906223cfc3158029007213fc49088190f3a2f0c1fc4311815e3d2c29784170ff61ada17ec56105fa180a131cf0f058e0b3429780af1e96098c29d8f5884c70b2c19882c7013618d435581ff0012376404d852f015e3d2c0ce84071eba06dc79840c789fe1fc204dc0c701363d640578f4b1e4214bc7ab854f1d560c4478782631e7e18ac149817b1c99098e0578f4b04c63d7c5f1841712da0de440c820121e6113472682e513a60ccc0e7838d02910c462978f2101363d6406380af1e96081c20d837884c700a479f841d04120de2063c09b1eb202bc7a58f210a5e3d5c17582c7018e0b94726854f1d5605ee009812d0625031e0578f4b0a5e3c8404d8f5905d63d5c16380c71e7e3c3c1038f5f02f6184c1498e4d07ae12220bdc09b05d60c42063c2cd12da206486890f3087a3c3c1728f5f0d6e393204dcf2102f63cfc7ab86230136098c78780290072151c2288429018d098e31182931c9a3d7c16983b48137188c7ab82eb05260b1c3af82cb0a9e14fc2a386311d5604e457e87110e520ba4014803908a2098c214891b09ba137c5f5821906c602fc04d417b9e420df40bd43f98a9e3aaa1bec631092618947af852f015e3d2c219870b01d639341be8811153d0df686e90c507f20df40f0449385d610ce7af82c705ca3934285801b015e))) (q (ReplayFast.packedGroup 6 0x1024283801d0a4208840348637087a3dcc21482eb0f160b1c29780f084433ca424682208a43141c00e8069013618dc20484df08a63daa284c01900dd130e4a283ce8813141c26f809b0c2618fc31e86371e3e3cbc7a78f53040e130c4d68f3d0fa60a4c868840888931be438084488a0f026c283863f1e0d141e0348f0909be3c4c04d863d1e1a18dc4888f1689bf18c404d41cb89f2072c27d449388320ed204dc4930135137610089f683cf147427c85d1039714bc2be9102813701a40f381cb09be038404d8b1f1006180c26e819d002a141c29b876521ba430c37a8f728a0f13b475644dd89da3d4204dc1e70c06072c26e809b1ec613b600a82908137079c0708305136a026c3f644dd83ce072c0708f33136a0cfc18282cd1e5e1e2c04d852f0a763cd20e5c0e10396079a19fc035034e0cfa0e5cf0903963c4440184dd1e19072e182809b0395137e01880e089af0b4c428446b803222820f7c681095d079e03481e703de03842678f3d1e161b1c0ce8ea91e8e14dc24680150f59079e24984df09ae07bc070806903ce007418282c705960b34198877521c208044fb826b22863cdc22f883483cf0074034867307de1b1c3a484ed005a1884235882103ce371a276c74900161c7a26fc0e1038e135c0f780e11e12137618286c7033a1d241658ea71e2e00b41988537036e374a26bc4d7003a038426e81c70e9200d479782911ea1137607084d7060a1d24163800b006a0b3409885a51e9d135e78684cf900603821bec503122507be0f78f4106fa124e0e380e086fb038478884931ec201a4799837d1e9a105c00e819d0e763d921becf1106fa3d8c33984af8da6243224bc45f1201124e0348305092614d47994493833a3d9400e84930e963d32249c3c706fa04c47b14453891a01ba0f7c0e103de0c140ce878d0a6a1e2c1658f470f8200b4796852f06623cf40db8dd483df03840f784518fda26d20f7c06901c211440e387c1079604c40f74381a1860dd64ba844483df01a4182819d0f1a07bc3c582cb06ea00b4297833107023cdc0db8dde88a3072c1e581311e2a248c89d80170ffd0f3e10687cf10b20f3c3fc44118b0e25da1bec035110d0dd67b783d91e7108861ef806881c3088407088b28443038478382211e460dd41be81bd1e350fe6004840686fb180c53f8f2686eb038478382211e3a06f4034837d1e4e00741e586730c3e01a41ba8f1f07be121424681131e510f7e20b83b587ee1e4440e84ff01ba250427d4375879619cc30f854b06e90df61ec8f1a84430384792822111663c8a110c0e100d209447938f07079600541108f1d0c461aa48c58f2b1c8a2a0478d422184a223ac79341dfa18a437433c81e103be0bac1358e8115b21b2a097c4ef15d90386110812f01c2072c58086030dea3dc453f837d1e750e1e2a58288867f152c2088afe844304bc07081cb067e08847b0860307be0e1a1acc41b07a10a2648a84f884bb1bc4222422181c2180c10b812f078a08842288359037a114c10b83f922ee19e43998331040e005412e82071e761484144871b0df6171c17583b487f33ce412483f888a7085c7b58205002a19e42a687331e6a0cc412e43599ed23d447b88f6f040e106c8bb82890e361bdc1cc8ad106b21bca228c0690d5e1144229820710c606f4797852107a1114e229837d8a6a252c175837c88a701a479a8f4f04921a52228c1bd0cc50f4624683d0867f038409781cb08a23d8410386031ec60cfc7b2867903d2376c47b83dd1e650cfe3018f63004600547b08af3067e23c424b8f3288a3152c27c84338a2a2bfa1c3cf6314fe3cca14bc97506fd06ce0098768825f04bc0d980e084fb00bc23341b3878a188c8c58603153a1bd414b412f81c2188c1e28069231645dc301827d070e10cc311829300d206cc00c809b05d6114489988a10fb60924097445180323cec10284528137188c14982c70ebe026a0d9ce4b1caa06cc72344339e663d947b186971e990e1e0d38f331eca3d8c1adc2050c8d09f63018623078a462c8bb8f111e123c5c78a81a704e63c3413e848d0fc2209c220911508b6265c01183e906b6219a196c33121d50bee02c824f106e286403d41ef9ea20f6479741b384e609f424687e1104e111411a857d066213f40f782ca81c303840d985d485b318b422841e990fe14e20d9c1b301c207a454e428b8aa614ac145839905f61872150c01f15e507a637a801d1eda1d9400090c521a207a20d9c0e1153a01a40d984af164d06ce31084510365095e0068257001619cc31085010db20e1c44a828f051a16ac064832c84fb09cc246868c836719cc310850100d22c7c37a8f5505b20a847b940e180d2038413e8f411e2206cc7a68f61087a3d947b08f6708520bac46982c68853081c00e88290e021ac2192c903060e23445ee41b39ec2081c00e8069078e0c947b1845f085206cc12490e722ba1372214d17723163d9479986cf04921a42192c3c7003a19cc30f83251e660cfe2498f60864b3d9c7b08207003a130c7b2832510e2393a192cf6117f61a8417982eb06021ac403d82cd138a0e742588dda84fb038403481cb067e10a413e8f430c5a081c79e83251e8e0a1c0de8f2c864b1784089852f0a7e1214116833905af09ac2664287840e09cc24689ad045a1f6c2978b5d127109f603480e10396) (q (ReplayFast.packedGroup 6 0x152c3ec855509f2181c1de8a06877719e431b87e309990e0e28e85d102a613e2086c10d06e30bac2d8435b81622f9a19ec48f00dd0c5688791690a350bb636d82c885ab18c41284247891a091c18c428796ba0c6212bc3c522ee1fdc2d588d4849719e416287330b6e1d1a123cb5d1719087e1a38bd7040f18c434086210eb6087412b414784e2451410f81472285080e33c88a282ef389c1488e0a814b240c1eb8070810318f43014047878e011a033c4e900cd01de2cb816680cf0294039806700ee020478840a580e6019c18a85211e21019e29082d5153a016c16a867f00ce11c40118849090a080c05281770aa6147c295886c814b19fc03384711516164c05282d50406139c3b38849090a081c102801511be377c2e48ddc840f0b5403382030cfe212424284711516164c02d82ed014a008c103849903022c7c19e8909030a452410583ba840f0fbc24284bd09b2022c12284bb1601080e101876b1641080e0438b2080cf0b5403385d500b606be33f801d0935019e03382d50cfe07745904067802a10a416a820300ce37543b2913304e2237c0d787e7040e3d1c59f8f431e8a18bc3ca86d90c4212144f6406788520b54101876d00b619fc3ba9133155e1bd43ed87e700ce3db405cc67f017106be5568495049206ba101c371048e080c286835b1bbd091e1238dd702e63782123c67f079209c43b291330dea43143f38a7300ce187c14384f70c663d4a101c795090a1a141b8876d035f09cc556821f0eea237c3b28b4f1706091c1c188690406449440d81af014102062ce8ab300c20f240408349162a092a2ccc709103114862ce867f09e30d2439c442985aa0dc210fc271043d0dc637a84cb1e750b56273807681a314bc4b6408788e2008c02d867f010e0b541d880d106e10b5602d82d5032d05be31e8bac80ef01dc18a80730cfe05bc2908f9b116e21242148fbf090a132c4948f8d09e23eea290c13f00e60c5403b816f0c9e05dc33f8521116e008c23888490aa6121428f83e7082a0fdc8a48319117514860398a82894f0c647c64473883210ea0b7c077062a018400b867f093501de18a807300ee05bc7d3876b1f3505be18a807700c201cc0ec83c902de2a840b9802f0ed63e840c684cb0d9202442cc8f8682df01cc33f84731f2e10a4494407782de05dc03080730cfe04fc26585210bb6191c579873d094e004410480768c8f3eb400b871d08b62d22290c1dd1f5219647c4416f80e619fc1e4864308e63e9c2658f89002e44cc3ed852104e605ba308c67f03b9176e7d481731f85148632884a98dea2d6a239c6330e850c560398a4d062a11cc039867f095214847dd8f9b109212142658f8d04e20e22290c4cb00e62a24323861104e201cc33f8521109212141c444a9862a11cc03984a909963e3403984a91f7619fc00b841700b610ec1ea44a980e6132c2548a88862b01cc526867f014a01cc18a8a831f350c5618a801700e6132c2868f8c862b12a4265864300e619fc1e483150dea176a239c07308e6293232cc01704121662239c05b00e604fc2398fa702e6065c7df84cb1f1a12a47cd890508c61cac16a44a9802e1432239c0730952196400b8aa1032e05cc008805b00e604fc32f8fa105aa11cc47e465f802205c402d813f08c61cac16a8a828cb31434254465189ee14047d6464f89962a22290c52105d60c1c75a85370219191e0398a868a4314847d044a9899612a230ec8ed22ed18461388495063245240e4913307ee172e01e80a0895301cc544449b900a121422a845988b61fca0bbc05b0cfe126c22a84590b2605da24dc05b0952126c0bb82ec8b93092425d45c784e20c6424a85a7839221aa2c1c2911c5d159e37284bc8ac324cc328455380b611c44248a8b10da02a43414543803239e2272c18109ca0342295c0a907ce022c20a824507ee259c40c452188420b1a284c4990f2a29da283c343059511b620c8820865b1dd440b826286331f9c3ed8273065a42f2028c64f06320142210c63711a510362cb85d080e70054102807283bf18dc0ef43d58fce1f6c34d42d58c0e17fc011847108420f9c0c0851f0309077631e874280ef116c01785f715e601dc23680bd04d6150c206841505aa0f5417581dd1021019e1388b3f14e6019a26fc6f51c6d12ae37a90a488df007c0b8443d8e3a12ac26040a5804611c44248a8b0c4602941f444298046016c30985c9223a212447788c086df062c35f434d8b2e13f427d85670cfe0c6c002846f111a0d321afc015040a2cb202fc05f051e199a143cf6b0c723d3a097c0f1013604bc14386f50c6e3dca143c6371ec904be07884df013601a4143835f0dea04bc31f8f2a825f01a404d84df050e03c41af836f037a04ba204c48d045b1eb42779144825f1bd42468f6d040e3cec13989ad045a04bc3ed436f80d2026c26f80f1050e2a741afc6190c263c441af863f1e450d7e7b0835f037a3cca1afc43d1e821234139886306be241c7b182450d9a11fc353428781360a1c37a863d1ea90a1e078809b0c7a3d32110c36f05d103c60de850709be026c3098069081218fc31b879301e2088421482871e3a3ca4149848d0a123912143c613050e3d1c75782931caa00643b2878714d910a63098f2d1e720a4c24685091c8d08867a18f6b052612342848e5081e301a404d86370c7e) (ReplayFast.packedGroup 6 0x3e14314900e877308dc0398fba872b121453d43879d8e01cc75a433f84e614f204fc5a1013d0a0e4f184fa847315d441c41a790722dfc3ed418f805e127a08cc6250a01027e08c809e824339f41ca8718813f048404f40e98ca6186433b409f81d20ee404f818f01c20cfc074418f81d20ee411c828301d2027c0d3818f070e3ecc7308fb70607004c1048b2c850703a41dc8283047303a41dc809f034e20cc31e8081070e0c0c00a82388773103c1dc858509f90a0e074809f067e3dea074c11901d20a0a1afc2911f9d0a0e0ae85c9013e03c41af8fb71bda3ae47cc82831ef6152c3c582eb002e2e0a141cf990c82005c141435f813e20cc070835f0c7a03c420f801d0eea205c0398ffb0a96167c2df8009090a101c59c8fce86bf415c1af8fdc8257083420e812a883f3ae40398eca847303840398ffb1f9e28947fc40e19bfa01cc6f6409f81c2063c2a5859f0fb2027c27c8009083d03860708239012210e40904239847203a62a584f901d2245211cc43902421f040708439077a076c2cf80330fb208e42be80f1002a22b4230849a8817102c219441f8b1e161c28a807d083e11e43d884d90d05126e00b8fa08867150c7c34421802e004c72442f9802e004c73c423b802e004c7354091802a024211cc59f0012152c27c85170fb218f411d80e1002210e41e381790b2208e417c84270112138c3d842f98a9613e428b863d035a0be2205c01d0036396a1ebc0151f0d076e00a81da877b005400b8de8862b00540098dbc83b7005c7bb41478c560a4a099c7db0fce2dba070c43901c204862a5863d09f204840d38432824304841de4107955a247c46f40e181c201cc08383d71bea0e6c6f384070012167a083c3d701c2041c09981070b92068c21c80e101e201cc27383ef0922051c2108eb30cae44842be82eb062904ce03987931d81041e21c80e10b9203c41eb8073031244cc3b487650fb61e9c8e2840b0a961e2c2cf82eb0012041c2038f9304e204cc0ed440b89222d321ebc387034e03a631c84b30a961f6424d83d709f2127428b80e887fb097c1fe42f98daa120c26d84d3081508fe13b820d047d07ee15a81fa81c310e407087d90afa152c27c83bd0a2a1efc8a2841f05f10ef61c3854b09f218f41de851715fd19de2cd84f08ca717242c0833688cb09dc23245e78cfa0b122dfc4f9168a102a19bc59b0692085c39a40e181c2069c090428b89fe14bc5f740e190660382141c03505061aac0dfc52f1721040e12487cf0fce06fc4428b3e81c3225c0d381030c6603847638ed11d620c0c1ec8ec481c3225c0d385bf0872069c3198897066e1724070828b0bce0f646fc8a251fc9179e8068b651c050a2e2a5828a866f0c0c19b45bf9f0223a47bb43379faa23a47e5428b8c6612cc27e857d228a12144b7840a846708cc14541938576064a0d8c33711b503a60d880e8810f1dac043434d8c4e0d3219fc641067d16362c682c88b3b005c329458980061fa2288c677116914362d988f289eb18fc2f344b3879617aa234c63d1139103e234840e872318fc5fa41ab802e2fe205dc607017505b60d5816c856718dc1594345802e1d2a162c511068a0e4c42242a391d23f5211cc07d0b1213d42df839080a3082420e89a300a22c4a11bc073046e3efc2598def092209ec162823906220a8c75d8f8d07aa072401d80a089670b140088af3047110862ce8534858b01cc11b8fbf084237bc24882a30589108603980db058b0e6c7c6423780e608dc7c6823900ce14e42038403068e00244264237847218e4039823700222bcc1628dee846f01cc11b850d1bdd0b161ce82290c86076421082b305821214162857d04b908de11c8643096214e431c867903d21b2c11b89c6894f0e741608420847301cc7d382391f36105c2598fbf091a0fdc8a48a3308be3ef44c384a6896701cc11c8f9b002e12ca34cc1bd1f191a5e03d82850dba1332259c07303be3e9a11cc0731f4e08e47df848d00e60a8c4888f8c854701cc03380db0a6a100c6f782eb060e04bc13d8ab503d908e633c83c500e63e9c321806722ee18dc30e86271d762f5c1988349068e0d0c19d812f1f1a077c00882391bde004c7318bfb00f617c414282c10d9612cc250820b01f20a8c602839884730624247823883bf1d9410481de893f127c4a946959426298c4ae4691844e2392089c113072d013e169804f160d16862d08af28d1b0914450468b857a1332333d02d0f263b6a331c3c70ddd197e20c800110aa13ac87982628cb31f940a8860500f519461e390ec8c9f12341398784833701742ca819b02c50a1e14389e68703123418c914916ba0e020f9c6790c5e17a410b880706ee1b2c3bd82f703e5191e4b785388bb715f40b344678046119a27bc2912101029612480a48697188c27b407f8ba239ea031c34b00c60f2c2cd807f1395110647180b38b2a231a03fc07f016508c624786d90c5e188413889ed0fc2209c11883630881175633c811b869226cc43a40b38166046c00745c98b3621d42278349023a1cd418e82e90e8a085a2dbc12f089e16761758b828aab12345c64553a2ee422a295c419002a1dd442a88170a5e273c13143b5891a0ed2270c22707ce0bbc26042958dc60a5225ec6230bd1126e4b787b08853189c1494303880e0c0c5d443d78a96155427084f8877b))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc18b4359805e1e3218bc04306172a847d342d180620c1475b82d1058d0c1e0098e5a859f39642818f76852f004c72f427b81b61a041d283b10be6071c14e426f825a242c4e8885084db08241ac425180b20942130c0131cb109463dc847f04b220041b3808e848f11e4130416d8046143a021c1bd001d00f62bf9102801f00f4007804302d90716004878c82db126c3b88fa082171af412e8823052d02ce411882f102e0fd2021c00f007a010c7c384e9068a3e2a021c00f007a0fbc0598439091a042c14f80430b9203c40d18381038a09dc0b68299109e3ac20b6c03d001e02cc0858043038a10e42e480f1070205b4123801716c9091e0e584ff091a005c1ef8b3d1d7a049c75f41c5877a114a0b6ceb51eee37a44328ab6824f18d4128410b8166003c01e83cb0702114c0ed802d002242c2071c419076902ce05980e3002e042c05c8dec82170e6c0948f7a81c713a400740c389fa030c27d40c7973e028a061c52f018d02ce007803d09d23e62021c793001f003c01e8fa10832126c7df8775102e16a47e4400f862e00f40078043068a12347cd8eb50a6e1f745359103102a024440e857d0afe116c86d8f0b125a2334429404380860d140074043801e123421c803d1f3627bc09785551526209c86e90c507ee010c50980e280e3015c3f3882f224a10ca007c03d001e02cc0618fb100e23ae2061c0c3002e10640f68def0252019c7be40c38216005c23680c2821704a400b84191042091a059cf990166019c7bb40b39f3604a4059400f807a003c7cc8017083207b442a87651bda14bc3c3802b024e0e6c7bd400f801e042c20c8017006227e424a839b1bc9003e08583c900c200ac007801107de1064018817110aa14bc18386310e31049e18581270721042e03380e380623dda061c8ad1b9202e620c81ec816737a475a8495094901c600b846c807b01c401e8f9301723edc08580f10f2607147c180b30026399428e82930d5213e47e1852f0412106c1b8837881673b04059857d0eea2c148a28425105e37d4242848b090e09ac136826f0886116c06180e31cca147435484f904f63f0a071cfc900021e743b287871a2e04b43a98fc30c460fb427f8bef1786038c29982cf02d9030e00280030bbe151406141c59d8202cc2be81c50026399428e84f9106214bc57d8df4838b3b04059857d160a37d4094c02d0f19042e2e48070816713ec27e85d109fe14bc5f78e6480e300f47df803d117500fe227895f01660d7201ec0b900e23e2c246803d1f1a079c72d801300dd00f603880b91f16123424f8f75007a3acc29b8a6b103a207c41180dd226e44b42aa8f09089e0bac0f0810b007e1f7201ec07101723e2c24f8f75091a27bc09785550afe2a4c413910321ba14bc1fb8129007a010c0e28de6893f12340188eb314d6207406e85550cde3c22038c0710172127c2a183810aea079c2388e588aeb079c078848d0aea14bc27e857d088a209c41790dd224a0fdc3ba8831062a09dc2e54575a18620743d380dd0f5620c418a82770e7e06da2a1c54301e21e4c75c878d060a0b2c0168331156e37b22a1c3ef0a85152e2468445104e43141ab91512171150e7bd81710d52149e24c8e608a03151c03e449f8b9201c218cc01305e10a1e86d80dd086501c624f80b900e214047be89111f76188c2468319050e452422d83f7082a0fa4008839a8a0300c475d866f025e0c143c682cb005a0cc455b8dee80e3127c24680b90a0201c42a1812f0aaa15fc549882722064374862853707ee149c7584543908e2a4429b88a50c9d091e1cd8eb080e312344f7812f0afe440c297812900e2091c19888dd1bc9149e0218a12825300ac183807102520cc40c391708a37015c2194501893e02e4337812f0afe249c88144a5894a1f7224fc0b9093e3ec2252c49504ee00ec53591790141127e05c8a9a8933004c1cd44718026114a178c86f10be27e20abc05b05e2055a22ec4950fb9109e28e8762817302e4200c4510cfe079205cc43907de05c431180b887171c9c37e406580ca009c1e4847102f2109c20081811092138c30a8644865f125440d431b8a2a1efa0b8c1711f4a019c7bc417182e20c6c585832f1f663e6420b83cb1ef618dc1c58bfb0f420a248bb86a100f617c4297862d0dba0c2617584cd04d60c221c5cfb31f32105c730801b088d0cbe7bd832f0a3a174427c83898a7e1a44058432f9f661e4c75c8e61051214bc0bd431b80ce211c0338f7d065e0e2c7bb84470cf61cbc02d82ab89320c6c252851705550cbe2cb8bbd069a085a13dc52f08c105c60b88501153507b624a89f882e305c40f685c904f509e6293883881a309cc13c88bd09fe1f6c27c914901a109ee7d38fb11f7e01947dd827b1f36105c00b820908ba3e3445e86950fb6127c7de427b80ca09ec22e8f8c84f7082420d82730d2a0e245e78fbc83db05c42808fa51f6e3ec4034851b1bda07b40ae8eb883db09ec24a81890b8e07b41978f8a8a373e947d9851b1f3214f620b8017088d146e1e68fb71f66106c10480db1f160c6434a88b915ee0a4c730450180ce05c226dc417088d136624a827b0711127e33a843a82e33dec0b8869f093d118620d885482e305c4230849f908e3df2230c009030505c67bc8f831bca12547bf8bbb002205c2219c51b092209dc5d08b2e881f) (q (ReplayFast.packedGroup 6 0x1b601e801d00da08b403840978062071c0ce8ede80e300f407f803d003a002403681c7033a02e4819406d80920674004803d003a071c4198352809303fc01e4009833a0024024803d099603fc7074009809200f40388097026e00c433f8efd060a1e341658009066201b489d8b2e826f025c0388049007a0074265903b1dba1b1c31a8adf206d01c6024803d003a025c038801d079a148407e84cb1e66052c3c64097809200f400e867f099604dc18284af0596025c83b4137895e408a07fc01d00e30c1409b4049809200f43c68009035d012601e830505960cc416382cd0f1a00d431f8bad038e00742e28ab10dea4384106804c807b012401e8071060a050480b89b505960b341988015018d01c6024803d1c364174182801501fe14d480b403d82d2012403881e51c3200f40ce8e1e807b00c46e58537007a19bc6ea41e5833a05a40248071002a00c4337812f0cb6415c22e8ee482ef1d5c555905682d3012403881691c3600540188ee70a4206742658f4120ba174c80b4169809205a41de8305099604dc7044169802a01240b48141060a0b2c19882c7059a031c335416980e20124182803109961da416382cb21b60b3419890e1040227dc1358235203a117476b4049802a0674024410385960b341988ab08093040c03881c70802012207fc2cb012f0cc43e54049878a01243138b96809301242c18e0e809303fc024866f025e1dd441780970ba60a4484e4097a07640b40f68177012e1054311896881ff222c36380ff066218d4166816902ee2ac43e5909c82ef40ec81c811f206d012676e8efb00923bf208fc41b041a0f42081c19d038e01c4182811f020604dc091ce131c1a123454984248207047c18282c705960b34091866f025e2f6432d852f0205047e182811f026f0b1c16582cd02470cc4063411f88a2190c31186f506c1040e555903280e3005403888331c2e0c1431f86030a6a05da063d14321c209ac26e4071833a0d9c09b80c70206411c827904909222a4c1f6876522661dd409780712025040e31a8047024600d436381031dd20c1408f4103806a0d6489987690206418c5b284cf00ae0a1a091c1ef202e07943ba882f095e19bc340812f024640720f2c1ef2029031e31a86c703ca180c34088330866031c83b90691dde41d413b8b65052e070a063c6c7018e3bb418b8424818f0e0427b82770f962d94198812f00ae031a219d02306a740848148b8f084904de1b38353026e21e21f6d04708062a4c09741378c821b1c09b905d1dce414c0f7901716ca19bc267413788661dd43b2882f224a00d41e386d30cde0c145cb8137025e1764124826b20aa0fb48314433878e1b4c5c9866a870341bc512906c86a720cc1c0845520e641a4219835288ab115431f86c7154d1156337812f0dea41c45b29084884b19bc09743818702408c83b9069068e100c248888b025e3bbc2e7826b129613d442e4381860a14d42e24367833a19fc1e48367112607942658381209a404c512904e86cf0d9c219838110f10d9e2128381060a0b1c14882cd06cd10ce31f8602884b132c1c085cc82a7054c1ef422d891e08b21efc3df09f508ae40b822a87eb0624247827708ca21ac2be87a709fa20742ac43b78a5e0edc2f84169a05a42248459087092a05a2143c7a7050d0fb639f87ca87cb14642cb87a887bf2ef42de836880d7188435381590acd0126124894d032a0f7c3ef804900d50f7e24a827711522532036c4191046205c03643b586622c6a1a7c4e5069e06020a5c009202e3b7420c87f303da116c81d867b08ae11542be814b02d616221c7c53708c10d861b090408717005c7c3416d878a05b21b8c37b04cd0d9e2d2907a86c318d45d643238046189c1914353a0ee41d41a9816886b3415c82a894504ee092448c40c78ed21e9c3dd84910afa031a1a9cb2b1c450c5e5c78ef280c7018c225812e862b00642294307891a005403742f581463eb2168c09f085610d2167c0cd0b850a5e1668875025d0a2e4a2841b079d0a060218f8883f7028c7df41378c7e296a02ec05d005a04dc00f81790c361f9435581bb05ea01ec14081fb0c0909ee20d836084c318a40a186a6814706f4051419f979213ea051c0a3013e1abc02182611ef2067c7c442618d5e010c051809f1f12172478681291bd609847d280311d6e0a5c5b24261813e397c0e884ff05a1072627e828b09f5067e35780a3013e010c14b839a81471abc05183470a6a0b2413d831d05d1028e0cf83671efa3e3473180a306e1067e544819f014602441cd419f833e1abc18b81c9106609847ba41c98146067c35783170c7a072404883c706b23ddc16780f3134e3dfc0988f80839320cc7bd418787aa2d7404b40a386ce067c35783170102028c7c68f7d1f620e2c1dc40a3876a0d9c0cf80a31eea379c1838f8b171e16da051c367076a067c13083df07360c54248827307aa09740e4857d0afe028c097818706920d4a1c5c63d0d5e108c31183e507360e3c008838a87bf067c1b383b50a4e09866f28f7b04c22e3c3ba8769025e20bc3d390db0a350ed635785d7062d0d9e357836687230624232419f8d5e0c5c29080670c220ed41c88de51eea3df47838299059e09dc188816f1d62067c0c4852914910ed635783170a42021a1c8c6af062e0e0633f84ae86e33e6c00d839a86cf) (ReplayFast.packedGroup 6 0x1e845fd807b0cf2092c3708331072a0faa063c0671f620ee4013820312fa3efc22d8186807700ec0048846807700f401d8aa0815f28e423f817900ae02241fe892c807706f401d403f8692113c220895e807700fc37a8f9500760f5201fc067153600fc05188bb015e19e431c809907b902be31c80990cf224a45eb86f5094e3e5201fc1bd007e02bc033812f0afe0c4406f403f804e015c0bc8755007d02be03380af018e019c0978009010215fc33c802717f62f5c179833105820acc242849d095a2e34105882b01f61ed40a640c78cf2020408d40af878e18cc311918b004e25f423e81a90a3e11e403e80af0406031c097857f01bf1bd47e48f9517a61192063c59512bd025e04b915680c70efc090403d806a0024063806300863df4033867901be00f4413882f218a44ec34d83dd1f19037e02180671f620ee410382311f19018e00488470012037c078848f0dea3e54031825d104613bc1bf40f1818e019c07840ff8dea3f1a078c0430cf2087c4c380430c6e0b6206fc0671535031e02180350012031c7be80671f62080c1dc40c78012211c063800900ce026c02183ef04ae14bc37a837f00c6208a063c00900ce026c24780430cf20fbc12b852f06fe207406e8b8d058a04ba04dc3c500860fbc1a5817080c73e1435e8f94807b3e6c7d880951f7900d604f806300123de404d8f8904e200d414c803c806b027c03185c91e1a139c01a80091ef2026c7c4815d018e019c1e5820322ee095c297810c8137018c01a86810a9a027c1e5862711b20a4c17a40638086026c33d8439006a027c00480628173010c04ec627072d026e0218035013e0f2c00486370132095c10191770a5e05c40a783de80c7228c0b84035813e018c01a81bd1f11018e01a800900c6019c2258f7480c7010c01a809d1f0e3e642478063079645dc004815d0a6a0d1c1c382f705da062404d409d813a010c33c89870a99027601a8f8b091e010c1e5917702ba172475980f1031201bc2058bfb01363e441ef83f301ed026e31b83cb0eb60edc2f0409797f60bea032c75b02e100d604f8009045200d40218fad053212e401ec043013e3eb40048f7900ce3e94248829f09ce1e4c3d085c9018e39f44278f0c806b027c0328f97001200d47d58f7900ce3e9422f83cb22ee18dc273815d0ca60bb40638f0d0662062401e40658012057401a83cb22ee0bb419886370ca601940188067083e026c1ea83df0f6e235a032c035079645dc17683310c6e194c7588f070312019403b8f7a80cb00d47c08f77079645dc22f803d8c9615f41ef403b96fe3e8a01ac637013e139c01a8f790bc2044c2a78485018e027c13883cb0ca60f542d38f0c806b0f2c46c875b0ce218dc04f85e1022614bc29f848506720fec361881d04d6436c0b88afb10ae08d2018c48f021500260188009106600f46f54031801220cc0ce8031038e0a02018c035060a20cc004819d00860bd4165833100623adc7d68277165e1f2c3f0803b224a0274050818909223c340328fa4806b00d400480971bde37a404f87771bd5025e01a8009012e02e47cd809f1f2d031e75d809f1d6d02e604b8305006a00240ce80b9013e005c06385351f11031e1828009006a025c05c82cb0662027c3e58fac817320cc7d34097801200f60ce8042806b0024554819d008600f402183050f1a0b2c01a801706623eb43e58535050100f64198f96801306740048bd9136a13d401e81c70306025c18282cb066226d4166803d01720ef406340b980120c144da875d017242b204bc09f1c26382c1838e0c807b067401e407f89f224ac3894049803a0f5a01ec07f007a00240ae89b5060a2f6416682cb0a5e0cc402481b7002a14ec0368eff024e3c0a024c00902ba01fc01e804909ce025c0e380df0cce007407140df9db63b5c0f383151c7d01fe00485c900fd02e619482e90d52302203fc015001200f403f8bd90a5e0c141658331036e012409780b905221d5c0bb88552122105451c40b9803a0c14165833116361dd42be881709f613fc131407f80fe1724004407f8012027c03f829f136a0b3418280fd007a068c097878b031214bc50581c7017240cc2478015127a037c02590e081730054555407f8092002201ec19d007901b608182c6807b01fc00e8009007a10e42e480f1038e02e407f806c8173027c89987e7136a18fc18282cd05964384198820103f209ac2e78235092240a203fc009013e00f403f81c700da05744da863f1dc63bcc166860304ee3bc400a81c280ff10e42e480f1013e062403f863f060a0b2c19880b9209e180c00a84f6817312445a1407f813e0c140e3878b202640a429780150f7604242be807e80db027c0ae8ed8809307140c1403d8012027c4da8305038e13d41658183066241bc8108b2f128a1f9a004c04900da00f400e80b9060a002471881411c1e26d43c682cb059a002c1988419156238bc3ad8e33098638b2004c06d009200f40048e29068a02e603680491066388a038c01d052101b60368049007a00c40e380ff1db901b60ce806d0092002401e801d00e2123c00e880480e3422c182866f092a04bc59c8535205901b6024863f001200f400e86c7106641a4777819d0cde06f483b812f16ca408a024c03d01fe067401e801d009201b400481c702450126024806d060a1e3401a85351c15))) (q (ReplayFast.packedGroup 6 0x30440588734843f1e840ec802102820cdc315813b05c20b7401c85150f72053c03d8149016e064c23c80b117ce03ea0e3c09f13921c1401b80fb0a921a72042c09f13920d040e3803680f30084315813b05ba0b8401c85150f72015403c807b0292033405b85c30e0a0abc07d869d04fe178c05f4079804218ac09d82e1007214541d4899f016e01e45e4813701f60c042a3807e80f3281402a862b004200e428a87e50682082c03c80850b1a03ec05f84d507d1082e50283410b220e82103cdcf00623be20fcc63703cb0c042f841c785fe0b2a0e2c05521c5070e1a683e503a106ae1e5915281bb117c2f688111026437406e877f12ea110a0c1c3cb06a905de00b8492822b17dc2ee8afe804b0b941638617004a05e402b82a9022a0ebc343414f829e05dc2cb81e482ef053c265813d004a06e417282c705d605dc0e2818315e6070c0d58b5e838704f417282c705d6189401286f5035641fa0c1c025027a18941728183073a05dc16382eb0356070a0c1c177004a04f417282c705d606ac0c141c582ee009409e86290c4a053c17282c705d618540d58183073a070c030843d02ba1f6c85c90a50dea42620e1c4df1c59060e31290370dea2a8a0bbc09b027a053c314862505ca05dc37a901f073a118c528843d20cd053e0e38025027a18a4312814f0306070c17282c705d6027c00b81ab20d623a483d41c3804a04f4312814f03060b9416382eb13a60cc40dc81ab038640dc839839d15e638b20e1c6f50952410457981c4835720e40d587da836f2bc48434183829e026c0c1809f0386404a0c1c14f013604f417282c705d6274c19886250306009441c81770fae1bd486d901f20a245045798a508307412c830809f107d053e0e381830eee053a0c1c14f027a06e404d81b703f20b9416382eb040e060c43e4207829e0fbc0e1c2e5058e0bac4e98331027a18a4336811d0d42009404d81d90f262fec324807b029205940e181cf0fae0abc1ff90db099a08d40da8055017e022c2b184d30969060e04d841b04120f440c1901c83f3053c0db8411027a189431480250372026c80c82e50d4219b40188bfb159a01ec0a4846300aa059482f808b1d06134c26041b7882204f431286290136405417286a10cda2fec1ce807b1c32118c82b83df05120a142c7853f03f1053e09e8629029e06dc103820b05ca0b1c175821f2086118c8538209030d087e22f8238841704f431286292136428c22f841907a5081e0db814f027a1894105908e836f06dc37a814f027a1894314820704170ccc17581a6840f425c22f87f2836f1bd40a7813d0c4a18a401281ef05ca1a845fd87a1040206dc03d414f827a189430a86130372026c17289d310ea0cc40bb86f50536407c82c906106ae18248338ad30a6e053a0bbc09b027a274c1a182e50d4218943148025202e2fec1ce846300f6294482e828502ee133415e81ce83f30eec03e41f78a021efa0d4c1a911f21e5405486d083df40b4844908703de105c34a41efa10e061c84541e5882204f4314836880a3005c02841c7868e274a0e2c017228609c426f41c3804a078410081b784b6073a0d5c209083a06aa0d4c431035106be0a181d283531e5436887031121067611284c90d15063e31b85f0830f105c31b818305d63a04388852f0e3615944b6418383c20de43e9852f0ec215820bbc4cd07762b3a0b4c3bb0d9616ac25b85e315fd057600b8472829b005c5b6409b80e6026c149862b006a036c039809b052618ac35480270a3a13e42e88429006a052c0a6414f9242106c40c881d10461d8406e912d0f1e162a0a5c53f02950536039809f008602ec7c485b105da0b04231414b8162128411384c107cd026e0398313006a009c04d8af306150506315847f04ca23d432e919d008a0892082c05b0209048e09183b2824f09cc5c340c79c1a40cc332902e813701cc1e683c503b2049c1898067008619e4451809b07721a8437a917717f618dc3d0861d0c4e2b4c03d811b050a04bc06386ca820b19fc082413780aa11e421741298c561234099914916ba0fdc1f089e6824f01cc189803481df03bc1bd808c824711fc2d64121828617ea086c4a3005e18f4234818f00f9042e01182d08207189c12840fb813e10d203fc07f058d03c6010850e81d3010c17a40e1879603a206fc01f1455030604f81f68177010c7d6409381723df201ec093007902e609480088077180405d4035806a261c05c4035806a00ec6f780b9013e37ac021867907b902e601a8df7007637bc04f8deb00860f2c060875b1be202e46f480df1b7a1adc2e0881681bf00d401d8def0796027c6f5804301821d6c6f880091bca019c05c8de9082e18dc8bb811305122fec2d583390a5e0c242f840b9806a00ec6f7809f017237aa060c009006a379403380e11bce37dc01d8def013e37ac02183cb1be645dc1ef857d018237a4316845f160e110c6de882f0d4244ec3d08bfb05da01ec19886e105ae08d2060c035007637bc04f8deb008600246f28067079645dc1ef859b04ae03041c44065813e0f2c03240c7890a15fc3ea403b955200d601a803b007a3e9c06381fb02e63ec431c8e63078e00247be86790bd60ee411b89290c422b747cd8b091f79031e01a803d00763e9c0048f7d0d32019c7d883b9008e3ef43508271018e3e6c22f81871f7e) (q (ReplayFast.packedGroup 6 0x53c05f80c7020f04a406c40c79352053c063801305d644cc1cd82c707aa1bd416e8107046e38ea05fc44f05d6031c05f8129802e101208dc11b210e4224845833f20a5046e2f2811b07363a7208dc8ff0736205c84e90a11336417208ace9d067e3a2a087c0851352043c16382eb0c5600c40a781150236053c0dc8a95002628dc10481b68237046c37a8405034e3a8208dc013146e1bd410490a31156418208ac0851352043c16382f705d6185408d824b068618ac018814f0bca08dc08a41278686092a042c085004204ea091c0070275043e16e8122820f0d0c18085f10c3226ca042c14f010a041c54a8107021e008404282dd05c200c4091814f0dea3a1472b8ea51d463a8445e8133029a1f4c3eb8b5d080a1d8486d89b9123a4452083c1270026021401086f5020e40d45b69094820f021437a81270026043c01081071e764114821904111fe232c36788ab10b6116c38b8971203d041e37a801300420b74170814f020e44cc3ed8133214a38ec41c823705d6141a087c021010a053c08781270dea3a5c02b8e851d4a3a8448888bd1d261f5c57982871b89043e042844f05d6175400980c7021d049e16e82e10247092c160818e821f28dc1048ae881b30e6c5b840c7802602fe51b839b041212aa042c031029e021429c8021017e40b474a810f211502fe05f808500620b740a780c71cfe40dc0098209146e0bac17940c7804214e416e82e10062053c31e8311018e2db40838e3103ca08da063c0131d36393c74c8e9d1c821ad45798dc2817f021429c8031029e00845798843017e40b474a80c71c5102fe01880570042113c17582cd029e02fc3f282e702d6074c12281231cfe036476e4123824e24da05fc0570042113c175834905ba0b840a4807b03a6080415d81e101161f6c22d876f16ba1a3c221408580620b740a78085017e421c834820903dd02fe09180bf20ea3a445849078824739fc81e8b09207102fe05f909b212e2c2474c40bf841224440c3909d1d3a2c2485040858062021481690872112414c834820908360f1434a8552810b00c40a780bf202e179482d90490412244451b808520b902fe01883c522ee02fc81c9037204609b481d40bf8062053c0918e9120ee004c05f4123878a0084018814f0252426474e82090026237c0008e31061e07143a98efc822b44cc51b8209206e0f54716410b804206a436888f50f2a2bcc5c541098d262032078c925153d037631282dd04360752063c013020d02fe014862b16d901e62508078816f04545f34045805218ac09d82dd05c200e428a85190f4201ec0a18045233a11dc0fb408585d6063a03cc285056202fa018c14f03b200c406380210c5604ec16e82e1007214543dc8079010a01ec0a480b70576071a03cc0210c5604ec16e82e100f20cd4123820b0215031e0a78031066e0d244fd859b139619cc4f185f511cd02360108123028100c6018814f004218ac09d82dd05c200e428a87b90f4201ec0a480b7032611e41ad8364806313a41e5809f0062053c0ec8be30f2626a43d0814900f608dc01b80f105f2031c16582eb011a18a447a88d90b02080415e80dd0e1a07848ce84f90fb6116c21f408d8062008406883cb03b21e4c04f814f13522f8c3d08237006e03c417c8149033a023429784f909fe03743b88e7b1db217bc81240dda02640540da8f2d1dae2bd470440c793522f8c3d0807b029200840a780c70c5223d433982bd0576099c35284810e5a0942063c031004203441e581d90f26027c0a789a917c61e8411b803701e201ec0a4819d011a14bc27c807f09fa278c1608587039e120c0c9408d813e0be406e808d018e39ec79781091db1031e04f82250832208c061912d0afa2bec06340dda02639e480c817b1dad034601080958c4a04ec17087a104e1023604f8e0b1c1a0374708403189d203844d4821f029e07643d082710062005c046862911ea07ac13286730402267c15e919d0d4a116c240847b04a202c439682cb05d6078429f87db087e13e2046c14f0062005c4d487a104e208a401081d917c6052411b819d04ba08a40ec802113521e841388be30292053c11b819d0062005c0f1808d012a095c12d40958f26081c06886f10d7a02541158ef681a337440688dcc811b08a40ec802113521e841388be30292053c11b819d00f6067c10f82c104620594297808d09f2062c4f1848283c7027c03f852f0f560892018c9a90f4209c404f821f0452053c0ec80310c5223d40f582650ce61d344cf82bd055e08dc8ce86a508b61204128857d0e5a0bbc165853105d606d40f187db16ba110c131403193521e84138821f013e053c018904b1d0e082400988df1c2e2f8c11b40318452087c4d487a104e200840a781d917c6052411b819d036a08d4175823103c614bc3ed84fd04c615f4018854b1c3d08d604f82cb00fe0cc429782350f3208920cec24b031e067416081ce84e30084312813b05ba17f2131c8b91d11097604f8775073620bc40b906f13ae420212dc39b0eea08ac74f425785920b3416582eb04dd067e2dc819e82fb0f6c13a817d019a01ea080c50d020214b2128cbe909f905560aa80be84730d043cd423780aa00840a482cf00f508c604f822510461af42ce8774844b0fec49088be843f087c010862b02760b7417080390a2a0cd409182470686) (ReplayFast.packedGroup 6 0x364020810789d237f2020c0d9013e0f2c21c80411c022384083848503e62312056c6df0159041e06c83cb008238044708e0308be027c6138dfa808310e406c809f1bf601040bb80ff81b2027c24281131189010606c809f1bf6105c32184391c06117c8a58485118a0ddc33c81ab0c6e05a4020866d052a1a22061c6290b5e224c06181ae81ef18a409e4097812e3f3206ec419161d016602c8fea81970a0c27d84fd0bea07f2058c0b109f5030e107814304221d141e140bd863613e205dc5211e5502b632a80b10a7e0e62055c6f51ff9028e1b9898511f5025e00380731f11020e736822b1ce501fe0f383151ced016637a8ff28083093c02c867d17f606c4120824305920a34020405f80e6017c00380350076015403f8067800e2a2202fc03b000e00d402a805f00ce3e3403fc28f10b9019e003803500aa101c32180071f12019c7c3838b0832030c07b85e880bf001c01a805f1f1a3e9c7dd824f0ffa06c405e81de80bf001c01a86370796020c2f3805f012e455c12a825905f6067c17b80b70c5a01fc01181370a7e03ea041c0071f1e3e241048067030e3e1a033c007000a00d201dc073010600ec03380ab000e00d437a82a101463f22055c03b01560f3400380350aa212fc2b484b10a720ddc1138436815700ec03380070dea00d425885510c723e8c21180990de614e2033c0070076027c03381fb000e0a8401a40678076001c04f8fb1000e00d42588551013e191c1dc403d803a22841b18962807700ec01e805180e6001c185403d80e600ec00580070796019c7d2801716fe0e6c3ba88e900021f6c42c80bb102e3eac187875b00a23ea201dc08300e60374003800b00762c2c005803d01b901963508bfb0f421a5a01ec007008600d43d0803d0d422fec34b403d8076001c1e6830d0a52010c33886850d5e00f401a863700ca02ac36c88c9015a032c44f40ab800e010c31b83cd061a0ee419286f51f8a2af43e88ec280cb001c3ad861d015500ee003804303b2019400b803b00dd037600580dd000e041c07f8fbc820f001c58580070086117c08386a1024e001c35080430cf200d431b8bfb00f60a1426686cb0dc212141dc914b0dea105c7e24107879a0c344d3801b15721bd473140dd8eee002a048c05b0121002e00580d9800e01cc01a400b80e6002a063c26914224662005c0c70016001c7cd86f5000e3e8a063c00b0c1601cc04d800703b203a4101817101570ee437a80aa817b004c73140ab800e031c7d740918cf60aaa005c00b0107001c033400b800e01cc002800b1f2d00ee24281128017001c03987930452003c3d08055001605d400f8bfb0d4201ec14284cd07761b742418a228017001c03985c90f263ad431b8f991cba024400581c900de3e742c785870202020c242853f06ee1b7c058400580e60f2c003809b01d219e48bb86370406189c1ef80b70512166c279854f0a7e052c0588005000612841dd803b015602f2064c8a1048a023c0cf8c151801031e0038e671d86002c7e24095825a2782042c48f104620bc1ba837e806318ac01088f504ca11fc51c867306e10036015899c8017004c3c08752800f076400386290ce6002c1a387c304a614443d182cb121e0e4c18f82af042a0a72005c0070216001c314802103d60b8416e80d9029e002c00682f900620a9c04a800703d6099447a862903b2267c15e919d08b625e4335400d800e07ac16e82e1004218a406c80c7012a001c0f582dd05c2099447a8085001618a40a781d9133e0ea415e8237233a116c06481070019031e00381eb05ba0b84010862901b2001c47a81eb04ca002c31481d9133e0af48ce845b089e0bac1a48201000e053c0f087db018e005c51b40c796ba098c221857d0fdd0256042800b000e00c40a78095054e40b481d9017018e011c1a29022812b002c042800703d60b7417080210c520364018814f0bca025206cc7a10241032637a80d90736037483340958736025474e4085800e19cc314802103d60b8416e80c90c5e1b6404241078842167437889b88193001c47a81d903d6267c36e82af09990216090834315820b2a005c0070c520f1446c83b2800f002c265800b079219fc1aa8007019200c40a78085054e04540fa814f001614840648031000e0f2433f8355010a0a9c08a82f9037222c4083816f03ba016c0cb85ff0c0e046c4bc802108b60d3a08dcac706063822083c021029e002c33f800707920d54064808500620a9c08a88b1054e04542e282a70792041c03090e30dea410480f85ef1dc1045681b9039202e40ec104841d0e82244a083c6f50f8e136482040c9800e00c40a780850192041c24c800b079219fc1aa8085000e032441d86f501bb2d4485240c980160f2433f83550062053c0648e9b022a3a62064c00b079219fc1aa8031029e17941cd8095a13242845a3905c810b04140054007800e002c0b983c903b2187421e803711f1002e0058681068e1aca006c01700263a22005c021012a0212003c6310c4a10b433c800d000e002c09189b301ba26a41a182c100f63a0438882190dc215ac33480c90d8102fe4d48236810b00c405f8085021f2de48164085810a18ac0a78031017e0a9c0dc810f0cd607d437a88ab15cd043e73f9039202e006c4d340c785f240dc52f9016817f043c042862b0062053c08d862b0062)))) (q (q (ReplayFast.packedGroup 6 0x15f44af4013810e01347f38061200a004c8088637007a3e1433c89a9012a3fcc1e3853902322204207845f046607a42ea824b1daa03bc7958331031215fc3254095807a3e140268fe700c240144d48013202219e404386370f42025430f813d043a048c73b82dd003601ec11680ef050a1b0c1dd86dd0dc22b3c5f24095810e0184802804d1fce00f47c280132022103c3128629201623b42ea8ed514ae3caa043c04d1fce00f47c28013202201a40b98ff3010e189480584170a12121400b89f8810f004c80880d500d1018602680c880a7005c24b404d807a3e1431583c5002645dc808403d809a3fcc0308013202218dc04c8fe70832004c808863700c201347f980991fce00740de8fd9007a014c1928ed480a7111c4109004809b018400990110c6e02647f3801d0d0a06e41e3809f0cc61d6c802804d06221d9476a8787055a107453e85a501e6014c16d8e7680ff166c0b34061a01e06f42768fd8802706f47ec80131f0a01fc805806114fe403a030c09501de01840348087101e3fca04ac07f2016004c7c28015037a08fc7ec407f80263e1400a80871fe60f1c0de8fd90c6601fc0778b1d049204c4807407f810e3fcc03080690c6608ba030c0871fe6025403080131f0a005403f9005171e03bc01783c708ce3f9c1d68bd116b2011c8074095810e3fcc03080131f0a005403f9005171e03bc017900b00aa021c7f983c700fe40140de8fd900263e14188818d1daa39dc53f8a7d201e02047f3408780fe40140098f85010e007432f408780263e147f3801500c201fc8028b9500d219fc2d1900b010e0e3c76a408780fe06f47ec80131f0a02940ab900e80ff027c7f980131f0a021c7f381c300fe01a2043c0131f0a005404f80bf1fe501d6229806880c33cac02b80131f0a06f47ec80611fce007405d806900ea401420480010ed23fcc8798287078e03bc1508e7706fa22ac80588e1201d01d605d806900263e140308fe7003a027c2298ff280c301d47f980131f0a02ec034806100fe4012030c48d1e56018476a80131f0a14dc3ee910300320d242be88531ced01d601183c51e56015c0098f85037a3f641cf80ef002a1da45128287201e088c034406193de3caa009c0951fe6021c03480131fce005c20c80ab01de018406d9005104201d476a86091ced036e22c8384815702547f980131fce106400b81ec812b021c034867f0792004c7f381b90d5e06f47ec809f200a1844077829904ee05bc3918355081e402c36781970c0e15043758b6109d603ca043c0131fce021c04a870b1fe60f1c017899c812b004c7f38017010e116c22f900f0042015447a82650116080406286511fe6123420c85991531021e0098fe7010e0d147f9408781de004c7f38017013e40145c78f2b0e460d2480789d3115639da009c0131fe61c8c0098ff30156036c795831300263fcc014862b012a021c034409581fa403c73b809f200a1abc0de8fd90afe03c4017827d20161b3c234863d021a04e41e08841012903c61c880ee81b70c4c73b80131fe600a41e281bd1fb20e7c29080ef00d2015c14381b28027036c80280f11e560c4c73b8013172a041403440f1827e03c405d806881e300a4315848d05e2004c09e8e7681b700a431581c3052601a473b848d0631032604f8ff31fce005c05fc419013e111c7f940ab86223b52034c069017e3f740558ff5013e3fa40788ffc80d302fc7ee80ab00d23fd205fc0ab1fea0f2c05f8ff90c4e23640558ff501b617240558ff5029a036c7bd8e6f1ff602fc7fc8a39082a11fc1918019013e3fa408181ed1f9e03bc02a80c881b702ac7fa80bf011a3fe2034c09f1fd23ff40a0814f048a3ff400e81b90dea3fd42e4806902963f3c5b3834701b614d411e80ef05d609ac5ba844707e2173a0a5c3cb003a09243ba8ff90456052a0a7c01d037a22847e740758a0601d2078cf7b002e053c0788e6e829f005c09e862509b63fda0a6c0bf08523fe20a5c8e11fed050676586f50f263fd2099c1cd17c20522094cffd0dea03847fa40258042015c0bc82e5004a075415481d7065605241a08161058502fe05f81290526004c73741298c5600547bd40bf817e18ac7bd812906bd02fe89983cb052645dc05f8ff7025b188c01182470f7210ac0fb40bf90ce3fec04f8fe90d9e03843d081291f9e0a441978f7b01de2f8c05f412987f205b208ac1151fe904860908fe909223fc2090c495091e3fea08dc0431ef1045622f900082033f7c7f584171ffd03be0208a44806300c40f588f5147211fc13280ef098903fe00d88e88083010400480b18b5e0c144da82cb05fa1fb2020c09f01b237ec0208dbf016237e400d81071bfa045408084f90a5e23a43d680ff1c05040631b86790356041c04f89e30bea12dc08983df0b0e040208ac0d9008202c40838dfd1b7e37e400d809f1bf6114c7024107813e165c0e8855b17ce032c4f189fd177a0dba058c0d9020e03640208dbf013e37ec0588203022902c621c80d9008236fc04f8dfb1c02046c05880ff0a09046e06c80411b7e027c6fd8289022b11c470240b181b210e40208dbf013e37ec05884f302ce231428240b18a7e14bc06c809f1bf613ec058857d22061a447024041813e03646fd8411008237e4354840d0a3a174401384291bfa13e42c781e70a7e01f42708e048083) (q (ReplayFast.packedGroup 6 0x3d40834049800201241e5887a80930b5400080071fc2000400380491fca027c7ed8629021601a42468007013e3f6c5dd813d0475012600086730c5206aa000c0b9013e0f2c000804900e63f6c274806900963f943ad8fe10516004a025c1db08a5012600080b9037a039a000c0b9013e0f2c000804b037a027c1e5803b1f12010c3ad804909b63e3a025c1db02363de43ad84db1efd000604d800109d204ba000c4e900e602e400983cb11c2007404f913300021dd43e7879d21e601940418489089a0b4c285804b01c9019605c807300d21e4c1e588e1003a19cc04f8bfb01fa114c26d8ecf2012044c31b8065090a05a44c4804081fb1e4c05c8069079623840de809f1f9a036c764804116ca3fc42f081bf031d03e600a852b08a63f9207ac69f00d103c60de809f202600ec7ed40ed837a0a8c034404f8076013c7f140e79eee00ec7c340df84fe068206dc09f09ce009c01640d58a5e20b2064c5470e3102de05b807d0a2e15b429f88cf0af5031618082708007000c0be403f804600fa024c0490715030e1d28126817f0e9c0fc4005813e001205dc023048d02d60118136815f0d340ab40ab800e01a204ec007011b01cc0214087913200460ed823b13a60ccc1c680eb1fc204f41728011013e3f6c09981cf040213a4350806907fe1d3c20d84cd07a23f92027c2490372076c450402b80b202747f8808d1ef211fc2138e6d00320d34034809b1e3e040c7e680271bf62d940434027802600ac0128e6d010e03f426b804f09fe3f6c013860c805706f47e68015015639b401582d30ebe0bac1378086815706f47e6801507960eb414880011fde10a47ed812b05aa3fb2015ce6d033e00ac4368fdb009e021e3c98ec88057005401588a105223b241228fef009e021c1ed40278c463fb43158f79002622bc73680270b4a0b3407c856d075e45b2053c01309ae21447bc82cd005204ea016c093013e3de2004c02d0011013637a804c8137029c1e28603013618ec8d280b90052030a053c025089e19cc1a48875063a029c1108732814f02ac2be88f51352001c33980a710ea113c18e8521047219bc09483ff0476004c5e8826108b643ec44d40ab8ce613c2053c3490b36032c39b409b813602342e4409b8c4e0f148bb8081014e001c04d807301d1029e1a487ef0afa02041e288e10c4e45dc29080690026029c0308fff20061234222882721ba106c1fb40a78dea3faa052c00700c1023e014842b0c6218ac170803900f6146410c81d305722fac0fb408980ba03bc24783cb00de0064447803480bb03bc1c1805d0f2638f202ec0ef00620f2c07e805d0f42085c19b8e7d1c8a0624044917702a60a22044c04d01de123c21c809f053e39d453881cb0dfe1bdc28a8a53101a29ba02ec623040618c473a8ba91cd20fd40708e44806310a4313803100ba0222018c42901de00c407087931c8a38f41fa81031cd100c6357842901de123c04f806f003200c40744089872e39d202ec0ef091e023451c8035082a00644fc4057852639d4014813b00720b3427f8850800b001406c402f80ba04544c383c7011200bc4ce8093002639c4027805681133f44738801b00d203bc044900316ca015a044c11508b609140ac8fff135603ca02ecfeb1ce2170440b8a9f0025015e1888ecc80a708140e0403f88f20224271891a807b3f2c7ea80531f99009608e8403004a017429080690076043a012c87502f2015c16f82e30fca01ec05d83a9007a03b421c817900ae007c04785ff0c0e17dc09a85770af20d740d282a10c0a097c19382b50572120c2ab888302b602d430986150d8a0294012805d007e100c009811b0dea3f448008feb200609ec7ff408f92be116c2be8525011e00fc201803d01da01740528013059a00940bc801f02be182c3aa80350886209c412912521a2029c41e82451111029e0778439018a0ac409080a6811f10e401e803f011e17e429285b50afa0ea422d840301da0174052801305be05e400f848302a2057c28986050eaa031415880ef0242110c4139125014f028437a83a2811f16d403e81ad08f202fa01fc03d01da05e400f89c909f2045c07a403d823a037c01e840305c60b7c012817900ae16ec49680bb0fca0544134403d81be0b8c16f843902f2015c00f803d011e196401f408f82f2007c28f8137033601f201fc2e305be05e402b85230fca181c03d8483017500f620180df05c600940bc8057003e00f429180af007e029c04780bb04d1029e06f817900ae0f8c23c807d0332238c0b182c1014e049201ec05d014a009401a843901be0b8c16f82cd02f2015c00f86070a3e15c42b7818103b6116c24187e502a201ec28982bb057e155c01e85a51fc100f606f84ff007a43ea052c439004a05e402b801f0136047420180a503761f9405582cd05be01ec05d845b0192037c27f85bb0a46181c24181510c0a00d410280e68193047421c80ab003e05e40dd80570fca0b7c03d80c90c0a0362064c09b0376015c0bc87e505be01ec05d825f017f113c0768179003e0b0442988e30b6a0444241860702bd02ee0bc8057003e022415b892c8157015c0bc809b0156058c3fa85b310160aa2055c2c705520c843fa8573022245b2052c09b007600940398f8680bb009402e8008813301847e8409583fe0022043c47f1fb5018637a8012807b) (ReplayFast.packedGroup 6 0x3600284bd0016005400480050002003403b8068801b00340048011000603bc04f833d1fb5004600286370002002c0dc8009000603bc0de809f0cf201dc0b38169051201fc034812f0afa13442a7808904960ed4764400d8016007400684db001600740048001200e23a4024400d8012027c0008fef001606f40388fcc8017000c01a800700120044005800d00c90046001803500220024001800701de123c00286790002060c0b380d5051100460018035000e0024002801300160034000809f1fde3f6c736801b0a16059c2be8b568017000c0058034801b000c01a80050c6e001c004800d000606f404f89d3027a0ccc07583310c2a13a4034801102d2157c1594011800a00042ed400d8012000c00380ef000a00040de809f001a0044048803d00d100460a3800d8012001c0de8e690002001c0de80091faa00142748069013e3f34001808901fe3f2a005c62b000a0f2c8bb4003800a000c21c809f00be002407a400380aa00140058021000618ac0a387b90276005c5f182e1001a03ec01f80cf0176061438280bf029100360058003004218ac09d82e117c6051c00286370c1e0324180823680070034008800500160f2c4ce8021001200045f18149003201ec11b8285019a1814001817f0906134c0aa825080330ec417081f0801b00441e5800b000a00340108637013e00940ba8be301d60b9406f89a9082602dc03c807a80230064002400b8022002a00cc0010185004600885f90a8e02f2008c017002203ea00bc53f0a2a13e2008c02300aa001400081bd0942033c23c808b018e0a1415c8530801f00ac002400b8012001404f800b00be076a005c00b0012000401d8069001e013c7bb400f801200ec06d8775016612140028637000212cc0b38377015a18b2005c009000a06f404f800b00be3f2a005c009000a000404f805f01d90016005801105960b1c0028635001d0016008800b0c620b2c1a1875f058e001431182930e221ca404782e8800b0004002809d09d201a400882cb06861d7c005802704e2010c0ed806d00964032008c4e9002e001400880430012006407c8068804f001400081bd1faa3f5c38a8fca80330014008808c802f04b4005401180161894010813b05c20312002c0090009003e04a82dd05f90016002809f001e00ec7f8400f8076004c01d809f00023fbc00584e7001e00b41248027008228940388adb010e1aa4736400f81a2002e04f800f0022005c01d800b005218ac189803909fe00247368793014e3b22005c0170076027c007800b00123fb2005c0170076000404f800f001600247f7400b802e003c008800914fe002a00bc09f001e06f4004809680230024008800f01e2000404f803b1fde006400b88e901e9006604f803b1fe2010413b81bd0532027c07084e90f26068c78f829f0242213c7644011801e027c0de901300020eac00880091f9900460de809f204a107400b80070e2e09e47c4885b05d6433c16382cd00a5003e004800f003201d4022803101ea12340088147005218ac09d82dd135203843d08236802300047f1801100dd003e00c8075008a01f4018800f01de09dc24a805d01063f840088a170eea21a2041c1bd0532000404f80290c56070c01c829f0a32028c09d8b5502121bdc5a9405d80023f8c0e180e10f2602ac79383f51da10066007800100fa01d4021801904920a2c8034019806201d402e8069091a000402180190976401a00cc03100ea0174034848d001e000403e804301c204bc10b808301a600643d789e7088a02141698ab0810b000419882c90f660ba41d8836d06d61bb40a2819081070114007803100ea010c13d8fe103ce39ca02ec045001e00c403a805d087203d202ec04301de09dc27480ef000201a4042913b167e3f8c330805c80fb004c03ac03b001d00c600780450062002401d8fe480af00240094031801e000401d8009201240340188a7f008500c63c98ed30c56015a007c1bd00fa01d40078007010600c40a38007037a002473481c3015602862468504810706f403a800f008a06f400380091f9501d603e8045001206f4050808301b23f2c07781bd016239a400c84e900e902c62068383029902860398fd6810701cc00081bd1faa047c07a407d8106010c0de807300f9020e0de800700fb00247e94045808a14f40de80091fa6001c2958042808b14f4022803b00124024274871500d101262748068808b00040de80450372001c0248009201a3f5403e8041002e038c07a407d882e1d4424a819504ee207455f87a721b61ef40508b2f0d760a941a8824d0fd6473c1094049808a001c0008048808b00040de8045207e00ec024c009200d0116021801d09b500c60de80091fad00ae04f805e80131e340588008800b06f404f80968003011400086270386218430182930ce6026c04f83cb0106067c024871f0c6e001417b80e900d21e2c01580310a8e14fc05a807c80170f340de809f09ce3e24005802c805701cc000809f0055020e339833b0e8a1cca024c0010c4e0a4c02287a10c060ba403d82c9058e1c34000860309fa02f439684770dd21a8a022c04500030f2c000887b00022f8c4d487a100f6050c33983cb144e03dc0248017000e026c03280830afa161c065872d05961c3427c84ff00f623d4263819281972f7c15e88f48107032c398406580d2))) (q (ReplayFast.packedGroup 4 0x6e405c807300070184000800300d200540b99003001e40040de8fd10372203c057879501de12140ed801108de00940198f2316723b32008c001001e4004001806901ae004200ac001002a3f7c00b89ab0031005e000800300d2003c80088910b26003402d879508ea004c0de8fd1002a3f7c0dc81db0cea11bc00f868d011602a403581011ffe10ec1e740158002000c034800f015e4002001c001001e40040018fdf078a004c00a800d11c20a2c7ff40158002003c0409000800700040de8fd1079a005c3508015001a06e4030800303b61a3400e80130e0243843d08bfb00f61fcc000800f2002116c00d820d1ffd007600180150031006e31086e72339006600681b903b60cb200bc001087206e400780612002026c097800303b639c45e8846b005e25e200ac061002a000a008c01120090056000800f2002004c0238fff089203ca008c0011ce222bc7ff400f89da00040de8098801b00040288001001a02e402c400d801a001c02b400d800e1bd400080091fd5002e05c8060800b0b8419a40039132000600780090002004400180ef013e3fbc2748069001600347f1801d091e00142ed91448023002427480690022002c1ec8011001a002c0048001009d0046274800b037a00340048fcb003a000c077809f1f9a00047ea849700d1) (q (ReplayFast.packedGroup 3 0x27644398bb10922157200cc00b000e004c004802915e603ba00bc00b020a004e00480130016000400388988027002c0528001000e005c009872301ee00347388bd101b9004e000800700260454000800700322c1c73840198002001c0758b4b1ffd005e00080070216400402d88f9004219fc1e4801306aa3ffc00b800d02ba216400c90030c3a10f401b4019883a1b3c32686f901e5005e0de80011ffe1484791900102e62bcc1888197018218f480182990746018c766860703121b3c3758a4e8017000400a800b0125005601d800f837a005400780670012018400ac001001e3e3400380091fa10046003804c801f) (ReplayFast.packedGroup 2 0x2a002400180010016004c00480108003002c0098001005218ac09d82dd0f420012000c00b002618ac09e800b002618ac1e291770002002400580071ce2003c0068fff002e02ac0509002801f004c040800b002618ac1e291770002003c0058007002600248008fff002e02ac80186cf0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41214 : (runProg 6 (evenMask 217) (s41214,get4 s41214 0) p41214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41214 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3614,Z7613,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z989,Z5078,Z989,Z989⟩,⟨Z1798,Z5814,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z7101,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u70 Z291 70),Z3863,Z7787,(R u70 Z291 70)⟩,⟨Z1180,(R Z5312 u127 127),Z1180,Z1180⟩,⟨(R u70 Z1970 70),Z6182,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u125 (R u113 Z2725 113) 125),Z7233,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z519,Z4860,Z519,Z519⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5467,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2144,Z6364,Z2144,Z2144⟩,⟨(R u57 Z2956 57),(R Z7385 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u70 Z714 70),Z4972,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 Z1577 32),(R Z5616 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2316 u61 61),Z6578,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,Z7496,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3649,Z7652,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1038 u68 68),(R Z5164 u127 127),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1846,Z5864,Z1846,Z1846⟩,⟨(R u113 Z2549 113),(R Z7134 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4056,(R Z7827 u122 122),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5345,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2013,Z6220,Z2013,Z2013⟩,⟨Z2779,(R Z7280 u122 122),Z2779,Z2779⟩⟩,⟨⟨(R Z559 u73 73),Z4904,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1445 96),(R Z5505 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2180,Z6404,Z2180,Z2180⟩,⟨(R Z3075 u59 59),Z7415,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z773,Z4995,Z773,Z773⟩,⟨(R u32 Z1635 32),(R Z5671 u127 127),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2348,Z6632,Z2348,Z2348⟩,⟨Z3420,Z7527,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,(R Z7675 u122 122),(R u4 Z156 4)⟩,⟨(R Z1093 u81 81),(R Z5221 u127 127),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6106,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z7181,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z351,Z4576,Z351,Z351⟩,⟨(R u89 Z1281 89),Z5368,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2032 48),Z6274,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2834 u127 127),Z7316,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u89 Z1504 89),(R Z5550 u127 127),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u123 Z2223 123),Z6454,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3182 u61 61),Z7446,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5020 u127 127),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5753,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z7043,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7549 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3820,(R Z7756 u122 122),(R u65 Z233 65)⟩,⟨(R u70 Z1138 70),Z5272,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1932,Z6142,Z1932,Z1932⟩,⟨Z2673,Z7207,Z2673,Z2673⟩⟩,⟨⟨(R Z480 u9 9),(R Z4767 u127 127),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u89 Z1338 89),Z5405,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2073 112),Z6318,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2873,(R Z7340 u122 122),Z2873,Z2873⟩⟩,⟨⟨(R Z665 u73 73),Z4947,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),Z5573,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6536,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,Z7468,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5047,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1753,Z5786,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z7078,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,Z7591,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7619,(R u65 Z24 65)⟩,⟨(R u4 Z999 4),(R Z5087 u127 127),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1809,Z5832,Z1809,Z1809⟩,⟨(R u112 Z2482 112),Z7108,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u70 Z295 70),Z3874,Z7798,(R u70 Z295 70)⟩,⟨Z1186,Z5325,Z1186,Z1186⟩,⟨Z1980,Z6194,Z1980,Z1980⟩,⟨Z2749,Z7249,Z2749,Z2749⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4865,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u123 Z1404 123),Z5476,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2153,Z6371,Z2153,Z2153⟩,⟨Z2965,Z7399,Z2965,Z2965⟩⟩,⟨⟨Z735,Z4976,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5634,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨Z3357,Z7503,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7656,(R u65 Z71 65)⟩,⟨Z1042,(R Z5192 u127 127),Z1042,Z1042⟩,⟨Z1856,Z5869,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z7145,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,⟨(R u32 Z1219 32),(R Z5351 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z6244,Z2018,Z2018⟩,⟨Z2784,Z7297,Z2784,Z2784⟩⟩,⟨⟨(R Z564 u73 73),Z4913,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1452 96),Z5511,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2186 u122 122),Z6416,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u123 Z3087 123),Z7419,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5000,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R Z5697 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6642 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3430,Z7533,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3760,Z7734,(R u4 Z160 4)⟩,⟨Z1102,Z5228,Z1102,Z1102⟩,⟨Z1900,Z6114,Z1900,Z1900⟩,⟨Z2647,Z7192,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z360 4),Z4660,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5376,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),(R Z6282 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2838 u127 127),Z7323,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4935,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u125 (R u89 Z1511 89) 125),(R Z5558 u127 127),(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2228,Z6462,Z2228,Z2228⟩,⟨(R (R Z3232 u59 59) u61 61),(R Z7450 u122 122),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z923,(R Z5028 u127 127),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5760 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z7054,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R Z7561 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3825,Z7769,(R u70 Z276 70)⟩,⟨Z1143,(R Z5284 u127 127),Z1143,Z1143⟩,⟨Z1951,Z6150,Z1951,Z1951⟩,⟨Z2677,Z7215,Z2677,Z2677⟩⟩,⟨⟨Z498,Z4776,Z498,Z498⟩,⟨(R Z1359 u122 122),(R Z5416 u127 127),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2084,Z6323,Z2084,Z2084⟩,⟨Z2882,Z7357,Z2882,Z2882⟩⟩,⟨⟨(R Z670 u73 73),(R Z4951 u127 127),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),Z5579,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6544,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩,⟨⟨Z969,Z5054,Z969,Z969⟩,⟨Z1761,Z5793,Z1761,Z1761⟩,⟨(R u48 Z2458 48),Z7085,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,Z7597,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3633,(R Z7627 u122 122),Z35⟩,⟨Z1017,(R Z5101 u127 127),Z1017,Z1017⟩,⟨Z1815,(R Z5837 u127 127),Z1815,Z1815⟩,⟨(R u112 Z2487 112),Z7113,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u70 Z299 70),Z3878,Z7808,(R u70 Z299 70)⟩,⟨Z1192,Z5334,Z1192,Z1192⟩,⟨Z1993,Z6202,Z1993,Z1993⟩,⟨(R (R Z2757 u50 50) u53 53),Z7258,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z544,(R Z4875 u127 127),Z544,Z544⟩,⟨(R u32 Z1420 32),Z5486,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2161,Z6382,Z2161,Z2161⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),Z7404,(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨Z742,Z4981,Z742,Z742⟩,⟨(R u96 Z1601 96),(R Z5649 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2334,Z6604,Z2334,Z2334⟩,⟨Z3388,Z7507,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7662,(R u65 Z128 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5198,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1867 u68 68),Z5887,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7154,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z342,Z4192,Z342,Z342⟩,⟨(R u96 Z1235 96),Z5358,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2022,Z6256,Z2022,Z2022⟩,⟨Z2795,Z7307,Z2795,Z2795⟩⟩,⟨⟨(R u4 Z574 4),Z4923,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1466,Z5542,Z1466,Z1466⟩,⟨Z2193,Z6424,Z2193,Z2193⟩,⟨(R (R u125 (R Z3152 u121 121) 125) u127 127),Z7426,(R (R u125 (R Z3152 u121 121) 125) u127 127),(R (R u125 (R Z3152 u121 121) 125) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5006,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),(R Z5707 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6660,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,Z7539,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3764,(R Z7738 u122 122),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u70 Z1127 70),Z5237,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1918,Z6122,Z1918,Z1918⟩,⟨(R (R Z2652 u50 50) u51 51),Z7196,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z404 u68 68),Z4734,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1325,Z5380,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z6298,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2856,Z7327,Z2856,Z2856⟩⟩,⟨⟨Z646,Z4939,Z646,Z646⟩,⟨(R u32 Z1521 32),Z5562,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 Z2232 123),Z6470,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3264,Z7456,Z3264,Z3264⟩⟩,⟨⟨(R Z931 u81 81),Z5032,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1730,Z5771,Z1730,Z1730⟩,⟨(R u48 Z2406 48),Z7064,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3496,Z7571,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3829,(R Z7773 u122 122),(R u70 Z283 70)⟩,⟨Z1160,Z5290,Z1160,Z1160⟩,⟨(R u70 Z1957 70),(R Z6158 u122 122),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2708 113),Z7220,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z4789,Z505,Z505⟩,⟨(R Z1381 u25 25),Z5427,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6336,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2891,Z7365,Z2891,Z2891⟩⟩,⟨⟨(R Z692 u6 6),Z4958,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1559 96),Z5584,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z6552,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,(R Z7480 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z979,Z5059,Z979,Z979⟩,⟨Z1770,Z5799,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z7089,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3531,Z7601,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3642,Z7646,(R u1 Z43 1)⟩,⟨Z1028,(R Z5137 u127 127),Z1028,Z1028⟩,⟨(R u4 Z1822 4),Z5857,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2511 113),Z7129,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3885,Z7819,Z310⟩,⟨Z1197,(R Z5339 u127 127),Z1197,Z1197⟩,⟨Z2006,Z6210,Z2006,Z2006⟩,⟨Z2771,Z7272,Z2771,Z2771⟩⟩,⟨⟨Z555,(R Z4900 u127 127),Z555,Z555⟩,⟨(R u32 Z1431 32),Z5499,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,Z6388,Z2167,Z2167⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),(R Z7408 u122 122),(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨Z763,Z4989,Z763,Z763⟩,⟨(R Z1624 u127 127),Z5666,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2339,Z6614,Z2339,Z2339⟩,⟨Z3395,Z7523,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3703,Z7668,(R u4 Z152 4)⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨Z1871,Z5938,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z7164 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,(R Z4512 u127 127),Z347,Z347⟩,⟨(R u96 Z1242 96),Z5363,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,Z6264,Z2026,Z2026⟩,⟨(R (R Z2810 u51 51) u53 53),Z7312,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z613 u68 68),Z4927,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u89 Z1498 89),Z5546,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2210 u59 59),Z6432,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R u125 (R Z3157 u121 121) 125) u127 127),Z7430,(R (R u125 (R Z3157 u121 121) 125) u127 127),(R (R u125 (R Z3157 u121 121) 125) u127 127)⟩⟩,⟨⟨Z883,Z5016,Z883,Z883⟩,⟨(R u96 Z1653 96),Z5714,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6680 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3449,(R Z7543 u122 122),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3799,(R Z7745 u122 122),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1131 70),Z5268,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1923,Z6134,Z1923,Z1923⟩,⟨Z2668,Z7202,Z2668,Z2668⟩⟩,⟨⟨Z472,(R Z4750 u127 127),Z472,Z472⟩,⟨(R Z1330 u25 25),(R Z5389 u127 127),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2065 112),Z6310,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,Z7334,Z2867,Z2867⟩⟩,⟨⟨Z654,Z4943,Z654,Z654⟩,⟨(R u32 Z1531 32),Z5568,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),Z6480,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7462,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z5036,Z936,Z936⟩,⟨(R (R Z1737 u33 33) u50 50),Z5776,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z7074,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3503,(R Z7575 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3858,(R Z7779 u122 122),(R u70 Z287 70)⟩,⟨Z1165,Z5307,Z1165,Z1165⟩,⟨(R u70 Z1963 70),Z6175,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7228,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R Z509 u73 73),Z4818,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u123 Z1395 123),(R Z5453 u127 127),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6352,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z2949 57),Z7372,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u70 Z702 70),Z4968,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1573 32),Z5608,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R Z6560 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,Z7492,Z3331,Z3331⟩⟩,⟨⟨(R Z984 u81 81),Z5073,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7097,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,Z7607,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7614,(R u65 Z19 65)⟩,⟨Z991,Z5080,Z991,Z991⟩,⟨Z1799,(R Z5815 u127 127),Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z7102,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u70 Z292 70),Z3866,(R Z7788 u122 122),(R u70 Z292 70)⟩,⟨Z1181,Z5313,Z1181,Z1181⟩,⟨Z1971,Z6184,Z1971,Z1971⟩,⟨(R u113 Z2726 113),Z7234,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z4861,Z522,Z522⟩,⟨(R u89 Z1400 89),Z5470,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2145,Z6366,Z2145,Z2145⟩,⟨Z2958,Z7388,Z2958,Z2958⟩⟩,⟨⟨(R u70 Z715 70),Z4973,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 Z1578 32),Z5618,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2318 u61 61),Z6580,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3651,Z7653,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1039 u68 68),(R Z5186 u127 127),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1847,(R Z5865 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z7138,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4060,(R Z7834 u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5346,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R Z6224 u122 122),Z2014,Z2014⟩,⟨Z2781,(R Z7284 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R Z560 u73 73),Z4905,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1446 96),Z5506,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2183 u122 122),Z6410,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3077 u59 59),Z7416,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z774,Z4996,Z774,Z774⟩,⟨(R u32 Z1642 32),(R Z5679 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6636,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,(R Z7528 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R Z7679 u122 122),(R u4 Z157 4)⟩,⟨(R Z1094 u81 81),Z5225,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6108,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2628,Z7188,Z2628,Z2628⟩⟩,⟨⟨Z352,(R Z4588 u127 127),Z352,Z352⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5373,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),Z6276,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2835 u127 127),(R Z7317 u122 122),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5551,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨Z3184,Z7447,Z3184,Z3184⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5021,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5757,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z7046,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7553,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3821,Z7759,(R u65 Z237 65)⟩,⟨Z1139,Z5274,Z1139,Z1139⟩,⟨(R Z1946 u6 6),Z6144,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2674,Z7208,Z2674,Z2674⟩⟩,⟨⟨(R Z481 u9 9),Z4769,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 Z1339 89),Z5412,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2074 112),Z6320,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2876,Z7353,Z2876,Z2876⟩⟩,⟨⟨(R Z666 u73 73),Z4948,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6538,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,Z7469,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5050 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1755,(R Z5787 u127 127),Z1755,Z1755⟩,⟨(R u112 Z2432 112),(R Z7079 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,Z7592,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7620 u122 122),(R u65 Z27 65)⟩,⟨(R u4 Z1001 4),Z5092,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1812,Z5833,Z1812,Z1812⟩,⟨(R u112 Z2483 112),Z7109,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u70 Z296 70),Z3875,Z7799,(R u70 Z296 70)⟩,⟨Z1187,Z5327,Z1187,Z1187⟩,⟨Z1988,Z6196,Z1988,Z1988⟩,⟨Z2750,Z7250,Z2750,Z2750⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4867 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u123 Z1406 123),Z5478,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨(R u123 Z3035 123),Z7401,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z738,Z4977,Z738,Z738⟩,⟨(R u32 Z1582 32),Z5636,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 Z2329 125),(R Z6590 u122 122),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3359,Z7504,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,(R Z7657 u122 122),(R u65 Z125 65)⟩,⟨Z1044,Z5193,Z1044,Z1044⟩,⟨Z1858,(R Z5870 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7146,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,⟨(R u32 Z1221 32),Z5353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,Z6246,Z2019,Z2019⟩,⟨Z2785,Z7299,Z2785,Z2785⟩⟩,⟨⟨Z565,(R Z4920 u127 127),Z565,Z565⟩,⟨(R u96 Z1456 96),Z5513,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2187 u122 122),Z6418,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3104 u122 122),(R Z7420 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5001 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5702,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6644 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,Z7534,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3761,Z7735,(R u4 Z161 4)⟩,⟨(R Z1116 u6 6),Z5229,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1905,Z6116,Z1905,Z1905⟩,⟨Z2648,Z7193,Z2648,Z2648⟩⟩,⟨⟨(R Z377 u6 6),(R Z4720 u127 127),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5377,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6284 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2839 u127 127),Z7324,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4936 u127 127),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u125 Z1512 125),Z5559,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u123 Z2229 123),Z6464,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R (R Z3234 u59 59) u61 61),Z7453,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z924,Z5029,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5764,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),Z7058,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,Z7568,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3826,Z7770,(R u70 Z277 70)⟩,⟨Z1148,Z5287,Z1148,Z1148⟩,⟨(R u70 Z1954 70),Z6152,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2678,Z7217,Z2678,Z2678⟩⟩,⟨⟨Z499,Z4779,Z499,Z499⟩,⟨Z1360,(R Z5417 u127 127),Z1360,Z1360⟩,⟨(R u57 Z2086 57),Z6328,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2887,(R Z7359 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6546,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7475,Z3322,Z3322⟩⟩,⟨⟨Z970,(R Z5055 u127 127),Z970,Z970⟩,⟨Z1762,Z5794,Z1762,Z1762⟩,⟨(R u48 Z2459 48),Z7086,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3527,Z7598,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,Z7643,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1019,Z5105,Z1019,Z1019⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,⟨(R u113 Z2506 113),Z7114,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7809 u122 122),Z300⟩,⟨Z1193,Z5336,Z1193,Z1193⟩,⟨Z1994,Z6204,Z1994,Z1994⟩,⟨(R Z2758 u53 53),(R Z7262 u122 122),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z545,Z4878,Z545,Z545⟩,⟨(R u32 Z1424 32),(R Z5487 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z6384,Z2162,Z2162⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),Z7405,(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨Z743,Z4983,Z743,Z743⟩,⟨(R u96 Z1603 96),(R Z5651 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2335 125),Z6606,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3392,Z7508,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,Z7663,(R u65 Z129 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5199,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1868 u68 68),Z5895,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2604 113),(R Z7155 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4216,Z343,Z343⟩,⟨(R u96 Z1236 96),Z5359,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2023,Z6258,Z2023,Z2023⟩,⟨Z2796,Z7308,Z2796,Z2796⟩⟩,⟨⟨Z588,Z4924,Z588,Z588⟩,⟨(R (R Z1488 u25 25) u61 61),Z5543,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R (R u125 (R Z3153 u121 121) 125) u127 127),Z7427,(R (R u125 (R Z3153 u121 121) 125) u127 127),(R (R u125 (R Z3153 u121 121) 125) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5013,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5710,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R Z6662 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3443,Z7540,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3793,Z7741,(R u4 (R Z165 u3 3) 4)⟩,⟨Z1128,Z5239,Z1128,Z1128⟩,⟨Z1919,Z6124,Z1919,Z1919⟩,⟨Z2664,Z7197,Z2664,Z2664⟩⟩,⟨⟨Z459,Z4737,Z459,Z459⟩,⟨Z1327,(R Z5381 u127 127),Z1327,Z1327⟩,⟨(R u112 Z2058 112),Z6300,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,Z7328,Z2864,Z2864⟩⟩,⟨⟨Z647,Z4940,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5563,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2235 123),Z6472,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7457,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z5033,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5773 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z7068,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,Z7572,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3830,Z7776,(R u70 Z284 70)⟩,⟨Z1161,(R Z5291 u127 127),Z1161,Z1161⟩,⟨(R u70 Z1959 70),(R Z6160 u122 122),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7221,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R Z506 u73 73),Z4804,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R (R Z1386 u25 25) u59 59),Z5429,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨Z2110,(R Z6338 u122 122),Z2110,Z2110⟩,⟨Z2892,Z7366,Z2892,Z2892⟩⟩,⟨⟨(R Z693 u6 6),(R Z4965 u127 127),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1560 96),(R Z5585 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6554,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R Z7483 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z981,Z5063,Z981,Z981⟩,⟨(R (R Z1786 u33 33) u51 51),Z5800,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7090,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,(R Z7602 u122 122),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3644,Z7647,(R u1 Z44 1)⟩,⟨Z1030,Z5138,Z1030,Z1030⟩,⟨(R u4 Z1828 4),(R Z5859 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2513 113),Z7130,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z320,Z3886,(R Z7820 u122 122),Z320⟩,⟨Z1198,Z5340,Z1198,Z1198⟩,⟨Z2007,Z6212,Z2007,Z2007⟩,⟨Z2776,Z7273,Z2776,Z2776⟩⟩,⟨⟨Z556,Z4901,Z556,Z556⟩,⟨(R u32 Z1432 32),Z5501,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2169,(R Z6390 u122 122),Z2169,Z2169⟩,⟨Z3052,Z7411,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4992,Z765,Z765⟩,⟨(R u32 Z1627 32),Z5667,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u125 Z2340 125),Z6616,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3397,Z7524,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,Z7669,(R u4 Z153 4)⟩,⟨Z1082,Z5205,Z1082,Z1082⟩,⟨Z1873,(R Z5942 u122 122),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z7167 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,Z4560,Z348,Z348⟩,⟨(R u96 Z1244 96),Z5364,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R (R Z2813 u51 51) u53 53),Z7313,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z616 u68 68),Z4928,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5547,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R Z2214 u59 59),Z6434,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3175,(R Z7431 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z894,Z5017,Z894,Z894⟩,⟨(R u96 Z1654 96),(R Z5724 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z6692 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7546,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3800,Z7748,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1133 70),Z5269,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨Z2669,Z7203,Z2669,Z2669⟩⟩,⟨⟨Z475,Z4754,Z475,Z475⟩,⟨Z1333,Z5393,Z1333,Z1333⟩,⟨(R u112 Z2067 112),Z6312,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2869,Z7335,Z2869,Z2869⟩⟩,⟨⟨Z658,Z4944,Z658,Z658⟩,⟨(R u32 Z1532 32),Z5569,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z6482 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7463,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5042,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z5783,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z7075,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3859,Z7782,(R u70 Z288 70)⟩,⟨Z1167,(R Z5309 u127 127),Z1167,Z1167⟩,⟨(R u70 Z1966 70),Z6176,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2719 113),Z7229,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4820,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u123 Z1396 123),Z5454,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6354,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z2950 57),Z7378,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z703,Z4969,Z703,Z703⟩,⟨(R u32 Z1574 32),Z5610,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,Z6570,Z2292,Z2292⟩,⟨Z3333,Z7493,Z3333,Z3333⟩⟩,⟨⟨(R Z985 u81 81),Z5074,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5811,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z7098,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3579,Z7608,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7615 u122 122),(R u65 Z20 65)⟩,⟨(R u4 Z992 4),Z5082,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1800,(R Z5816 u127 127),Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z7103,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u70 Z293 70),Z3868,(R Z7791 u122 122),(R u70 Z293 70)⟩,⟨Z1184,Z5323,Z1184,Z1184⟩,⟨Z1977,Z6186,Z1977,Z1977⟩,⟨Z2734,(R Z7235 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4862,Z531,Z531⟩,⟨(R u123 (R u89 Z1401 89) 123),(R Z5472 u127 127),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2146,Z6368,Z2146,Z2146⟩,⟨Z2959,(R Z7389 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z720,Z4974,Z720,Z720⟩,⟨(R u32 Z1579 32),Z5621,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z6584,Z2326,Z2326⟩,⟨Z3351,(R Z7498 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7654,(R u65 Z69 65)⟩,⟨(R Z1040 u68 68),(R Z5189 u127 127),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1850,(R Z5867 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z7139,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z4068,(R Z7837 u122 122),Z331⟩,⟨(R u32 Z1215 32),Z5347,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,Z6238,Z2015,Z2015⟩,⟨Z2782,(R Z7287 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R Z561 u73 73),Z4907,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),(R Z5507 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2184,Z6412,Z2184,Z2184⟩,⟨Z3078,Z7417,Z3078,Z3078⟩⟩,⟨⟨Z775,Z4997,Z775,Z775⟩,⟨(R u96 Z1643 96),(R Z5686 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6638,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3425,Z7531,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R Z7682 u122 122),(R u4 Z158 4)⟩,⟨Z1095,Z5226,Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6110,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2645,Z7189,Z2645,Z2645⟩⟩,⟨⟨Z353,Z4596,Z353,Z353⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5374,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z6278,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2836,Z7320,Z2836,Z2836⟩⟩,⟨⟨Z628,Z4933,Z628,Z628⟩,⟨(R u89 Z1509 89),Z5555,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2226,Z6458,Z2226,Z2226⟩,⟨(R u125 Z3193 125),Z7448,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z920,Z5025,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R Z7050 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,(R Z7554 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R Z7760 u122 122),(R u65 Z238 65)⟩,⟨(R u70 Z1140 70),Z5275,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1948 u6 6),Z6146,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2675,Z7211,Z2675,Z2675⟩⟩,⟨⟨(R Z483 u9 9),Z4770,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1341 89),Z5413,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2076 112),Z6321,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,Z7354,Z2878,Z2878⟩⟩,⟨⟨(R Z667 u73 73),Z4949,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),(R Z5576 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6540,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,Z7470,Z3319,Z3319⟩⟩,⟨⟨Z967,Z5051,Z967,Z967⟩,⟨Z1759,(R Z5788 u127 127),Z1759,Z1759⟩,⟨(R u112 Z2434 112),Z7082,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,Z7593,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,Z7623,(R u65 Z30 65)⟩,⟨(R u4 Z1005 4),Z5098,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1813,(R Z5834 u127 127),Z1813,Z1813⟩,⟨(R u112 Z2484 112),Z7110,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u70 Z297 70),Z3876,Z7804,(R u70 Z297 70)⟩,⟨Z1189,Z5330,Z1189,Z1189⟩,⟨Z1989,Z6198,Z1989,Z1989⟩,⟨Z2754,Z7253,Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4872,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1413,(R Z5480 u127 127),Z1413,Z1413⟩,⟨Z2158,Z6378,Z2158,Z2158⟩,⟨(R u123 Z3045 123),Z7402,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z739,(R Z4978 u127 127),Z739,Z739⟩,⟨(R u96 Z1599 96),Z5647,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2332,(R Z6592 u122 122),Z2332,Z2332⟩,⟨Z3384,Z7505,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7660,(R u65 Z126 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5194,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1865,(R Z5871 u127 127),Z1865,Z1865⟩,⟨(R Z2574 u122 122),Z7152,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,⟨(R u96 Z1229 96),Z5356,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,Z6248,Z2020,Z2020⟩,⟨Z2786,Z7302,Z2786,Z2786⟩⟩,⟨⟨(R u4 Z567 4),Z4921,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u96 Z1457 96),Z5516,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2188 u122 122),Z6420,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u125 Z3141 125),Z7424,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5002,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),(R Z5704 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6656,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z7535,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3762,Z7736,(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1121 u6 6),Z5230,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1906,Z6118,Z1906,Z1906⟩,⟨(R (R Z2649 u50 50) u51 51),Z7194,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4728 u127 127),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6294,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7325,Z2840,Z2840⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4937,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1519,Z5560,Z1519,Z1519⟩,⟨Z2230,Z6466,Z2230,Z2230⟩,⟨(R Z3235 u61 61),Z7454,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z927,Z5030,Z927,Z927⟩,⟨Z1712,Z5765,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z7062,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,Z7569,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3827,Z7771,(R u70 Z281 70)⟩,⟨Z1149,Z5288,Z1149,Z1149⟩,⟨Z1955,Z6154,Z1955,Z1955⟩,⟨Z2679,Z7218,Z2679,Z2679⟩⟩,⟨⟨Z501,(R Z4783 u127 127),Z501,Z501⟩,⟨Z1368,Z5422,Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z6332,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7362,Z2888,Z2888⟩⟩,⟨⟨Z677,Z4956,Z677,Z677⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6548,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7476 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z971,(R Z5056 u127 127),Z971,Z971⟩,⟨Z1763,Z5797,Z1763,Z1763⟩,⟨(R u48 Z2462 48),Z7087,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,Z7599,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,Z7644,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1022,Z5107,Z1022,Z1022⟩,⟨Z1818,(R Z5849 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R Z7115 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3881,(R Z7812 u122 122),Z308⟩,⟨Z1195,Z5337,Z1195,Z1195⟩,⟨Z1996,Z6206,Z1996,Z1996⟩,⟨(R (R Z2759 u50 50) u53 53),Z7265,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z546,Z4879,Z546,Z546⟩,⟨(R u32 Z1426 32),(R Z5493 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7406,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z748,Z4984,Z748,Z748⟩,⟨(R u96 Z1604 96),(R Z5652 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2337 125),Z6608,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3393,(R Z7509 u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R Z7664 u122 122),(R u65 Z130 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5200,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1869 u68 68),Z5930,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2605 113),Z7159,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z4276,Z344,Z344⟩,⟨(R u96 Z1238 96),Z5360,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,Z6260,Z2024,Z2024⟩,⟨Z2797,Z7310,Z2797,Z2797⟩⟩,⟨⟨Z595,Z4925,Z595,Z595⟩,⟨(R (R Z1489 u25 25) u61 61),Z5544,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2202,Z6428,Z2202,Z2202⟩,⟨(R (R u125 (R Z3154 u121 121) 125) u127 127),Z7428,(R (R u125 (R Z3154 u121 121) 125) u127 127),(R (R u125 (R Z3154 u121 121) 125) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5014,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5711,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z6664 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,Z7541,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3794,Z7743,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1129 70),(R Z5257 u127 127),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1920,Z6130,Z1920,Z1920⟩,⟨Z2665,Z7198,Z2665,Z2665⟩⟩,⟨⟨Z470,Z4741,Z470,Z470⟩,⟨(R Z1328 u25 25),Z5386,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2061 112),Z6302,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,(R Z7329 u122 122),Z2865,Z2865⟩⟩,⟨⟨Z648,Z4941,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5564,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,Z6476,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7458 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z5034,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5774,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z7072,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3500,Z7573,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3831,Z7777,(R u70 Z285 70)⟩,⟨Z1162,Z5293,Z1162,Z1162⟩,⟨(R u70 Z1960 70),Z6170,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2713 113),Z7223,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u73 73),(R Z4812 u127 127),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1388 89),(R Z5430 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2130 u121 121),(R Z6340 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7367 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4966,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1561 96),(R Z5586 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6556,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩,⟨⟨Z982,Z5068,Z982,Z982⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5801 u127 127),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),Z7091,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,Z7605,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3645,Z7648,(R u1 Z45 1)⟩,⟨(R Z1036 u68 68),Z5154,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1834 4),(R Z5861 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4012,Z7823,(R (R Z321 u3 3) u5 5)⟩,⟨Z1199,Z5342,Z1199,Z1199⟩,⟨Z2009,Z6216,Z2009,Z2009⟩,⟨Z2777,Z7274,Z2777,Z2777⟩⟩,⟨⟨Z557,(R Z4902 u127 127),Z557,Z557⟩,⟨(R u96 Z1440 96),Z5503,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2171,(R Z6392 u122 122),Z2171,Z2171⟩,⟨Z3066,Z7413,Z3066,Z3066⟩⟩,⟨⟨Z771,Z4993,Z771,Z771⟩,⟨(R u32 Z1628 32),Z5668,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u125 Z2341 125),(R Z6618 u122 122),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3412,Z7525,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R Z7670 u122 122),(R u4 Z154 4)⟩,⟨(R Z1090 u81 81),Z5212,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6102,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7175,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z349,Z4564,Z349,Z349⟩,⟨(R u96 Z1245 96),Z5366,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨Z2829,Z7314,Z2829,Z2829⟩⟩,⟨⟨(R Z617 u68 68),Z4929,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u125 Z1501 125),Z5548,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨Z3177,Z7444,Z3177,Z3177⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5018,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),(R Z5749 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z7039,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7547,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3810,Z7750,(R u65 Z231 65)⟩,⟨Z1134,Z5270,Z1134,Z1134⟩,⟨Z1927,Z6138,Z1927,Z1927⟩,⟨Z2670,Z7205,Z2670,Z2670⟩⟩,⟨⟨Z477,Z4758,Z477,Z477⟩,⟨(R u89 Z1335 89),Z5394,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2070 112),Z6314,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2870,Z7336,Z2870,Z2870⟩⟩,⟨⟨Z660,Z4945,Z660,Z660⟩,⟨(R u32 Z1533 32),Z5570,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R Z6484 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7464,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5044,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1750,Z5784,Z1750,Z1750⟩,⟨(R u112 Z2428 112),Z7076,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3506,Z7589,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3860,Z7783,(R u70 Z289 70)⟩,⟨Z1175,Z5310,Z1175,Z1175⟩,⟨(R u70 Z1968 70),Z6178,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2720 113),Z7230,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4821,Z512,Z512⟩,⟨(R u89 Z1397 89),Z5464,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6356,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u57 Z2952 57),Z7379,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u70 Z705 70),Z4970,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1575 32),Z5611,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6572,Z2295,Z2295⟩,⟨Z3335,Z7494,Z3335,Z3335⟩⟩,⟨⟨(R Z986 u81 81),Z5075,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1796,Z5812,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z7099,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R Z7609 u122 122),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7618,(R u65 Z23 65)⟩,⟨Z993,Z5085,Z993,Z993⟩,⟨Z1801,Z5823,Z1801,Z1801⟩,⟨(R u112 Z2481 112),(R Z7104 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u70 Z294 70),Z3873,Z7797,(R u70 Z294 70)⟩,⟨Z1185,Z5324,Z1185,Z1185⟩,⟨Z1978,Z6188,Z1978,Z1978⟩,⟨Z2748,Z7248,Z2748,Z2748⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4863,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5473,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2150,Z6370,Z2150,Z2150⟩,⟨Z2962,Z7398,Z2962,Z2962⟩⟩,⟨⟨Z724,Z4975,Z724,Z724⟩,⟨(R u32 Z1580 32),(R Z5624 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u125 Z2327 125),Z6586,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3352,Z7502,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7655,(R u65 Z70 65)⟩,⟨(R Z1041 u68 68),(R Z5191 u127 127),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1852,(R Z5868 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z7140,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,Z4072,(R Z7843 u122 122),Z332⟩,⟨(R u32 Z1216 32),Z5349,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6242,Z2016,Z2016⟩,⟨Z2783,Z7293,Z2783,Z2783⟩⟩,⟨⟨(R Z562 u73 73),Z4911,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1451 96),(R Z5508 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2185 u122 122),Z6414,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u123 Z3086 123),Z7418,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z777,Z4999,Z777,Z777⟩,⟨(R u96 Z1644 96),(R Z5692 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6640,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3759,Z7733,(R u4 Z159 4)⟩,⟨Z1100,Z5227,Z1100,Z1100⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨Z2646,Z7190,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z359 4),(R Z4620 u127 127),(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5375,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),Z6280,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2837 u127 127),Z7322,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z634,Z4934,Z634,Z634⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5556,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u123 Z2227 123),Z6460,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3210 u122 122),Z7449,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z922,Z5027,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,Z7053,Z2401,Z2401⟩,⟨Z3488,(R Z7558 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3824,(R Z7763 u122 122),(R u65 Z239 65)⟩,⟨(R u70 Z1141 70),(R Z5276 u127 127),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1950 u6 6),Z6148,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2676,(R Z7212 u122 122),Z2676,Z2676⟩⟩,⟨⟨Z497,Z4774,Z497,Z497⟩,⟨Z1350,(R Z5414 u127 127),Z1350,Z1350⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨Z2879,Z7355,Z2879,Z2879⟩⟩,⟨⟨(R Z669 u73 73),Z4950,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),Z5578,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6542,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z7471 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z968,(R Z5053 u127 127),Z968,Z968⟩,⟨Z1760,Z5792,Z1760,Z1760⟩,⟨(R u112 Z2436 112),Z7083,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3524,(R Z7594 u122 122),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3632,(R Z7624 u122 122),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1016,Z5100,Z1016,Z1016⟩,⟨Z1814,(R Z5836 u127 127),Z1814,Z1814⟩,⟨(R u112 Z2485 112),Z7111,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u70 Z298 70),Z3877,(R Z7805 u122 122),(R u70 Z298 70)⟩,⟨Z1190,Z5332,Z1190,Z1190⟩,⟨Z1990,Z6200,Z1990,Z1990⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7254 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z543,Z4874,Z543,Z543⟩,⟨(R u32 Z1414 32),Z5484,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2159,Z6380,Z2159,Z2159⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),Z7403,(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨Z741,Z4979,Z741,Z741⟩,⟨(R u96 Z1600 96),Z5648,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2333 125),Z6602,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7661,(R u65 Z127 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5195,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1866 u68 68),(R Z5872 u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2602 113),Z7153,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z4152,Z341,Z341⟩,⟨(R u96 Z1232 96),Z5357,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z6254,Z2021,Z2021⟩,⟨Z2787,Z7303,Z2787,Z2787⟩⟩,⟨⟨(R u4 Z573 4),Z4922,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u96 Z1458 96),(R Z5531 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u125 Z3151 125),Z7425,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5004,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),(R Z5706 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6658,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R Z7536 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3763,Z7737,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u70 Z1124 70),Z5231,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1912,Z6120,Z1912,Z1912⟩,⟨(R (R Z2651 u50 50) u51 51),Z7195,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4732 u127 127),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1323,Z5379,Z1323,Z1323⟩,⟨(R u48 Z2048 48),Z6296,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2841,Z7326,Z2841,Z2841⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4938,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5561,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2231 123),Z6468,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3236 u59 59),Z7455,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R Z930 u81 81),Z5031,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1723,(R Z5767 u127 127),Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z7063,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,Z7570,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3828,Z7772,(R u70 Z282 70)⟩,⟨Z1159,Z5289,Z1159,Z1159⟩,⟨Z1956,Z6156,Z1956,Z1956⟩,⟨Z2680,Z7219,Z2680,Z2680⟩⟩,⟨⟨Z504,Z4784,Z504,Z504⟩,⟨Z1377,Z5423,Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z6334,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,Z7363,Z2890,Z2890⟩⟩,⟨⟨Z678,Z4957,Z678,Z678⟩,⟨(R u96 Z1558 96),(R Z5583 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6550,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,Z7479,Z3324,Z3324⟩⟩,⟨⟨Z972,Z5057,Z972,Z972⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z7088,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3530,Z7600,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,Z7645,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1024,Z5128,Z1024,Z1024⟩,⟨Z1821,(R Z5852 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2509 113),Z7128,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3883,Z7818,Z309⟩,⟨Z1196,Z5338,Z1196,Z1196⟩,⟨Z2004,Z6208,Z2004,Z2004⟩,⟨Z2770,(R Z7269 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z547,Z4889,Z547,Z547⟩,⟨(R u32 Z1430 32),(R Z5498 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2166,Z6387,Z2166,Z2166⟩,⟨(R (R u123 Z3050 123) u127 127),Z7407,(R (R u123 Z3050 123) u127 127),(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨Z749,Z4985,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5665,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2338 125),Z6612,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3394,Z7522,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3701,Z7667,(R Z139 u68 68)⟩,⟨Z1070,Z5201,Z1070,Z1070⟩,⟨(R Z1870 u68 68),Z5934,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z7160 u122 122),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z345,Z4384,Z345,Z345⟩,⟨(R u96 Z1241 96),(R Z5362 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨Z2807,Z7311,Z2807,Z2807⟩⟩,⟨⟨(R Z612 u68 68),Z4926,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u89 Z1497 89),Z5545,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7429,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5015,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5712,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6676,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,Z7542,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3795,Z7744,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1130,Z5258,Z1130,Z1130⟩,⟨Z1922,Z6132,Z1922,Z1922⟩,⟨Z2666,(R Z7199 u122 122),Z2666,Z2666⟩⟩,⟨⟨Z471,Z4743,Z471,Z471⟩,⟨(R Z1329 u25 25),Z5388,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2064 112),Z6304,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,Z7333,Z2866,Z2866⟩⟩,⟨⟨Z653,Z4942,Z653,Z653⟩,⟨(R u32 Z1530 32),(R Z5565 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7461,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),(R Z5035 u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5775,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z7073,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3501,Z7574,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3854,Z7778,(R u70 Z286 70)⟩,⟨Z1164,(R Z5297 u127 127),Z1164,Z1164⟩,⟨Z1962,Z6174,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z7224 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z508 u73 73),Z4816,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5436,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R Z2131 u73 73),Z6350,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u57 Z2947 57),Z7371,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z697 u6 6),Z4967,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1572,(R Z5597 u127 127),Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R Z6558 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,Z7491,Z3328,Z3328⟩⟩,⟨⟨(R Z983 u81 81),(R Z5072 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5807,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7092 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,Z7606,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3647,(R Z7649 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,(R Z5156 u127 127),Z1037,Z1037⟩,⟨Z1845,(R Z5862 u127 127),Z1845,Z1845⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7133,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4024,(R Z7824 u122 122),(R (R Z322 u3 3) u5 5)⟩,⟨Z1200,Z5344,Z1200,Z1200⟩,⟨Z2010,Z6218,Z2010,Z2010⟩,⟨Z2778,Z7279,Z2778,Z2778⟩⟩,⟨⟨Z558,(R Z4903 u127 127),Z558,Z558⟩,⟨(R u96 Z1444 96),Z5504,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,Z6402,Z2177,Z2177⟩,⟨Z3068,Z7414,Z3068,Z3068⟩⟩,⟨⟨Z772,Z4994,Z772,Z772⟩,⟨(R u32 Z1629 32),Z5669,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,(R Z6620 u122 122),Z2343,Z2343⟩,⟨Z3417,Z7526,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3716,Z7673,(R u4 Z155 4)⟩,⟨(R Z1091 u81 81),Z5214,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6104,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7176,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z350,Z4568,Z350,Z350⟩,⟨(R u96 Z1247 96),Z5367,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,Z6272,Z2029,Z2029⟩,⟨Z2832,Z7315,Z2832,Z2832⟩⟩,⟨⟨Z618,Z4930,Z618,Z618⟩,⟨(R u89 Z1503 89),Z5549,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u123 Z2218 123),(R Z6440 u122 122),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3181 u61 61),Z7445,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5019,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),(R Z5752 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z7040,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7548,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,Z7755,(R u65 Z232 65)⟩,⟨(R u70 Z1137 70),Z5271,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1930,Z6140,Z1930,Z1930⟩,⟨Z2672,Z7206,Z2672,Z2672⟩⟩,⟨⟨Z478,Z4760,Z478,Z478⟩,⟨(R u89 Z1336 89),Z5404,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2071 112),Z6316,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2872,Z7339,Z2872,Z2872⟩⟩,⟨⟨Z664,Z4946,Z664,Z664⟩,⟨(R u32 Z1534 32),(R Z5571 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6534,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7465 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5046 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1751,(R Z5785 u127 127),Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z7077,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,Z7590,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3861,(R Z7784 u122 122),(R u70 Z290 70)⟩,⟨Z1178,(R Z5311 u127 127),Z1178,Z1178⟩,⟨(R u70 Z1969 70),Z6180,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7231,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z518,(R Z4848 u127 127),Z518,Z518⟩,⟨(R u89 Z1398 89),Z5466,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z7384,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4971,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1576 32),Z5612,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2313,Z6576,Z2313,Z2313⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩,⟨⟨(R Z988 u81 81),Z5076,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1797,(R Z5813 u127 127),Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z7100,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41214 ok41214)
