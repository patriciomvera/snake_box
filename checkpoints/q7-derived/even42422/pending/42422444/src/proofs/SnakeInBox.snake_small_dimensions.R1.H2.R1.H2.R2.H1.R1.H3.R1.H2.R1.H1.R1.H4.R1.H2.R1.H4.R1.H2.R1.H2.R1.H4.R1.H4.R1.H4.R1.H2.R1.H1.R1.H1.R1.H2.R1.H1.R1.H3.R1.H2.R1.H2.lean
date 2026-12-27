import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 90117) (lf 90117)) (node (lf 93696104730989123407757334) (lf 7895990176750040891422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 141304022384662) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577380161132323012656) (lf 311318) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14228553880) (lf 3244411) (lf 14228553880) (lf 14228553880)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 16510099574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 9002893898167406329882) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 104464343359642) (lf 7896125277042280857616) (lf 104464343359642) (lf 104464343359642)) (node (lf 125358017413317) (lf 9372062977818008420398) (lf 125358017413317) (lf 125358017413317)) (node (lf 778273) (lf 9395552268) (lf 778273) (lf 778273)) (node (lf 2105585) (lf 134148203790374) (lf 2105585) (lf 2105585))) (node (node (lf 61026184060967) (lf 9297915703657241051164) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738445) (lf 9371909876321398472788) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579047833768) (lf 311310) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326247) (lf 909834881834991684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812045835) (lf 3318163) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 7896044219945569435678) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587207) (lf 909817295487451172) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675407239156768852) (lf 945853783786012694) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1261056277933719577) (lf 3539327) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325175) (lf 9371900844932887904296) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 1157559257807093828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306040904549089338) (lf 9224480007033692536858) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 12101532535098593321030) (lf 9298086854736732602422) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810593) (lf 127552744914956) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 135251876560946) (lf 3514795) (lf 3514795))) (node (node (lf 7583703085) (lf 7822239228152575868956) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 1319041) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980467885) (lf 15972810766) (lf 16980467885) (lf 16980467885)) (node (lf 3227955) (lf 1099009158747635782) (lf 3227955) (lf 3227955)))) (node (node (node (lf 95118293082253) (lf 3260777) (lf 95118293082253) (lf 95118293082253)) (node (lf 11585104751533025091610) (lf 9298086841542593069086) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 141303753916454) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 1126034055449444374) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501148682) (lf 7895891089861657165840) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 7600869301964008489006) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1044946175029739594) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 137449960325156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087979945549858) (lf 9371765728147973521432) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300683) (lf 9371864826031473524794) (lf 58829174300683) (lf 58829174300683)) (node (lf 2007269) (lf 1125976880844423180) (lf 2007269) (lf 2007269)) (node (lf 3277079) (lf 16778215494) (lf 3277079) (lf 3277079))) (node (node (lf 1378133375302656034) (lf 7600977378459460927516) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 88520081850380) (lf 7583965257) (lf 7583965257)) (node (lf 1135039062795190444) (lf 127550328717326) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3506497))) (node (node (node (lf 9961593097067841052682) (lf 3178869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094074925) (lf 9372062969021915398174) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 17248632906) (lf 14564368537) (lf 14564368537)) (node (lf 140204310323383) (lf 10335338522) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537361549) (lf 7379454313390888255504) (lf 10537361549) (lf 10537361549)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 1157562559697469558) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889919) (lf 9224480012531250675748) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15637749925) (lf 7526983236581629083676) (lf 15637749925) (lf 15637749925)) (node (lf 12249052440094493458444) (lf 9372062992111659581512) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 738675003700232206) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490077) (lf 134156391448686) (lf 3490077) (lf 3490077))) (node (node (lf 134702322573477) (lf 9298140883638609985564) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157712302146) (lf 141300800765966) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192058063) (lf 1108019656671526926) (lf 132507192058063) (lf 132507192058063)) (lf 3424585)))) (node (node (node (node (lf 4630814725) (lf 3293523) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287311026) (lf 8043591150937750011934) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368595) (lf 1157522971104264218) (lf 14564368595) (lf 14564368595)) (node (lf 16175194321) (lf 135247849373718) (lf 16175194321) (lf 16175194321))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 8855337967672552390696) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 17249026170) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812229816) (lf 1071941381092065306) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122058542678175) (lf 9298122862643030704144) (lf 122058542678175) (lf 122058542678175)) (node (lf 12027664488512367419458) (lf 9371864822732938641460) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056857) (lf 909804095509151756) (lf 1056857) (lf 1056857)) (node (lf 3219847) (lf 1071967769371164710) (lf 3219847) (lf 3219847))) (node (node (lf 12752126127) (lf 8043555121041219354652) (lf 12752126127) (lf 12752126127)) (node (lf 44535523106831) (lf 9371927891819419615318) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960523) (lf 115454224154638) (lf 7449960523) (lf 7449960523)) (node (lf 3506473) (lf 8781560013969997512772) (lf 3506473) (lf 3506473)))) (node (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 1318950) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028053) (lf 1044942872669356054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17044376608779) (lf 837755297094647836) (lf 17044376608779) (lf 17044376608779)) (node (lf 516153) (lf 9298239969427482083368) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 141300800766022) (lf 6241869909) (lf 6241869909)) (node (lf 140204578660539) (lf 945846087204519972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29139809902597) (lf 7822131139562495524888) (lf 29139809902597) (lf 29139809902597)) (node (lf 15638012101) (lf 9371900852629469298742) (lf 15638012101) (lf 15638012101)) (node (lf 2105553) (lf 137448349712396) (lf 2105553) (lf 2105553)) (node (lf 3211535) (lf 115461874925636) (lf 3211535) (lf 3211535))) (node (node (lf 11879702701) (lf 9297978754052024352796) (lf 11879702701) (lf 11879702701)) (node (lf 130855844045002) (lf 134151224172660) (lf 130855844045002) (lf 130855844045002)) (node (lf 16980517069) (lf 882803388063301646) (lf 16980517069) (lf 16980517069)) (node (lf 3391797) (lf 9002956974950468698186) (lf 3391797) (lf 3391797)))) (node (node (node (lf 94568470151309) (lf 3211631) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015911276699) (lf 8855392005370522796062) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 11946434610) (lf 5973385289) (lf 5973385289)) (node (lf 69826975031351) (lf 7748371185964799000602) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073901723) (lf 7600761199080276983824) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 9150404811357684154414) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1157555960211685458) (lf 14832803997) (lf 14832803997)) (node (lf 16980599005) (lf 8781451909986754379812) (lf 16980599005) (lf 16980599005))) (node (node (lf 31338833174565) (lf 7896134288639582126104) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 9150566947541339553850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 9076743917160580661260) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 134153975529546) (lf 3408153) (lf 3408153))) (node (node (lf 12483723443) (lf 8043708243428550230044) (lf 12483723443) (lf 12483723443)) (node (lf 14027448521) (lf 1098955282677243916) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 945866977925742606) (lf 69826572574799) (lf 69826572574799)) (lf 3195205))) (node (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 7600842277067709333544) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 17248698450) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144050661371723958) (lf 130852219371546) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302559) (lf 7600833256674315042832) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 882782497342078988) (lf 14967070927) (lf 14967070927)) (node (lf 140204310388927) (lf 13556596774) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26941055082509) (lf 8043492070646436053020) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 945840589646282766) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 137455329034356) (lf 3490079) (lf 3490079))) (node (node (lf 16443220149) (lf 9372080982320913285148) (lf 16443220149) (lf 16443220149)) (node (lf 14363033811) (lf 135250735710222) (lf 14363033811) (lf 14363033811)) (node (lf 132507191861423) (lf 882790193923571734) (lf 132507191861423) (lf 132507191861423)) (lf 3162443)))) (node (node (node (node (lf 1384601) (lf 3424597) (lf 1384601) (lf 1384601)) (node (lf 3825655849) (lf 7822239229252087496734) (lf 3825655849) (lf 3825655849)) (node (lf 14295916741) (lf 1157552657918656538) (lf 14295916741) (lf 14295916741)) (node (lf 16175145169) (lf 13556596758) (lf 16175145169) (lf 16175145169))) (node (node (lf 1252047977422454807) (lf 3506557) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 7822347321140702724136) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1157552659529269298) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979483) (lf 9224281848650087874586) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 9372080975723843518480) (lf 270361) (lf 270361)) (node (lf 1468220762757849154) (lf 8043618185729653817398) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827037) (lf 1098955282677284876) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 1126035154961088550) (lf 3285391) (lf 3285391))) (node (node (lf 130854635831471) (lf 7822203199355556839452) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232104534031) (lf 9372062999808240975958) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056427) (lf 135247849373710) (lf 2056427) (lf 2056427)) (node (lf 3440941) (lf 9003056050843736145988) (lf 3440941) (lf 3440941)))) (node (node (node (lf 24740152582149) (lf 3162467) (lf 24740152582149) (lf 24740152582149)) (node (lf 16711622825) (lf 9298059819944828796958) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 141300398063654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 127550328717334) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 32437673615371) (lf 1144014369366499382) (lf 32437673615371) (lf 32437673615371)) (node (lf 499761) (lf 7600842279266732589100) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 130850541649990) (lf 6241820749) (lf 6241820749)) (node (lf 1144052860663316666) (lf 107763145932836) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10773132750418740527108) (lf 9297870665461944008728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50033081294923) (lf 9371909859828724056118) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 7748434228663000907788) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 135253084520516) (lf 3375377) (lf 3375377))) (node (node (lf 11879686289) (lf 7600896313666168111132) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 76968364351500) (lf 1712209) (lf 1712209)) (node (lf 16980418733) (lf 1071954575231434766) (lf 16980418733) (lf 16980418733)) (node (lf 3522871) (lf 9224480049914646020200) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453732493) (lf 3342703) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 855787295844221082) (lf 9298122870339612098590) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973286937) (lf 13154394180) (lf 5973286937) (lf 5973286937)) (node (lf 1684415537855774774) (lf 10335076378) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119859250954395) (lf 6198817656675055681552) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105533) (lf 8043618181331607306286) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1157555961688080488) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1125990074983956516) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128485) (lf 9372062965723380514840) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398221003) (lf 9372062984415078187066) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577847527) (lf 97859890495502) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 130855977467986) (lf 3522841) (lf 3522841))) (node (node (lf 64324987412517) (lf 8043735265026314502172) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 141298250317838) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324271) (lf 1107996566926999566) (lf 69826438324271) (lf 69826438324271)) (lf 3342661))) (node (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 12685107357) (lf 9150368779262130241576) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 17248878696) (lf 52232909905947) (lf 52232909905947)) (node (lf 2039929) (lf 7231925402294775332890) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 7895990169053459496976) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412128261) (lf 9371900848231422787630) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 76968364261388) (lf 17114587351) (lf 17114587351)) (node (lf 2105473) (lf 16375513126) (lf 2105473) (lf 2105473))) (node (node (lf 11879686309) (lf 9371657643955939688476) (lf 11879686309) (lf 11879686309)) (node (lf 14832738507) (lf 9371909873022863589454) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803273) (lf 11006148622) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 8781532982476628590642) (lf 3260709) (lf 3260709))) (node (node (lf 31339772796967) (lf 7895963155152276619294) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 1318934) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203773255855) (lf 1071941381091704854) (lf 140203773255855) (lf 140203773255855)) (lf 3293515)))) (node (node (node (node (lf 13490266257) (lf 3473751) (lf 13490266257) (lf 13490266257)) (node (lf 3825639449) (lf 7379535385880762466334) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 11006148641) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867093) (lf 16375513110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 9371873823335123632168) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 141300398080068) (lf 138003407855819) (lf 138003407855819)) (node (lf 67627146502203) (lf 9224416956638909235226) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319065) (lf 6862891440528599253016) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 107761535320076) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 115460666966066) (lf 3350935) (lf 3350935))) (node (node (lf 3288719401) (lf 8043591149838238384156) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 9372063014101892137072) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250187) (lf 573454) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 9076897070334237114436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624059232283) (lf 7896134291938117009438) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060287959250) (lf 141301337702438) (lf 122060287959250) (lf 122060287959250)) (node (lf 1135043461982748852) (lf 1071984262045827094) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10404224882845128286218) (lf 5829855753602429288464) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1056825) (lf 7896161321232462676012) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 141303753916486) (lf 6241755165) (lf 6241755165)) (node (lf 68727732084829) (lf 127554355527716) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125356406538405) (lf 7600842268271616311320) (lf 125356406538405) (lf 125356406538405)) (node (lf 50032947060747) (lf 9372062982216054931510) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908965) (lf 1044912086343794700) (lf 1908965) (lf 1908965)) (node (lf 3490065) (lf 15570108486) (lf 3490065) (lf 3490065))) (node (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 10805673996) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063198040236) (lf 1071964470836232206) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3375425))) (node (node (node (lf 25840603750411) (lf 3457393) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094124085) (lf 9298140884738121613342) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 2105414) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440087) (lf 1071941381091803162) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 51129237069837) (lf 7822131135164449013776) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 9150485876150976970798) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1157559260625666158) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186097745982) (lf 9224281854147646013476) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11879653541) (lf 6641539521041959993372) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 9371873840927309676616) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 130849265860622) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 130857453863016) (lf 3375389) (lf 3375389))) (node (node (lf 101716973740197) (lf 9298122869240100470812) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 2105358) (lf 50033618231379) (lf 50033618231379)) (node (lf 13503521126143666798638) (lf 1099005860212703246) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260743))) (node (node (node (lf 14295670937) (lf 3539321) (lf 14295670937) (lf 14295670937)) (node (lf 16980091061) (lf 7822239234749645635624) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 16375513121) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528440295481) (lf 9224173762259030786074) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882882575) (lf 9371765723749927010320) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953868503918561476612) (lf 9371909855430677545006) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114587295) (lf 693631310979350540) (lf 17114587295) (lf 17114587295)) (node (lf 1056881) (lf 945863679390810150) (lf 1056881) (lf 1056881))) (node (node (lf 12684992653) (lf 7600815248872875294748) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 9372062995410194464846) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 945846087204503566) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 1071954575231598642) (lf 3211559) (lf 3211559))) (node (node (lf 65424633258023) (lf 7527046288075924013086) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 141302814277654) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372026984762365821102) (lf 801730896981164054) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490125))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3195219) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 135802102669491) (lf 8043564129339985739806) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262711230532) (lf 10335035418) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 111225898279995991730552880) (lf 4697931798) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14228553884) (lf 3277179) (lf 14228553884) (lf 14228553884)) (node (lf 4228341807) (lf 9371783751342576058408) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 17248993398) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 9076680874462378754074) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 122056529404058) (lf 9371864802941729341456) (lf 122056529404058) (lf 122056529404058)) (node (lf 125358554284229) (lf 9372080992216517935150) (lf 125358554284229) (lf 125358554284229)) (node (lf 761945) (lf 801717702841647116) (lf 761945) (lf 761945)) (node (lf 3162371) (lf 135247849635878) (lf 3162371) (lf 3162371))) (node (node (lf 34637770711055) (lf 9371702679952213475356) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 9298239993616737894484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 97859890626574) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408169) (lf 1044942872669372484) (lf 3408169) (lf 3408169)))) (node (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 12416639157) (lf 8043618172535514284062) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1157552658589745188) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407239156768820) (lf 107756837699606) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1515673) (lf 711652308504789016) (lf 1515673) (lf 1515673)) (node (lf 17114325167) (lf 8855401018067335692328) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 1157560357318737988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067163867) (lf 11006165028) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1351717) (lf 6862900447727854010392) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321028) (lf 9371873831031705026614) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777873) (lf 130851279847436) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 137450899849266) (lf 3547567) (lf 3547567))) (node (node (lf 3288670225) (lf 7896026204447548293148) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491851) (lf 141300398063649) (lf 131406606491851) (lf 131406606491851)) (node (lf 15772262573) (lf 16375513102) (lf 15772262573) (lf 15772262573)) (node (lf 3277107) (lf 1108016358136594502) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 103916399648923) (lf 9371873817837565493278) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401673) (lf 141304022384678) (lf 5973401673) (lf 5973401673)) (node (lf 69827109511255) (lf 90170288537626) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 5829873768000938803216) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 7600878309163263246382) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157552661139882058) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227422780) (lf 7231925407792333471780) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1324087980348203042) (lf 8043618169236979400728) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 8043708259921224646714) (lf 58829979607051) (lf 58829979607051)) (node (lf 1876165) (lf 7748542315054057996300) (lf 1876165) (lf 1876165)) (node (lf 3293463) (lf 115462277578826) (lf 3293463) (lf 3293463))) (node (node (lf 1378133375436873762) (lf 8043699236229295472668) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436416017) (lf 945844441829752844) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 130849266253838) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 9961593105863934074890) (lf 3277173) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094074909) (lf 9372080983420424912926) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 14093533217) (lf 16711885001) (lf 16711885001)) (node (lf 140204310192311) (lf 111061009776666) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861581) (lf 7600815242275805528080) (lf 12684861581) (lf 12684861581)) (node (lf 581699) (lf 7896134300734210031662) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 738667307118739468) (lf 6375989279) (lf 6375989279)) (node (lf 140204578824415) (lf 11945787430) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15637815465) (lf 7600770212876601507868) (lf 15637815465) (lf 15637815465)) (node (lf 12249052440094493409292) (lf 9372081006510169096264) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 84664945688590) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522845) (lf 135255903092846) (lf 3522845) (lf 3522845))) (node (node (lf 16443154611) (lf 9371927859933582409756) (lf 16443154611) (lf 16443154611)) (node (lf 1522266157846519874) (lf 115459526115342) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192058031) (lf 1126035154961088526) (lf 132507192058031) (lf 132507192058031)) (lf 3457353)))) (node (node (node (node (lf 1253521) (lf 3342675) (lf 1253521) (lf 1253521)) (node (lf 1107989974287311026) (lf 6863008537417445982238) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510330785989) (lf 1157532866709061658) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175194289) (lf 11945787414) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 9298059825442386935848) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 97867339972658) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 1098962979258941466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 9372026952319524274228) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056849) (lf 945832893064986636) (lf 1056849) (lf 1056849)) (node (lf 3227907) (lf 1098989367538040870) (lf 3227907) (lf 3227907))) (node (node (lf 130854635831471) (lf 9297933718055750565916) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232104534087) (lf 9150666042126304673878) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 127550328455182) (lf 8255266891) (lf 8255266891)) (node (lf 3522857) (lf 9224281871739832057924) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 1056806) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 1071964470836232214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 837756396606275614) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 115459526115398) (lf 6241869901) (lf 6241869901)) (node (lf 138004481663163) (lf 1107975676205776932) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10773132750418941878306) (lf 7895918115857467949080) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15638077641) (lf 8855401025763917086774) (lf 15638077641) (lf 15638077641)) (node (lf 1712289) (lf 7231925394598193938444) (lf 1712289) (lf 1712289)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303))) (node (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200842) (lf 137449759055994) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980517037) (lf 97861232902158) (lf 16980517037) (lf 16980517037)) (node (lf 3424565) (lf 9076843030437243453514) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112160656195725) (lf 3244399) (lf 112160656195725) (lf 112160656195725)) (node (lf 138001528610995) (lf 9298113863140357341214) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 17248436274) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537923154006) (lf 8560027925209495666714) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102265185861787) (lf 7895909104260166680592) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548473) (lf 9297978763947629002798) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1157559258746617938) (lf 16980353229) (lf 16980353229)) (node (lf 16980598973) (lf 9076599815166644076580) (lf 16980598973) (lf 16980598973))) (node (node (lf 57727112241189) (lf 7896161310237346398232) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 9298140900131284402234) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15369543845) (lf 9076870017950147264524) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 135253487173706) (lf 3424537) (lf 3424537))) (node (node (lf 12483739827) (lf 8855364982673246896156) (lf 12483739827) (lf 12483739827)) (node (lf 16174948559) (lf 1098966829160628236) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 1044946171204288526) (lf 69826572574767) (lf 69826572574767)) (lf 3227973))) (node (node (node (lf 10035389090458612408334) (lf 3277175) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107741) (lf 7822203205952626606120) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 15570108449) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144050661371592886) (lf 134150754304026) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044242358287) (lf 7895981161854204739600) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 9371873826633658515502) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 76970511679500) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099733975230) (lf 14093533222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538124849165) (lf 8855148809891132719132) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 9372026965513663807564) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915977) (lf 1071941381091704846) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 137455463252086) (lf 3522847) (lf 3522847))) (node (node (lf 16443154597) (lf 6862945487022662680606) (lf 16443154597) (lf 16443154597)) (node (lf 14631469267) (lf 141297579147286) (lf 14631469267) (lf 14631469267)) (node (lf 140203773485263) (lf 84667093172246) (lf 140203773485263) (lf 140203773485263)) (lf 3195211)))) (node (node (node (node (lf 1646745) (lf 3490133) (lf 1646745) (lf 1646745)) (node (lf 3825655833) (lf 7896026205547059920926) (lf 3825655833) (lf 3825655833)) (node (lf 16443416787) (lf 1157555956453589018) (lf 16443416787) (lf 16443416787)) (node (lf 16175145137) (lf 14093533206) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777044239291973655) (lf 3539325) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341855) (lf 7896134297435675148328) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1157559256599134258) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979451) (lf 8560235090792355086362) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 5829873772398985314328) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 9150422830154240180278) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1107962482066243596) (lf 1827033) (lf 1827033)) (node (lf 3293443) (lf 107764085456946) (lf 3293443) (lf 3293443))) (node (node (lf 15973466287) (lf 7895990175650529263644) (lf 15973466287) (lf 15973466287)) (node (lf 61028197556239) (lf 9372081014206750490710) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925323) (lf 137447141064718) (lf 1925323) (lf 1925323)) (node (lf 3457325) (lf 9076843027138708570180) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42332338626565) (lf 3195235) (lf 42332338626565) (lf 42332338626565)) (node (lf 16711622809) (lf 7600977379558972555294) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 10805100582) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664330421) (lf 1044946171204288534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859659787) (lf 1144046255204073507) (lf 50029859659787) (lf 50029859659787)) (node (lf 499745) (lf 9371765739143089799212) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 141303216980038) (lf 8389369941) (lf 8389369941)) (node (lf 1135045110511911098) (lf 11006427172) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 99517413531813) (lf 9371657641756916432920) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829174317131) (lf 9371927874227233570870) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925349) (lf 9002812825677532119052) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 137452107808836) (lf 3408145) (lf 3408145))) (node (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 88520081588236) (lf 5436465229) (lf 5436465229)) (node (lf 15369609389) (lf 1107983372787269646) (lf 15369609389) (lf 15369609389)) (node (lf 3359035) (lf 9076897093423981297774) (lf 3359035) (lf 3359035)))) (node (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261234) (lf 9371909846634584522782) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901657) (lf 17248583748) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672231) (lf 882790193923670042) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 119859250970779) (lf 6346391609265000529936) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515697) (lf 7600959373956556062766) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157559260223012968) (lf 6376087639) (lf 6376087639)) (node (lf 69827243729007) (lf 7748542328248197529636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57728185999397) (lf 6198817663272125448220) (lf 57728185999397) (lf 57728185999397)) (node (lf 128656686547147) (lf 9371864833728054919240) (lf 128656686547147) (lf 128656686547147)) (node (lf 135255904026855) (lf 107756703105038) (lf 135255904026855) (lf 135255904026855)) (node (lf 3195163) (lf 134154512400466) (lf 3195163) (lf 3195163))) (node (node (lf 64325524299813) (lf 9371900838335818137628) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 270350) (lf 14027432081) (lf 14027432081)) (node (lf 61030076637231) (lf 1044950569250865166) (lf 61030076637231) (lf 61030076637231)) (lf 3162439))) (node (node (node (lf 936845490254913676) (lf 3424633) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16980091067) (lf 9297942731852075089960) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 15972810785) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440393833) (lf 801725400765317146) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915343) (lf 9297942718657935556624) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868503918762827842) (lf 8855401021365870575662) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967038111) (lf 9395421196) (lf 14967038111) (lf 14967038111)) (node (lf 1056895) (lf 16509747238) (lf 1056895) (lf 1056895))) (node (node (lf 11879686285) (lf 6715371533333206204444) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 9371927887421373104206) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 882795691481792526) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309861) (lf 9002893911361545863218) (lf 3309861) (lf 3309861))) (node (node (lf 31339772796951) (lf 8043537107742221467678) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610195) (lf 2105366) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372026984762366017742) (lf 1098962979258581014) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342667)))) (node (node (node (node (lf 13490266265) (lf 3359067) (lf 13490266265) (lf 13490266265)) (node (lf 8120639541) (lf 7527109338470707314718) (lf 8120639541) (lf 8120639541)) (node (lf 16443416773) (lf 11007172644) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867061) (lf 16509747222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261038684137005078) (lf 3441023) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 17114325179) (lf 7896161319033439420456) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1157536168062566468) (lf 120410684874907) (lf 120410684874907)) (node (lf 13946306041455445884986) (lf 9076870025646728658970) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1319057) (lf 7526974227183351070744) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 9371846809433940754486) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 9395814412) (lf 1810649) (lf 1810649)) (node (lf 3416479) (lf 127555295051826) (lf 3416479) (lf 3416479))) (node (node (lf 3288719377) (lf 6863008536317934354460) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 9372081028500401651824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175161549) (lf 13556596750) (lf 16175161549) (lf 16175161549)) (node (lf 3457327) (lf 1098989367538040902) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42333143932933) (lf 3342691) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638576115739) (lf 8043708244528061857822) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568621101266) (lf 141302814277670) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135043461982617780) (lf 1099005860212703254) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10404368998033204142090) (lf 6346364587667236257808) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 401441) (lf 9298122878036193493036) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 137449758998598) (lf 8389369885) (lf 8389369885)) (node (lf 68727731888189) (lf 130852890460196) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 125356406571173) (lf 7379517368183718068248) (lf 125356406571173) (lf 125356406571173)) (node (lf 58829040082955) (lf 9372080996614564446262) (lf 58829040082955) (lf 58829040082955)) (node (lf 16443580645) (lf 1071933684510670860) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 15972810822) (lf 3522833) (lf 3522833))) (node (node (lf 32439284441139) (lf 9371783744745506291740) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 9396297740) (lf 5436448841) (lf 5436448841)) (node (lf 1080992568731861164) (lf 1098986069003108366) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3408193))) (node (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124077) (lf 9371927861033094037534) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 13556596769) (lf 14564384921) (lf 14564384921)) (node (lf 136905775440055) (lf 1125984577425555482) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478164998020239958042) (lf 7895918111459421437968) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105521) (lf 9298059828740921819182) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157560360539963508) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711701987074490430) (lf 9076743930354720194596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104984289445) (lf 6715326497336932417564) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921925) (lf 9298122893429356281928) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 134148203397134) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391773) (lf 134155988795496) (lf 3391773) (lf 3391773))) (node (node (lf 12416622771) (lf 9371909845535072895004) (lf 12416622771) (lf 12416622771)) (node (lf 12470404365078758056002) (lf 141299189956622) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13503584177088541343790) (lf 1108013059601661966) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3293511))) (node (node (node (lf 14295670941) (lf 3187075) (lf 14295670941) (lf 14295670941)) (node (lf 12684992669) (lf 7896026211044618059816) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 16375881844) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955258445950812216) (lf 7453367395972985421850) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798358) (lf 8043618164838932889616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 9150666020136072118318) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 84671790792716) (lf 778333) (lf 778333)) (node (lf 2105599) (lf 111055641034790) (lf 2105599) (lf 2105599))) (node (node (lf 846773498580074636) (lf 7822176177757792567324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432077) (lf 9372081009808703979598) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579048063144) (lf 1044925280483049486) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227943) (lf 1098976173398474802) (lf 3227943) (lf 3227943))) (node (node (lf 65424633258007) (lf 8043555122140730982430) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 141303216979990) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762097385646) (lf 90164651393046) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539277))))) (node (node (node (node (node (lf 2483134469) (lf 3227987) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322675) (lf 9297942726354516951070) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307530437) (lf 10805788698) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161131920359472) (lf 111055640772630) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313417880) (lf 3342715) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341791) (lf 7600959370658021179432) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 16778215457) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 9224254827052323602458) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 999903581619609754) (lf 9150512881256066826256) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358554316997) (lf 9371765743541136310324) (lf 125358554316997) (lf 125358554316997)) (node (lf 761937) (lf 882782497342275596) (lf 761937) (lf 761937)) (node (lf 3187075) (lf 137447141326886) (lf 3187075) (lf 3187075))) (node (node (lf 61026049777679) (lf 6862963500321660567580) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 4697931790) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1098986069003124804) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1812062219) (lf 3408225) (lf 1812062219) (lf 1812062219)) (node (lf 12416639145) (lf 8855274911780210950174) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470535) (lf 1157559255659610148) (lf 52232641470535) (lf 52232641470535)) (node (lf 1675405039931916340) (lf 909834881834975254) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1777817) (lf 711654505380560924) (lf 1777817) (lf 1777817)) (node (lf 17114325151) (lf 9298122875837170237480) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 1157562556342026308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067163835) (lf 882795691481808932) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 29140078370853) (lf 7379409281792660979736) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 7896161326730020814902) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 134149814779916) (lf 2105561) (lf 2105561)) (node (lf 3383707) (lf 13153910852) (lf 3383707) (lf 3383707))) (node (node (lf 7583703081) (lf 8043600157037493141532) (lf 7583703081) (lf 7583703081)) (node (lf 1071978771065200842) (lf 141302814277665) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980517093) (lf 16509747214) (lf 16980517093) (lf 16980517093)) (node (lf 3309875) (lf 1108019656671526982) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393267) (lf 7896161313535881281566) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901719) (lf 11945787425) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511223) (lf 7231862351899992031258) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194837147) (lf 6198808649475800924176) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 7822239238048180518958) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1157555959674814538) (lf 14832804045) (lf 14832804045)) (node (lf 14020102025498824769596) (lf 7748434241857140441124) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1384489) (lf 7896125281440327368728) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918146) (lf 8043735281518988918842) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876133) (lf 8560199054298754662412) (lf 1876133) (lf 1876133)) (node (lf 3326231) (lf 127556905664586) (lf 3326231) (lf 3326231))) (node (node (lf 102816619602099) (lf 9371864809538799108124) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1157540562351046668) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574827) (lf 135247849635854) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 9961593105864873598986) (lf 3309941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 14094180434) (lf 16711884953) (lf 16711884953)) (node (lf 135805189939383) (lf 115459056353306) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 7895963147455695224848) (lf 14832345229) (lf 14832345229)) (node (lf 614467) (lf 8855364992568851546158) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 76968364195852) (lf 8523603999) (lf 8523603999)) (node (lf 140204578824383) (lf 13153894438) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044936280432255140) (lf 7822131141761518780444) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724082885) (lf 9371873843126332932172) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 10334978062) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359007) (lf 137454926381166) (lf 3359007) (lf 3359007))) (node (node (lf 12416622757) (lf 9372026939125384740892) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 141302814277646) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203907735759) (lf 10334978070) (lf 140203907735759) (lf 140203907735759)) (lf 3490121)))) (node (node (node (node (lf 1384593) (lf 3375445) (lf 1384593) (lf 1384593)) (node (lf 135252682408119) (lf 7379517371482252951582) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832804051) (lf 88521021374490) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074449) (lf 13153894422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 97865192489010) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 1107970178647900186) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270367) (lf 9372026932528314974224) (lf 270367) (lf 270367)) (node (lf 1468216364308684866) (lf 9372062981116543303732) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 663585) (lf 1044912086343532556) (lf 663585) (lf 663585)) (node (lf 3252619) (lf 1107996566926999590) (lf 3252619) (lf 3252619))) (node (node (lf 15973351599) (lf 6862972507520915324956) (lf 15973351599) (lf 15973351599)) (node (lf 61028197556295) (lf 9298239994716249522262) (lf 61028197556295) (lf 61028197556295)) (node (lf 1630370142700265546) (lf 130849265991694) (lf 1630370142700265546) (lf 1630370142700265546)) (node (lf 3375405) (lf 9224317900536851087428) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42334217674763) (lf 3514795) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416622745) (lf 7896107270340352737310) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 2105382) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641205941) (lf 1098986069003108374) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50029859676187) (lf 963865983540813870) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 9372062974519473537064) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 127552006717510) (lf 8389369947) (lf 8389369947)) (node (lf 1144052860663447770) (lf 1125990074983694372) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10773096719422698307588) (lf 8043492068447412797464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874766045380) (lf 9150548930943806783542) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9445732885817342951584) (lf 801717704183922700) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260687) (lf 130855037943876) (lf 3260687) (lf 3260687))) (node (node (lf 16174686383) (lf 7379535384781250838556) (lf 16174686383) (lf 16174686383)) (node (lf 130856783577295) (lf 141296639524876) (lf 130856783577295) (lf 130856783577295)) (node (lf 16174915757) (lf 909824986230177806) (lf 16174915757) (lf 16174915757)) (node (lf 3359031) (lf 9076870052035007725642) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112161729937549) (lf 3285391) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001528610971) (lf 8043744273325080887326) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 13153894433) (lf 5973385241) (lf 5973385241)) (node (lf 1684415537923153974) (lf 9002749782979330211866) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119857371906203) (lf 8043483056850111528976) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548465) (lf 9371765740242601426990) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1108000967859552338) (lf 14832738461) (lf 14832738461)) (node (lf 16980549853) (lf 882795691616272420) (lf 16980549853) (lf 16980549853))) (node (node (lf 57727649128487) (lf 9298122867041077215256) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 9371927876426256826426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 2550317070) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 137452510462026) (lf 3473689) (lf 3473689))) (node (node (lf 1482805) (lf 9298086840443081441308) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1157559254048997388) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 1071967769371164686) (lf 62129856700463) (lf 62129856700463)) (lf 3260741))) (node (node (node (lf 10035389090458612408332) (lf 3309943) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12685107381) (lf 7895990182247599030312) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 15570575464) (lf 67626206978075) (lf 67626206978075)) (node (lf 1117028512710705334) (lf 135250265948186) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 34636696870935) (lf 7527055287578597376016) (lf 34636696870935) (lf 34636696870935)) (node (lf 42336097181701) (lf 7896161322331974303790) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070879) (lf 909804095508955148) (lf 14967070879) (lf 14967070879)) (node (lf 9445881521099197104318) (lf 15570108454) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351112876781576204) (lf 9150296715071022415900) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 13758980293) (lf 9372062994310682837068) (lf 13758980293) (lf 13758980293)) (node (lf 136904835915945) (lf 1098962979258581006) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178789) (lf 882803388197666866) (lf 3178789) (lf 3178789))) (node (node (lf 9002857885867424759972) (lf 7600815249972386922526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14631485651) (lf 17247289366) (lf 14631485651) (lf 14631485651)) (node (lf 140203773452495) (lf 945840589646282774) (lf 140203773452495) (lf 140203773452495)) (lf 3244363)))) (node (node (node (node (lf 1646761) (lf 3359063) (lf 1646761) (lf 1646761)) (node (lf 8120639543) (lf 8043600158137004769310) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 1157559254988521498) (lf 14564368581) (lf 14564368581)) (node (lf 9445818464106941382832) (lf 15570108438) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1252047979033067543) (lf 3359103) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325111) (lf 8855364989270316662824) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 1157560356110778418) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727731871803) (lf 9224317877447106904090) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 6346382606463792283672) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 9371783759039157452854) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 1125976880844161036) (lf 1827025) (lf 1827025)) (node (lf 3318163) (lf 11945951282) (lf 3318163) (lf 3318163))) (node (node (lf 1450033) (lf 8043564128240474112028) (lf 1450033) (lf 1450033)) (node (lf 61029271330887) (lf 9372026973210245202010) (lf 61029271330887) (lf 61029271330887)) (node (lf 16846282987) (lf 11945787406) (lf 16846282987) (lf 16846282987)) (node (lf 3506477) (lf 9003083072441500418116) (lf 3506477) (lf 3506477)))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 7896125284738862252062) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 17247551526) (lf 135804653068499) (lf 135804653068499)) (node (lf 134705544077493) (lf 1044950569250865174) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50031738740763) (lf 1144046255204073539) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056829) (lf 8043618180232095678508) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 141303619682374) (lf 6241820701) (lf 6241820701)) (node (lf 1144052309766652090) (lf 111061680865316) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 125906229502117) (lf 7527046284777389129752) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435877294091) (lf 9298239977124063477814) (lf 43435877294091) (lf 43435877294091)) (node (lf 1925351) (lf 882782497476739084) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 13556596806) (lf 3440913) (lf 3440913))) (node (node (lf 16174686377) (lf 8855274910680699322396) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 76974471299084) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 107756837699598) (lf 16980222125) (lf 16980222125)) (node (lf 3473723) (lf 9224480056511715786868) (lf 3473723) (lf 3473723)))) (node (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227824150620029082) (lf 8855419026968287068190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 573473) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672215) (lf 84667093270554) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 6862900443329807499280) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 7896107279136445759534) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1157560359734657128) (lf 6376087631) (lf 6376087631)) (node (lf 69826975227999) (lf 8560199067492894195748) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10920940896786848227366) (lf 6346391615862070296604) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128657491853515) (lf 8855365006862502707272) (lf 128657491853515) (lf 128657491853515)) (node (lf 1908841) (lf 4697800718) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 135254024044626) (lf 3244315) (lf 3244315))) (node (node (lf 11363716799950966136882) (lf 8043744272225569259548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 1318926) (lf 16174948553) (lf 16174948553)) (node (lf 69826438094895) (lf 1071972167417741326) (lf 69826438094895) (lf 69826438094895)) (lf 3211591))) (node (node (node (lf 12147990681) (lf 3449251) (lf 12147990681) (lf 12147990681)) (node (lf 12685058221) (lf 9371729708147047514152) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 15973228654) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393817) (lf 8560090975604278968346) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52231030431771) (lf 7896026197850478526480) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953832472922519257092) (lf 9150548926545760272430) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587343) (lf 76970511745036) (lf 17114587343) (lf 17114587343)) (node (lf 1056893) (lf 16778215462) (lf 1056893) (lf 1056893))) (node (node (lf 12684992677) (lf 6862945485923151052828) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 9298239990318203011150) (lf 13758980237) (lf 13758980237)) (node (lf 132506789159081) (lf 90164651393038) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326245) (lf 909824986230341682) (lf 3326245) (lf 3326245))) (node (node (lf 34638307680295) (lf 9297915704756752678942) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 141299189956630) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 1125984577425457174) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3391821)))) (node (node (node (node (lf 109962438312080) (lf 3391835) (lf 109962438312080) (lf 109962438312080)) (node (lf 3825541145) (lf 7600896314765679738910) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 11006910500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 16778215446) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774806) (lf 3473791) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 8855392010868080934952) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 1157552660737228868) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946306041455445753914) (lf 9224443978236673507354) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 303139) (lf 7895909108658213191704) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 9371864823832450269238) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810641) (lf 111060070252556) (lf 1810641) (lf 1810641)) (node (lf 3449251) (lf 130853829984306) (lf 3449251) (lf 3449251))) (node (node (lf 7583703087) (lf 7379517370382741323804) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 9372081032898448162936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175161517) (lf 14093533198) (lf 16175161517) (lf 16175161517)) (node (lf 3162419) (lf 1107996566926999622) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624193450011) (lf 8855364983772758523934) (lf 67624193450011) (lf 67624193450011)) (node (lf 135254830153943) (lf 141303216980006) (lf 135254830153943) (lf 135254830153943)) (node (lf 1117027413064843444) (lf 1108013059601661974) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 85232590957989897477251082) (lf 6715299469142098378768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1056817) (lf 9372026947921477763116) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 141304022384710) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227619420) (lf 134151425392676) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 30239724216359) (lf 7600878297068635340824) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 8043681238323460374586) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241477) (lf 1098955282677547020) (lf 15638241477) (lf 15638241477)) (node (lf 3211543) (lf 16375513158) (lf 3211543) (lf 3211543))) (node (node (lf 11289668611578937106466) (lf 7896107269240841109532) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965261) (lf 17248124940) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063197843628) (lf 111055641034766) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3440961))) (node (node (node (lf 43433863536651) (lf 3506545) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094124061) (lf 9298239963929923944478) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 13557309514) (lf 14564368585) (lf 14564368585)) (node (lf 136905775308983) (lf 97866870046746) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280076) (lf 8043492064049366286352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 9371846805035894243374) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1157562559563251828) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889967) (lf 9224317882944665042980) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12416524453) (lf 6862900449926877265948) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 9298239987019668127816) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 135247849242638) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440925) (lf 135255500439656) (lf 3440925) (lf 3440925))) (node (node (lf 12685058227) (lf 8855419025868775440412) (lf 12685058227) (lf 12685058227)) (node (lf 12470404365078758056002) (lf 10805100558) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13503584176538449985582) (lf 1099009158747635726) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342663))) (node (node (node (lf 12080873624) (lf 3195259) (lf 12080873624) (lf 12080873624)) (node (lf 16980091053) (lf 9297978760649094119464) (lf 16980091053) (lf 16980091053)) (node (lf 104575551798932480008470554) (lf 16375619700) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445145505848) (lf 7748515301152875118618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 9298059812248247402512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026937276964864197) (lf 9298239972726016966702) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778329) (lf 738667307253137420) (lf 778329) (lf 778329)) (node (lf 2105597) (lf 115454224416806) (lf 2105597) (lf 2105597))) (node (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 8855401042256591503444) (lf 14832738501) (lf 14832738501)) (node (lf 8855486620552901755048) (lf 1071946878649925646) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260711) (lf 1107983372787433522) (lf 3260711) (lf 3260711))) (node (node (lf 65425170161703) (lf 6862972508620426952734) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731908) (lf 141303619682326) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9372022478413690945710) (lf 909817289648668694) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359055))))) (node (node (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 104465954169010) (lf 6862999530218191224862) (lf 104465954169010) (lf 104465954169010)) (node (lf 134704738771155) (lf 17248239642) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194345) (lf 115454224154646) (lf 16175194345) (lf 16175194345))) (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 7896107275837910876200) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 16778535034) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238745) (lf 1044919782925189146) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999903581619609754) (lf 9298086833846011674640) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 47834058006599) (lf 8043618184630142189620) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 76970511876108) (lf 729169) (lf 729169)) (node (lf 3195139) (lf 1044946171204288550) (lf 3195139) (lf 3195139))) (node (node (lf 11142328850567662002190) (lf 7600833263271384809500) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 44535523139655) (lf 9372081013107238862932) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255299691) (lf 111055640772622) (lf 8255299691) (lf 8255299691)) (node (lf 3457321) (lf 7748542345840383574084) (lf 3457321) (lf 3457321)))) (node (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 12416639129) (lf 9150422816960100646942) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 311329) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407238955171892) (lf 945863679390810134) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1269787) (lf 711654507528044572) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 9371909852132142661672) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 111061479538758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067032763) (lf 90164651409444) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 24741763391493) (lf 7600770210677578252312) (lf 24741763391493) (lf 24741763391493)) (node (lf 14564270277) (lf 9298113876334496874550) (lf 14564270277) (lf 14564270277)) (node (lf 1777825) (lf 135249326424076) (lf 1777825) (lf 1777825)) (node (lf 3178765) (lf 111063828348996) (lf 3178765) (lf 3178765))) (node (node (lf 7583703057) (lf 8855256896282189807644) (lf 7583703057) (lf 7583703057)) (node (lf 122059751022794) (lf 141303619682337) (lf 122059751022794) (lf 122059751022794)) (node (lf 16175112365) (lf 16778215438) (lf 16175112365) (lf 16175112365)) (node (lf 3326259) (lf 1126034055449444422) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001394393243) (lf 8043735266125826129950) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 11946696754) (lf 5973401625) (lf 5973401625)) (node (lf 66528440148023) (lf 7453223280784909303834) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 6862891436130552741904) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1157559258209747018) (lf 16980353237) (lf 16980353237)) (node (lf 16980599029) (lf 8560090981101837107236) (lf 16980599029) (lf 16980599029))) (node (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 8855419042361449857082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547845) (lf 9002920912068589207564) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 130855440597066) (lf 3375385) (lf 3375385))) (node (node (lf 12215287987) (lf 7896134290838605381660) (lf 12215287987) (lf 12215287987)) (node (lf 14027448525) (lf 1157555955514064908) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929871) (lf 137447141326862) (lf 62129856929871) (lf 62129856929871)) (lf 3178821))) (node (node (node (lf 1187857) (lf 3211639) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 7379481348182792060968) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 14093918290) (lf 1794139) (lf 1794139)) (node (lf 1144050661371723990) (lf 127553684439066) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 8117414157133615939724) (lf 9297915697060171284496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 9150512897748741242926) (lf 680003) (lf 680003)) (node (lf 14967070935) (lf 9395355660) (lf 14967070935) (lf 14967070935)) (node (lf 140204578693311) (lf 573478) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 9371900864724097204300) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803303) (lf 84667093172238) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 135256305746036) (lf 3440927) (lf 3440927))) (node (node (lf 16443187381) (lf 9372062967922403770396) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 141303619682318) (lf 119861130461395) (lf 119861130461395)) (node (lf 140203907735727) (lf 801725399422943254) (lf 140203907735727) (lf 140203907735727)) (lf 3539273)))) (node (node (node (node (lf 1646737) (lf 3391829) (lf 1646737) (lf 1646737)) (node (lf 3825655861) (lf 7600878300367170224158) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 909815645750247450) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 573462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1252030385236410391) (lf 3473789) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 9371864816135868874792) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 945853789087875122) (lf 138003676356819) (lf 138003676356819)) (node (lf 2056315) (lf 1125984577425817626) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 9372062961325334003728) (lf 270365) (lf 270365)) (node (lf 1468220762355195970) (lf 7896044233139708969014) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 1071933684510408716) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260675) (lf 1108000964973576230) (lf 3260675) (lf 3260675))) (node (node (lf 130854635831471) (lf 7600842270470639566876) (lf 130854635831471) (lf 130854635831471)) (node (lf 43435743043599) (lf 9372026971011221946454) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958123) (lf 134148203528206) (lf 1958123) (lf 1958123)) (node (lf 3391789) (lf 8781695121958818873412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 15944059559941) (lf 3539297) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622837) (lf 8043681222930297585694) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 141299189956646) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641074869) (lf 1107993268392067094) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 1144014369366392867) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 9372080988917983051816) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 141302814277702) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663447738) (lf 97867541135396) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10773132748219717271556) (lf 9150296712871999160344) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 194620672196642) (lf 7453286323483111211020) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293455) (lf 134153572876356) (lf 3293455) (lf 3293455))) (node (node (lf 11879686313) (lf 7527109337371195686940) (lf 11879686313) (lf 11879686313)) (node (lf 130856783569098) (lf 738678858970333196) (lf 130856783569098) (lf 130856783569098)) (node (lf 16980418765) (lf 1044932977064558606) (lf 16980418765) (lf 16980418765)) (node (lf 3424567) (lf 9224471042715391262824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112161730035853) (lf 3309935) (lf 112161730035853) (lf 112161730035853)) (node (lf 138001260109979) (lf 8855401012569777553438) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901705) (lf 13154656324) (lf 8120901705) (lf 8120901705)) (node (lf 1684412239320891446) (lf 9224110711864247484442) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983952629915) (lf 8855139796094808195088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 7600896323561772761134) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1126015366369067090) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 7453367401470543560740) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999399) (lf 9372026936926361485336) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 9372026955618059157562) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 180238) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 127557442535506) (lf 3490073) (lf 3490073))) (node (node (lf 33538661834789) (lf 7896161312436369653788) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 1107974028415385612) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 1098989367538040846) (lf 69826438324303) (lf 69826438324303)) (lf 3293509))) (node (node (node (lf 11879456909) (lf 3342711) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 8855220874082240544808) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 15570313320) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144050110474928310) (lf 137449289236506) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 52228882915351) (lf 7600842263873569800208) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734143692805) (lf 9298113871936450363438) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967038159) (lf 1107962482066046988) (lf 14967038159) (lf 14967038159)) (node (lf 9445881518900173848766) (lf 15972810790) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11068316686594672459788) (lf 9297870667660967264284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 90162503909390) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 8560172053591711318066) (lf 3195173) (lf 3195173))) (node (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 270358) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 1044919782924828694) (lf 140203773452463) (lf 140203773452463)) (lf 3260747)))) (node (node (node (node (lf 13490135185) (lf 3424599) (lf 13490135185) (lf 13490135185)) (node (lf 3825639465) (lf 9297978755151535980574) (lf 3825639465) (lf 3825639465)) (node (lf 16443449557) (lf 1157562553523453978) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 15972810774) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033116695) (lf 3383707) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 9298086847040151207976) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 1157562555134066738) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243499579) (lf 9003056027753991962650) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 6715317487938654404632) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 7896107283534492270646) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 97865930522636) (lf 2105567) (lf 2105567)) (node (lf 3326211) (lf 111062620389426) (lf 3326211) (lf 3326211))) (node (node (lf 3288719405) (lf 9297942725255005323292) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 9372063002007264231514) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943819) (lf 13153894414) (lf 16040943819) (lf 16040943819)) (node (lf 3522861) (lf 9076870048736472842308) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42333143965709) (lf 3260771) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487963) (lf 8043699237328807100446) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568621101266) (lf 115459526115366) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135043461982748884) (lf 1108000964973576214) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50031738707979) (lf 5756068777307456864272) (lf 50031738707979) (lf 50031738707979)) (node (lf 466993) (lf 7600977387255553949740) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 135250735710278) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 115459727441956) (lf 2072701) (lf 2072701))) (node (node (lf 125355869667493) (lf 7895981166252251250712) (lf 125355869667493) (lf 125355869667493)) (node (lf 58829979623499) (lf 9372026953419035902006) (lf 58829979623499) (lf 58829979623499)) (node (lf 15705358564) (lf 909804095509413900) (lf 15705358564) (lf 15705358564)) (node (lf 3457297) (lf 14093533254) (lf 3457297) (lf 3457297))) (node (node (lf 16174686353) (lf 9150422815860589019164) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 9395511308) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063198040268) (lf 909834881834975246) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3350935))) (node (node (node (lf 43433863553039) (lf 3441009) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065261210) (lf 9150566932148176764958) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 1318982) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672183) (lf 1044919782924927002) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 7526983229984559317008) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 8855337970971087274030) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1157562558757945448) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634616894) (lf 9076707901557701165092) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10920940896786848227364) (lf 6420178592157042720796) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128657491869899) (lf 9298086864632337252424) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642313) (lf 127550328324110) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277083) (lf 137453047332946) (lf 3277083) (lf 3277083))) (node (node (lf 11363716799950966136868) (lf 8855401011470265925660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1056782) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541573198) (lf 1071984262045827086) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3227975))) (node (node (node (lf 14295474329) (lf 3506553) (lf 14295474329) (lf 14295474329)) (node (lf 12685058205) (lf 7379517376979811090472) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 17248927854) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393785) (lf 9076599809669085937690) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696838159) (lf 9297978747454954586128) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953868501719538221060) (lf 9298122879135705120814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14966972575) (lf 909804095509020684) (lf 14966972575) (lf 14966972575)) (node (lf 1056889) (lf 882803388063301670) (lf 1056889) (lf 1056889))) (node (node (lf 11611185293) (lf 7379454319987958022172) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 9372026966613175435342) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 909817289648668686) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 1044932977064722482) (lf 3162407) (lf 3162407))) (node (node (lf 30239992635415) (lf 6862963501421172195358) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 141300800765974) (lf 64327672045651) (lf 64327672045651)) (node (lf 8855513644349823500462) (lf 11006148630) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457357)))) (node (node (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 17248321572) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 97861232902166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774806) (lf 3506559) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 9298113868637915480104) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 1157555959272161348) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946297033705294348346) (lf 9224470999834437779482) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 319523) (lf 8043483061248158040088) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 7822347328837284118582) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105565) (lf 115458116829196) (lf 2105565) (lf 2105565)) (node (lf 3482023) (lf 134152364916786) (lf 3482023) (lf 3482023))) (node (node (lf 3288702993) (lf 7600878299267658596380) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 88520082333708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980467917) (lf 15570108430) (lf 16980467917) (lf 16980467917)) (node (lf 3195187) (lf 1099005860212703302) (lf 3195187) (lf 3195187)))) (node (node (node (lf 81000834017453136196747268) (lf 3211625) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 67623924949019) (lf 9150512888952648220702) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 141303619682342) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 1108019656671526934) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10404369013426366930954) (lf 7526956208386795044880) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 96718788214909369626001440) (lf 9372062976718496792620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1157540566511796298) (lf 14832853197) (lf 14832853197)) (node (lf 14020102025499227619388) (lf 135250937036836) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1324083581899038754) (lf 9297978751853001097240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 50033081278475) (lf 8043699252721969889338) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241445) (lf 1107962482066505740) (lf 15638241445) (lf 15638241445)) (node (lf 3227927) (lf 16509747270) (lf 3227927) (lf 3227927))) (node (node (lf 1378131176279400482) (lf 9371846795140289593372) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 801729253753634828) (lf 5436448785) (lf 5436448785)) (node (lf 1135035764260307116) (lf 115454224416782) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3473729))) (node (node (node (lf 43433863667727) (lf 3539313) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 9372026940224896368670) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 13557047370) (lf 16711885013) (lf 16711885013)) (node (lf 140204310323415) (lf 107762474844186) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020239958028) (lf 9297870661063897497616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 7600977388355065577518) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1126035157578367094) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889951) (lf 9003056033251550101540) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128105521160357) (lf 7379409283991684235292) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 9372026963314640552008) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098120) (lf 137447140933646) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473693) (lf 137454523727976) (lf 3473693) (lf 3473693))) (node (node (lf 12148170917) (lf 9150566931048665137180) (lf 12148170917) (lf 12148170917)) (node (lf 1522263958689046594) (lf 8657616910) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140203907735783) (lf 1108016358136594446) (lf 140203907735783) (lf 140203907735783)) (lf 3408201))) (node (node (node (lf 14228357272) (lf 3219847) (lf 14228357272) (lf 14228357272)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 17248977012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 8560172040397571784730) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550765582) (lf 7600977371862391160848) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561924391109) (lf 9372026949020989390894) (lf 116561924391109) (lf 116561924391109)) (node (lf 778321) (lf 90169349013516) (lf 778321) (lf 778321)) (node (lf 2105593) (lf 130849266253862) (lf 2105593) (lf 2105593))) (node (node (lf 26941189316623) (lf 8043537106642709839900) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 9298122900026426048596) (lf 13758931085) (lf 13758931085)) (node (lf 9150634525732254580904) (lf 1098968476816801806) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309863) (lf 8781560004074392862770) (lf 3309863) (lf 3309863))) (node (node (lf 65424633159703) (lf 7600842271570151194654) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 141303753916438) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1974385) (lf 945846087204503574) (lf 1974385) (lf 1974385)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p33955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec13580a7218b036c559c75b0e361d24050416f8a6600ac37d86ff16721c0459b86fd1676048c0bb8ab302760684134816f0f261c7c3af8c7f0c322ca403c807b128226ac08884bb01bd30966508c2500120bd43e3c52f0f8e21ec41850c38df61bfc59c86fd16761c04294851f05b60b440bd85b90b8214d42c9857907060bec31b8b290bf7186463f45f98bf614d42fc50c18df61c0459b85290a2e0b6c16485c3031e0eac56685cd164542fe12781caa17b0b940138348a1771c0437e858f0b6d42e61f188078006201c426870ea16f15442f950b5849e032a859d00902850f8637e86fb0d5a12741f047818f0240ae815830ea1631bec27a852ca15f15cc34650ad895e134c849498ba15a097c12d898aa15b261413489b8842b111437b82150512191c15f867d215742543de5093a126037a854c2c90a2e041a846c50f211a100a853c50f0dae225441150a588360202851c543060542861f484a2a13f152c09c509b8a7e04e284bc3c909d2426c84b852d069e117622e8304a13b0bec2628382a13712f425f8304a1330d3c1d347bb8f760afa84bc3c9074d421e84382be9ffb1c8c417473d9ffa1cf284ac71d10e5424e287875b11162092532ca7f05222992847c4a9211d1e3e445878ea11f134c8475091822e133402380e6a11f11041ec850f07fa4236412908b9116203a415c7211056143a844c513074d1fe641687f8a10f1ee444ac897112942163a98edd90fe1cf276ccedd08ee3b623d4c88b0f51420e231868a8eab21a43aa50818a7a0c0a83fc5910b7d41f620d81eca0f715dc34650799262186c49750778b2216ea83ac1af04ea04cc0bd507390ea1eaa838c13320df09d40f6506d8a7214da080c115020141ae6148c2d05bd41a614a8250a0cf077c0e4506583be01f2831c11505320402830c7ed1009417e032905da0aa1f5a825c26b2095416e2a88536a0b3019482bc77b20ab21a4395505383be071a828c6dd0aa219ba3d9c8970f65413e2cb8356a09b165429b46db8de61b6a825c6f509760afc06f87bb11161d6a824c2bf10b2216c3df504788220faa822c8691101206e287881b112e208a40ac8971029410e4299041912e1ff238ac8090c4e1c54432503f83d604ea81ed009027d20ce419852ea0771df43a0c84d0e812e2e0c28bd887c31c0437d82db05920f842ca8b8b031217d281cd02106191f6e41087da8e171c2c0014b8b980e0f842ca86fb05920b6c3808b8b031217e281acfcf0ea92e2e1f085950dfa1bec35684670a62153462c82e31716147c28b84a318e20e146308029206a1fac38487d5061a0c4418c841f18a640de20883e8a06b1c0437e834706b216da5c5cc5905c60f842a685510b2a1bf437d86ad08ce047c2928517093210dc81a90371906109c1f188030e121de43ea813f061e31c438086ff171540de38086fb02fa17e41c2901f190540d61f085950dfa1bec356849918d11c6638c87d0a067000c389c7150e2540c67ed830ca05f1c643c0502d8f020c44815c7190fb940a638482e30faa0c42813c2e720391ca643f87289fef047c7fb8142a04b0b8c08f87010dfe15e42bd8313028a0c34811c13f20431f6c410877ea03f0b9c80f4b8b8ab615745c5501f884e407618883e320371f5443f88028fdb21a43f643e18dfa1bec2c883e10d59405e17c8ff38f8e1c14381c7030005307e0048130977b0014098470d823e3fca1f0c70d202e2ef41f08c76906f1c643ba43e198d2147c2928541083a151416482db0316119c37d82d70a72059463f8c53183e0fe41f08aa10ba229aa1f0c2e7023e14bc41b8711100e0f8463f83f918a52ef65de90198b2214da80bcbbd200f16442a18536977b1c345de8c68a00b1c0437e9006977b164437e90050a62147c28b870d09461bfc7e98bbca02b0b9c1f04bbd98fe119c17385310e021bf42db837506b20db46298bbd07f2001c1f082f920273f644004fd180063f440984fff823e3ffa808c82110114036806852ea01f14bc1f0900d906e402e4268806a01314bc3bc887f1065401e1b685b6a00b164437e86fb05a20b2412886aea0070b9c1f181c32003202441087a49fff06140a1470d8b2212643864ffd90fe1e7a7fdc14b02813fe608f81f91fcb14bc7f281c29fef1de4384879f03853fd67e1879e837f06fc3cf87090ef205025ffc1f717fd3fce0fc81c29fe320dc2974fef8f3a3fb643d876c9fd73fa47f2852e9fd307440e0472790f61c9a7f3c6ff0dfa104c31b4fe5906e3f7e42687a29f9f21a4385470d98ee3f7c29887010dfa16dc386858918c11c361ac84670e192c063248b008e1b3f9438688351f9e31827f2c7ed180e3184172802906953f8e37f86fd03c218e27eecfdd06993f7e29b8fdf18ed1fc641087f09fc33f741a54fdf85b614a4292851705ae150c2a2853902ca0e941968c6118a6307c6388c59071a0c645424fdd9f921fb27edcfcb0fd53f6643d87c69faf0b942974fd58dfe1bf47e9c1e30c713f463b6887b0e053f3e172811f0a5d3f364198fcb90fe1f52609cc13198a11dc6644fc98e1a3f1e41a852e95831bfc37e8ac115ce186c5744fc590d220d27e1c87f0ef13f0617182e519513efe08f8c2c983f31c40a58c1e9f7b047c0a14fbb8dfe1bf437d866b0cce071429886389f7304840de4fb7824206fa1eec2e707b9) (ReplayFast.packedGroup 6 0x43413583bb21592c1638086ff0dfa14a42928015065a2b862bd8ab38a6a16da33ac00d009614ec37f86fd0cea01ec31c47df88361f7a547c2d705a241f24a3c3290601240e17c8775025d22c60fb816e90631c8c39d430986121eae7e6852e8b83152481f4135906214ba06ec6ff0df62db43808b6b0dfa16f406e85c1026a15042db853520ea15ec8648a8e826b037437e87010b7a0b6c16888b102f61bec37f8b6d0dfa2dbc30c8b670b82037438085bd16d604cc09a8a8f0b6e15643d58c709163170406e86fd0e0216f437d86ff16da2dac2c18133026a2a3c2db85590a6a15ec66945c18dfa1bec37f8b6d16de2c244e28c168b071bf438085830b79037638086fb0dfe2db45b5802b0b8222c406e8b09043627146698ba70aae15645a98a8f0032006c4818947034e0f142298704938b1bfc37e85410c71037601586fd0e02170437d86ff156615042db85910b2618dc06e807b13892ace01587010b8222c437d86ff16da2dac66985570ab22d4c00a8a8e8b831bfc37d8b6d0dfa2dbc30d86190b822c2253fc75b11161d22458c6fd0e0216f401586fb16d61bc4294851705b60b242aa85390b6e42ec2c8859301ba271402089030226069c1e2860510ba1c8439c8069031e0eac570805716c9037637d86fd16de1bc428f851705a20b2408784bb04d61b1444887210ec203740538257094e2d040578b6890fb1c7c42c45c196ce01ec03c89c5128e043c25d826b01be114c1108ab28b7b170429985bc8b070b6c168817a8b03160c29885808fc7216c3f1478b8e461e2a33ac6ff0dfa19d23efc54706091c1603686778e6a1c743a580a08ceb14ec31b431f9fb21f4a0b7c6fb0dfe2ce437e8b3b0de20b5c16882c9218205bc29885450a7215043348ba519aa334c33b86190c3619d45948b0500f607b403c89ab0396250425d826b01421d2438d875b1112036c36180a70d1e095a0b7c16f0df61bfc59c87010dfa149428f85b70e0a0c7c225844f08a62ca458d894105f6107403c8638863f1c1438086fd02de16dc86086fb0dfe2ce459d86f10a4a147c28b887d0c2e186430d8b29160a107403c807b05d20db417d894113562c6c08884bb04d60c7c38d875b1112036c36180a709462ccc23c847b197d0c7e37d8701166e0f0437f8b390442044437885250a2e1d243ef8871013a0c7c33e842f0c8210ec598487da1821bec37f8b390e022cdc37e8b3b0de221f44d584bb04d61f3c36282b7043e08844448a7f12821c6c42a86050782006c58d487da1821bec37f8b390de221f433f887110ee1c6c39088890e9e22c44a08ba38222028247cc1a7078a1812458c6fd0df62cec378807700ea2ca458284b3115f0994362487d8442086c4a0807516091f3e13584bb0cfe1b143c3c8710e13222c44447058df61bfc59c870914fe087c1eb86fd21822cec37887cf0e0a21f437d8701166e069437f8b39043e430437881570f0a1e1c38e871f10ae1d34302850d07820f140508b1b11f2005c4a0487d8de21bf437d8b3b0dfe2ce486083d70e1229fc10f87cf0e0a1c0459b81a50a0e181442b871d0f0a055a439c71f0f0e055a3e7c619089612cc33f876d87fe422c43847058e121c0437e816f0b6e0d642dc816721821bec45786ff16722cec4588b290e0a104c2088cd3193a186c00487cf05f11c1637d8b2902461bfc59c8a7f043e0d6445786fd167622c4380857b0a9e15342c1831305f61c140e6861b0c7230fc66c83e119ba161c61247058df62ca445786ff16721bf459d88b1160a21cc6188c9f19462e8c7f3807900f60f8465089411356329433a80a1097609ac2c387490a5e1c6c418875b0e0a037c3b68bbc90e70bcc00487cf8fa220dc09847099fce1c223bac7730e3320843e747098df61bfc59c80151636113c38081450dfa05bc2db83590b72059c86088af167622c416b8873160a41c40998537039608d438486191652104403c807b128226ac43e8c23193a04ac00487750e320be243ec6fd0df62cec13584bb0dfe2ce4110811102de1c042dc813301421d2438d875b01be00ac861470999a6153c2a68c3f19b633641f08cdd0282161c3bc877d0e121c4443e886b0d421944566c467083e0fb2439c6fb0dfe2ce458d844f0e022cdc1e086fd21822cec37882db0592186c10d8cd30cfe15e42a68873187e336438e88570c0a06040c58acca18f0bec19650c18df61c0459b86ff1672155c58d8559002a29fa84ec87511192c763918750962b04cc0b247ab8b2614d429987010dfe1bf4294857b0af204cc84e85c082df14cc37d86ff16721bf459d86f1162a048c0b78b050276186c132821b0b46075c58e87ab096e1c7444686c482df2c54860816f0b2614d429986fb0dfe2ce43808b370dfa2cec2948c7f0c322ca4863909d0b8204cc53f857b2193156463850c78df61bfc59c8701166e2c6c2bc855718e1430629986ff0dfa07ac31c4b158a661bec37f8b390dfa2cec58a8b050c72305e30d8c7e962b164c2c785330dfe1bf458a8637218e430466c4b158b22164c37e86fb1676147c28b82d1059201e403d89411356432412b84a7162a2ccc0578695182d431e2c886fb0dfe2ce437e8b3b05ae0b4416486190c362ca4582807900f607b40e589411356095c088822108a6431a864c6fb0dfe2ce4229822102221bf459d89ab218f)) (q (ReplayFast.packedGroup 6 0x1d6c44484030d82279434780e1094e2fac23d8b948edb1bec380851705920b740848a5f0dfe2e6407b894f0442114c08886fd17361db45c78089013a22bc3a486170e36203a3b6c6fb0e02145c37f8b9901ee253c11084530de2149421c843d07ae190440f8617082619ec3b68b8490271c84409481f8a2e149437d870101ee253c21e864108721bfc5cc822108a6044401586fd17361bc440f83eb10b3028438f87490c362162457c6fb0dfe1c045cc80f7129e0884229811100561bf45cd8bfd013a186430d8749170a2166585871b00f61d6c20189e4903f1bec380851705920b740848a5f0dfa2e6c37f8b990a4a10e41f2849b170a186460a8be701d62ff23d8c6fd0df61c045cd86ff1732186430d8b8500f22c2a3d6c7230f611d8e44b87ac81ef00ac38086fb0dfa2e6c37f8b990022004c3b1800b1556160407c8a5f121a087c5d28bf917ca068c07b80eb2096304407089e4901f1bc444486c48e9f32d45fe87010df6149428b8ccb087210a45c7471f844219ec05088770ceb20b43a7447d98a6316418c8c70880709ac06f42b38c3622ba062c72102221d3c05040c3818a186406183ef0e021bfc1598539080611f42a78b4088fb30fc5fe82d70592083466d81ff02dd100e37f86fd0c6d0ace294852505ae0b24196840301f2334c5fc8c3b0a823f541598c9088070b6c16b82c90022059404081eb03be2ff461f8c930567081c45840f98e021bec07c855715c103e638086fb0cea2d7a062c0c301f212cc1f787010dfe1bec5cc82b308fa2544226807f080603140158375008e010c0708abf121e068437f86fb0de214a428b82dd21520e9c5308b7909c6015428780690e6e20a2062c4030dfe1bec37885290a3e0b7416d82d10706039c2c980a70e3e01cc1ab8b79121e03140638a6116a2138c02a82850a1e03f43b2c38710451c7e37d86ff0e022e6437885290a2e0b74164834f172e187c48781a7075a170c30088590e3e20a428784d90212298230fc52905ba0b6c03944038df61bfc3808b990a520b7416d83c50806243c1ba80728bf71d2c43a882688fb0acc37f86fb018603e4259861f13ce09ac23e85fa8e6f1c7c39b447d8df61bfc3b18a6113ce14a428b880f16f20e9c1a78375019a11f23b1c51705ba0b24084447d8a52147c1c1832f0dfe1bec3b28a61101e2de41a78b97015a136460580db07f21d8c23e8723103d203e37d86ff0e022e6400580130022243c5b08aad0b0201542ad8be48ecb145c16e82c9020917ee37f80c307de1bf42fd85410c6d187e37f86fb0b0601d4586861f0bf732d465080130e021bfc37d8b610632334c008858085671bfc37d810f0222279c4a8858300ea2e9c30f8b0c81870fbc37f86fb0a860c0c15980c30222044c4a88017121d030e37f86fb05660fbc2a1830301861134009895087fb214c1c3c8970ec9030e15980f906da0ba425986f1018617ec1c384030a1d0e1e07c82e906da0acc06183ef0a860c0c1fe86ff0df614a428b880f172e2a3453084e3070d2a36062801300fd203e37f86fb0a52145c26a838687fb12cc37f86fb0de2147c28b880f172e128c25383d70d1e0ff4361909d1021203e37f86fb0a2e0b7416484d9020a29822fdc4b30dfe1bec37885250a3e145c412871b101e22241fe86c307ae1a3c2508b9707b210e45c840c38dfe1bec25986f10a4a145c168826b04be09a44f38b51157e424406380c3172e298426c84030a1e423c4128b910e36203c1fe83d70871100e37d86ff0e022e642948517076e0e1e1d38b7885670fbc2a18303062603e41bf836d05d20d6425986ff0dfa1bc430c844b0806203c408871b0e3a209444686c50d7a0acc31b8fc10de232d46638bcd0046162c1c3903106910e1e1c3838b0a1d03e61f78b390bf603e406e86fb0a52149416d82d716a6151429c832d166618646508cd305d615640b28a8c96672ccc6294b5381f21bf438080dd0dfe1bec29485170b6e42ec29a8593074a31fc30c8b7916a62ccc64c8c9f071a326a5a9c7010dfe2d062bd80150af117ee07c87010dfe1bec2fd8b989673150c1824b338dfe1bec294852505d20bac1968b609663028453f80de96131e7c433c87f10cd2c163878002837f047c0df4ae18aba2aaa488c549027119d62ac8a8c8b071bfc37e807700ea18ea07cc54101f21bfc37e863900f618da07cc7df0c2e037438086ff0dfa1bec2c18b9b173a27a41de810f097219d4557821f0ab203e429d891081f31bf437d851705920b740848a630dfe2e7437885290a4a0cb45f28c9d195e2fe45b180f9062e143c33f9095104d244633a86fd0e021bfc5704675938a1bf437d858313d21c045cd80dd0dfe14a428b82db05ae0b240b2800d002a14ec2bc86751222153401b8191075a2f1c58185cd16f527160f5854900fa004409c46358a9218e22c1c63500fe020c0f5800b0096160a31ac9c5082607ac31a81e300f21f7c38086ff0dfa0b6c16b8b0516120594559857896130b5c164820702de1bfc37d85250a2e10e43358b1b05ba042406e87010dfa1bc4294851f05b60b4400e8073005616dc85d85910b2606441d682530942032c58483bd1662191c5b0895113ce2e5c228811104d642b2598c6fb15f22dc45c485cd18252c6e64a8bff18812c2638086ff0df61bc45cc8b8f14be27945af8b95088a) (ReplayFast.packedGroup 6 0x29ec2ac8b2c951f1b4c2ee48b18dfe1bec4584a8d8e021bfc5738ae50aae2b4a458c8b1151a19143218ac6951b1bec37f88b102de191c57c4a838fd61774424c87f109120ee41d852e94c314c418049e38a52145c4a783aa808317542e68040906b20d47eb48ed91da23fc02f88d69377047c81e45cb8e021bec5218a3d0b9627fa28fcc0718c21bec28f85171912129c23d86d316e5253e2948517074e1d424a3cad316b2172c5aa472b81d601940018fcf0e551d4638086fb05b60b240c485f88143043c10e80a08e370284190871b0ea118c63188536921b1be40d2855b0c0922d60d88072916713ac37748b195922c0457a488981460202438c3c72131207e1e784bf0a59180e37c86028ffb067430046338c66131c36747b18dfa08bc31586888f4709ac36147878a7213e415286ef0dda153c80c47818a7a251a3b6c54306011dae22b84ef079214b23b2c58f0bf91d8617583bb06c51d6e287876501fd037e08980370972037a3a7c10f04ce00d406f473b800640d405c473988260faa2fdc22108a6027628785fb01391c963c081408cef044c11084530cee01aa391c36f00951c86191871d8e761c6e3e287e68e1f2174378c82d0e7118ee0d383c500d1100e29d839a856712ec15984028c3f12ec135863a8b0720b43b0444b8a8e14da06ec0dd13c626ec05a897081bb037451580ad1699087e6038c89047e312a0dec7230ed504162a085b881f3412430240f780821bfc37d8b510ab22a0a06ec0af0156296a054c1eb02f5010637d86ff0e022e6405489e501ba01042c1894f02221bc4229871f0c82149428b82d70592083421e88b08083037402082dd0df61c04294851705b60b240398be70212243452f805301ed037637d87010152279437e8b9b0dfe2e6430c861b0ed902a637e86fb0e022e6c13584bb0dfe2e6410f8b85015203744a7845301f1037605486fd0df61c040de40a98152010438086fb0a52147c28b82dd0592029c0828a5f015602b45a78b95094e128c355861f129e1ec440f8411179a3284663838306be037210fc0a90dfa1bec3808b9b04d612ec37f8b990de2147c28b82dd05921864225821f014e041452f80ad172a129c251868f07ae1b04446871d0e1d087e37d86ff0e022e6437e8b9b0c3209ac25d810f0de218ea07cc10f04424312054c6fb0dfe1c045cc8721170a112c37e8b9b0c3202a4053826b0976043c06a86f101b601fc3ad801100261c6c55580f910e2087c33f472181521c0437d8721172a126c0538bf30dfa2e6c13584bb021e1bc4292851f0e4a107430b863a8e4b1c0437d85250a2e0b7416481090872297c5c78089129e1ec420d874e8e43119c28b82c905ba02a406a810901991c4616b82c9040d02a638086fb0a2e0b74164810514be02a45ca80ad0e22253c37d86ff0e022e6411084530dfa2e6c13584bb021e4312388c6fb0e020b2428b82dd020a297c05686fd037b2e6c13584bb021e1bc438840a98dfa1bec3808b9b04d612ec08786f1015206f44a787118f6218ee06d82b38ec21c8444886c4837b02a437d87010592145c5f982dd020a297c37e8b9b0dfe2e6428f8089010e2e3c0b781bd05662e141f284a50b321aba159c22108a609ac25d810f0dfe1bf437882d705920fbc30c8c1501b618ec0f1875b0566082a0decbf30df61c04164851705ba041452f808701121bfc5cc84530152119c37e8b9b04d612ec08788b3046a06f430f8b850c32305406d863b03c61d74604871d20061c3e40883fe8c3f1bec38082c90a2e2fcc16e810514be1bf45cd86ff17321bc4292851f08a608840448087171e05bc1f2843b094a1904332868f0a6e187c30b861b083a2c2c2a581c5151d187e13584bb0d821e1c33d42b38e361904438867a837b0b44164859904ad02a637d87010592145c5f982dd020a297c0758041015206f406e861f121a00dc5d641bd865e1c0437d834f05662dda054cbf301d6035405487b1138a2f9a054c7010df622d44598bf3015214a416d82dd008201cc48680eb175a00bc001870f0e221e8c05580d5129e01f404381cd03be06f45ed444f8a7e0e6e2a7853685671bec38082c90a2e2fcc16e810514be02ac5a780a901de03ac159888711121c9438d87fd104a1bf437d8701173612ec0878041116a22cc37f8b990de214a416e82db00e62eb45e8890d000a0ee4001850f07361c5c222844f20550ace37d87010592145c16e810514be2fcc37e86fb0e022e6c13584bb0dfe2e6437882d705a20acc3628b0b0c2e07b40e287b102de021c4a749e78a960c0a4a8c26b0976243e08780de91632e3c323816e915f044459847bd857e027c3de874b90ea1d2a42cc7bd057d03de0c48afe818742ac15f40418df61bfc3808b9901ee253c110845300561bf45cd82d101860ac4135826913ca2af407090910082037448683bf0e09030e37d86ff0e022e6407b894f0442114c01586fd1736030c28284bb096e279406e804700862af4486819f0e0b0444382480f8e9621d439a476d970a01ec58540c38df61c0407b894f0a4a145c16e82c90212297c3b6880f01122e3c21e86410df61bfc3808b9901ee253c1108453022200ac37e8b9b0de2030c42c8b84903f15047f3480f8df61bfc3808b9901ee253c1108453022200ac37e8b9b0de2147c28b8bf7013a22bc3a486170e36))) (q (q (ReplayFast.packedGroup 6 0x1bfc3444103822a040a083c115020d1bb637d86ec8dd71bec37546cf8dfa1b3a13dc27b21211e1643a8784910317fc1c285f68f870afc2878ffd0f85212e07080d08f731ee415f4819857e1f143e14437823e3fea1d7c2e3084e10da1d4c52f1f8a212a0c9c3af0a2a0ea20c6c18d058a064a395c0250e551f562c38a8e8f3303ac4ff471185c61c423a8c8970f311cbe7e5876e8e23047c392451f8242400a21bc47520390f861cc901e87b722b41c68be0843f161c369888082df3f2c3cf414390421cba07bc42f0621006607b8bd90a52145c16d82d1059206241ed825300321c441d68b6910321bf437d8acf15d62ba456186931616310a00cc0f707b60b4416482530032149428b85510ea2253c21e814315c2087a0a1c2c905ae082437f85250a2e2af421e816f161e190c58940f7828623c45ec814316d2145c29483ad05920b6c0c8801901ee14d41f08a7b0a3e10da1f0c6fd0a6a14c438085b905a20b245ec814316d20f8412b81c90a2e14a41d680f70faa155421b813316c50f8600c853507c11f560a182c905b6064407b853105ae05947f181331582334c28fc01515190b7651f80531209050e07b82db05ae0b242a6855102ca083482940f781ee050c16e83db803214d437e86fb05a20b2435786ad093a094216ecbd907b62da428b8529075a0b6c1648189003214d438086fd0df60b5c16882530a3e29ec4568aeb15d22b9456782dd0d26153c670820914e1147e16882c904a62f641ed8b690a2e14a41d682db0312087c4788ace828703dc00c85350a52145c3ea83ad028629ec21bc5170a522f641d686fb05b60b240c48b69115a2bac37e8ae90e022b9416e854f086e320a16ec2dd187510de28b8529075a0b5c1648641041a29c20a1cbd90faa2da428b8529075a0b6c16481890dfa1bec168851f14de050c12b854f039607bc4788aeb15d22b3c21b869319c123c65ec881998b20e6463b44378dfa1bec5758ae9159e10dc3498c4316a232f228fc0190a6a147c1f0c3e11859147e5ec87d5115a2da428b8529075a0b6c16481890286153c63b851f19051f5607b83db8a9a31c207bc2db05922f640c480f70ea22da41ed8555003214d42948517075a20244568a7b15a51d462a88c8281ef19043a885550032149428b8553129e29bc07b8819043d03de2aa86410aa6253c3a888f101ee190416482d704121bfc2928517157a10f4589864314011d4632085550faa1d442a947d593c629bc00c86410a4a145c3ea8819887a2b823eac2c905ae0b4412b820d03951de6339864e8b971ffc42d881885bb2f644568fc1003214d41f086ff0df6154c6578cd119ae330c2e28691004e0d343f5887f0faa1de41888fff083e07bc33541438a2e14a45ec83ad05ba42a456983db19a2050c6088ad50b952b4e28b852917b20eb416e90a90a4a0cb4569880913fe304456ac0eb17f12b4e5ec85350a6240144564a7b89360d5a538cac30dfe1bec575864515cd29be00c85350dfa1bec24c86ac94d30b8c1888a678c9e1f64435c84d10d522c608e8c1e9107213444148098e021bfc5348ae70ab22b9221bc6ff0df62bac3218ae6828732bc1cc8cd0803300640a18afe87b71bfc404401982862f64292851705b60b5c1648437041200640c88b691162320a00cc01916ce320a00cc14317b20b6c16481890a9a0b5c10485250a2e10dc1ed8c7114ce0b2416b82090e021bfc16e8517157a04245958b2d16be155c00c8b1694cf0b2416b8209157a280638086ff14f523c629a86fd0df60b44164825304a2127c35643db8a9a1c0437d88b10bf232e46208cd5070a0f6a0a1c5250a2e10e45ec81430aa22da416482db0322145c29483ad0a9e14d437f86fd0df60b7433581ef021223c45008a6f0d5e299c38086ff0dfa1bec5728aeb15ce2ba45678693197a335c2ab8b4e94df2f642a8854f0a2e14a41d682dd05921bec37f866b021223c47dd81c518fe2b04533cc5907322d32500cafb186923c638086ff0df62b8c5798af915ea28042e4805519a223c4569855700322b52456cb6116b232ca0a1c143190520265378ad914e2155c53343db823e0b8c38086ff15e62bd418885592045050e2928517086e2f6416d82c903123efc5b28b6916ce22c40f785170a522f641d685350a621c0437f86fd0df62b8c4568af315f22bdc57a85c9187a32cc6648143071e1dfc662882106ae202423383db07de186431b8cd896d330b40c28c7696cf31a42138c5896cb0b5c164820d038e077c29a894f0a621c0437e85b916c714d429887010dfa0b6c168817b06ea16da5b0c393073232a25afc8f500a6284a5acc38f1989070e09081c296ab21fc3ea830d85c60c32481c11d12052d4e0e6863896a30b8c8168fbc928f1c0437d8946969f0b8c81c8fbc969b33242148bfa90d321a44254b419f861f22599c6d30d4122063508fc911012cc60908fe495ff1bfc37d85250a2e2bfa537c7010dfe29ba58dc2e3023e42ca586c1430e27000c389877e9617325c0fb8c00960314bc001871310712bfe38884390cd52af655e8bed163607ec6174afb97da10a461c4ad38e021bfc5694ad98ab2156c56c4a6f95f629bc2ae8ad695c3126c1f64ad395ea29b42ac8af295930b8c1888ac780061f5443f8706957f40341f14abd963607e40ff8bf4955b40240a04a7b9656) (ReplayFast.packedGroup 6 0x52c09f4ca3a016405263bd01307bd31c61c28b508a4b14940e04c61a05e211262cc2e51fc1308e2a0853697b307bc0e681c6971705146114b698b1e14da5aac11d0012202256ec35905e90b6e23e860085932c4c1884015802a0b6c164818895af03ac0324a8d8fb60c32350c8830d41251e0c2813e912f009481948219fda1aea404c7c705ed1ff62a285368e031c243e046ff824214ba37ec47507c51bee0fb8b308d77002409645298b8a14ba292d0012029145e0ce87fd10a6217442f8895103220ac35d86d887b71dbc7e18140869320bc2b240159946005463b42d78e26050200cc34916aa1faa00ac0150a72006416b8b8b18b20f6c410401580323184651801518ed11f643e889c802b00541c68c58802b11f400a40418e962e8a00ac5291946145c00c83a50a4a010463880151011031606282be8a4b00642948ca30a2e0e941898c59071a11f45468c7088fb328c5b48bd885a3164c1ba83528033006465285250a52225c1968ca318ee11f4020c7010df6251c0208ad70b922b7200cc59300321c0437f86fd05b60b4429c85b90b6e15ec1ba816102f5225e2a188969967001c657c31905ea32a618f830c85af0b6c16b82d1059241aa652c5290a2e0eb4651c0190e021bec2c785f49943163c2f94c9f8b260d4a64ec2290d15326e073827701011326264827101cd326624e83ea992f19cc2b04c95862615f2649c6710c9d32461c683489913109c188416f82de3eda641c7090f7531fe21583de98d30fbc23383ea98a707e40a04c4b83fe0502621c41f18830fbc1f44c3f8a9a14da61ec3ef07cd30ee24e83ec987307ec0e14c07885e301a61ac27503520b7a5e2cbc517860b7a618c39f2086180a617c6730ac930b61fc8626984b07e47db46238ce6188a611c1cd0271307e0fc8bc7828205145e34c1782c204e260ac1390c7a051433881410c9e304e435877c978f2f1c09c4c118bfe158a605c0e9012d302670f8b9588562e52603c1ff0ca13006213830e97ff421c36c4bfd8fda0d2a352c6a50c7d2fee20f831097f30ca48404bf79fbe2c125fac6b30d5e0a844594bf389520be25f6c2290d112f861f583e905fe123c5f0494f871e253a5f5c35905fd253e4a7830c97cf10341f54be584621a225f0c45708792f6e242848f0a592b0e070884b019a01fc0418247049a04545614bd19fe60bd25e6c38f0fb60c425e3c1cd1f6d20d61a487ed10692ef6127884a975b0c4c17e4ba7a0c240525d2c59508952e7629d8536973319c42bd4b9787de40525cac1ff012d2e4618982f2971f08843e147ab8f562e261c6831096f30e341854b7783fe3ef25b9cedd012d2dc63b482be907f21ac41f4b6f9fb60d325b6c7ab061d2dae1ac83ef06092d9e23383e296cb14f429b4b6383a23eda5b0c31307de0c0a5afc64f0aba05025acc319061d2d3e3398624940328042974b4d871e0d24596cfdb06212cae180830506260fbc58bc30f1627406c1ef4b0f812a1d045824b0ba0662bfe3d28fb6848b09140e44afb848e093416f4af988ca02023cecfb70c4a20a43ce4af5853e0422579c1cd03812b9e0f18a3e95c7109c2158dfa95b307bc85f4ad5833a2162569d0110ee522060be8880959f0f7c8008fb6958708b416f4ac1800a04b255ec8670c9d2a3e1fc83de94e303840274a6f8a960c1251fc24f0391280680883de93c73f6c1a4494f8692243618983590601222e3838fcb061d21fe7db873d012921ee3d387f290eb1b44325486388ee0f8a430c38f0621216e0708082909b1804423c87d104920fe32883e30da2119c35a471b88a21c6a41ec10f212517ee08885fa8567043c15947cf8dea1f3a38fc6f70e3d0f6e2e183da8f0f1bec3c3461f821e187a416c10f2095208600c90248143113405047fd8df21ff23b0c4b10ec11e8e37a87a28fcb1bfc85747c58dfe41ea179c2e105e50be617082f88cff1bdc33f467d8dee19f206dc10f01b51b5e37986d68db31bcc36c42f785c20bda17ac2e105e919ee37b867a8d7f1bd435f412d823a04b2185c2e306150c3e171830e82630474098412f823a04ba095c11d025501b6089806c80d3044c03446058df2181204dc1110135027e088809e8d831bd436046c58dea1b1235ec6f50d791b0e37a86c286930b941a4434b85ca0d2a1a3c2e5068d0d161728344869b0b941a646018df218023cbc7c50f2d1ede41687e48ed320b43b440038f6e000a3d3c7b70f4d1d163db87448e8720843a1458d90b616323ffc85b0ffd1fde42d87f68f37216c3cd479390b61e4a40bc875102d204643a88108fc321d43f047af90ea1eba40ec88b10391fd644587f4907321344314757909a1d5a417c87f107d20a643d8860904f21ec41e458d908e1632297c8390a5d143e417850e904b20a42874823904e143a3e0c8250a1d1efe411850e857f1f0415f47178f7e0afa001c71700051c1e383800287bf0b9c1ef43e385ce0f8a07dc10d01f503f608680fc80d7044c035490582423fa20e0c1210381050608f8140827f047c09f431185c60c4207fc10d01fd0f061e0890c90e313a443848b38df622ca319c6fd0c6523e637f9082916b046c45a463b822618ea478c6f911f122b6115907080e7046c03940e7822e039a084c115021118563808614912f164c802468d8dfe1a32377c6fb0ddd1a2e37f868a8d13)) (q (ReplayFast.packedGroup 6 0x143c8b4cb1d1745459e10e8ba29063143c418806a9fab13947ea40f181e203b440740f581ea0f140d387c3057e036437886750c7603ac04f40f5834e03d22fdc1a708a6088413585fb01eb03d407787bc8bf709ac25d83c5034e114c11087c301da17ea8b0c1151446045c149828b01ba459458851498cea337e2288ba293e7149c08a821d043227cc504862f0f892fb629382d5022a228444986d70c821a2430b862922c11956293851905aa0b1c32a868b22921a2236ac115022e0a041438a150d83459406e46b1822a045c055916501ba046c46e83c504ba149c16a810b0f621a2c5f6915314b21ac42aa861719be1b04447889110fa20ac36a90f0a2cb149c28c82d5058e195c345914917d9458e16c82c7031545863608a58a2bf18ac3148084a2bb18bc4e8515b822a045c05a80af0d2a25ba8acc11b022a23540d38a24a2af045408b8a27015a26da4dcc115022e26e24f0c11b022a23541e283b9144a179450e4919822a045c08c8919015a248a4efc11b0216045c08c89b313c2277c466891f13ba08e411e86f50442069c1e291559032217c3004a5793be02ac52b5153815612ec52c492d822a045c08c892d0156247a8a8c06b0e6e1c5a5b8c08704262dc407f514f822a045c34b86931f7528a608a81170d2226e64dc8a2896f344f43ee830c93c70e34181830506260d644f18b788487090c0e4514d89ce10e28a5c75501752db6171831916d90d8e002800906c5130e26180e6a2931bac81586eea28f110c26d850ea28b08bc317868ca287118420e5141804a000a89fc36d06a944f608f8002a27703ac047513984fa06a40bd51378b221ad289ac355078e0d5a899c5910d8e1aca898c82f0edd44be2f083cb0c2929be0bb854522060dfc2dd8a6f0b7d44b63f9834c8f431e8440281c1202a0734895c3ef010542b614a813b215a2442825c3c720060fb482583eaa2530bd4199830ca24f092c10281ca9f830b847e051218a9e2d92807c2e7201d4476889811b022e44841a7804b2239328e65187d8a05340a440151258dba42da891c23503814486168911da23a2ee288fc117022a0b3c1639092a23b007c5ea511b885207dc28f5119862605142bf51178a4e046c2958119065a441c00e51158236045c024511398ba009c5ea51118236045c025510f98ba00a4602510d8d0218e2885cbb92213008c62e475986fe313a06dc0db01f60e1c3ac510785aa0b640b24a7f854e0aa453f890ea20b14ec340857e97ef2fdc0e1510382ee04ea880c47907c543fe46d8087118143f629c8c3ea1f70e3c56450f9844643de2a28138a1eb0e64879c319061932462c48c90a1e3069c1e28602901f0884229809f101e01aa877c35b06ba208a831c2210cf5041e08390630395041e14f90ab020e13b41f650ed88f24052530c36f14c143ae0ba817105bd404e1ef901305ed09e613c8632a1d31b1c35750e786be345a872c42907bd438e1f7807ea1c313a41d64f7f81c2032a7bac37502ee01326d6cdad1efe0e4c1cc8f749eff3dfc1c78f78a1bf0fbc0404dad9b6236ac1c68daca1bb048408f8ee2a1b713dc06650d986320bd286bc4eb0d521baa22bc4e708ad43561af82f4a1a71c0436050d188ea4052867c1e502bb057409c50cd87aa18523c9c7930f69432e334866f08b21a32864c673210f421c2b250b388ea42ca862c43507d9430e18c82f6a18312641f6445788ae207a85dc393069942ce1a6906107c542be1148c230d1942b611290a8a1570a7c27981088f1b1d443c650a9835e09bc16f50a7823a306c0908c4720cb045c08c9064a13b0be484cd0132029425e2149026a127094c0655091822e046403f472585c61c92537c2790b5218cc53744cb8b7216ec13c84cb0d9d423e1e585e9035a1852845c3190ac60c34843c7db1085420e29a85310b7e16e41e88614a0fb150c208830506060fa41f5832709ce207a83dc097062241c63a287dca0971154824c4ef0a5940fe2a886dd0ccd40f62c5847b06993f761728fdca0733f0c7e5830f0c8e0502669c00919a50b5e08f81f705ad40d61148bed0d1a196c61a50318cba2fb2816c4590d1540ae2ca854d17391f1611887c4a04b13c415086630dd5327e1b68c9e94ff29fc04f502389320d5280ec37f06014036303854d200a0a8c2f950058a9a181c2fb5003897e13141f54ffd8c0e16ea61ac59120d9005600a8c34958700545614bdb802a2f6a57dc01515f5207e00a881e8ed700543b54ffb802a425a296c0150a590b7e00a82de9fe719242ee4fe986b23f9e1c283529f773eec52c49b9815a26e27f2c01f20652b4e56990148eeb002417b8775025d3f8e1b787809fc3051409c4fd789ca0a4c8534fd585261b627e0cfc105f13f3e4b380871239245e4ad8089122d3f3644a86d89f93270c51b80ab167d27ee24e80cc93ef25544fd80af13ed3f1639b875e9f8304743e34aad823e2ab2392c11f085e07fc3924fbf83ee3eda7ddcb4b0156278256bc02515ad37ee7f6812e99c311dc80a4cdd80520d3266dc00905e90ea61d487d499b30fe417b4cd79fe233567ef8fb699a70bdc3ba86ba99a303ac01280c1210a025a665c11f20123ffa664cfed1161331e24d835494571a445154cc586de0d4a661c41307d132fe20d83028613190c1844cbd8c821b5a65cc1f916a132d600482f8994b) (q (ReplayFast.packedGroup 6 0x1be437a89dd14b216a42d58a3700a200dc5cf40df8236045406780d70156237428c8117058e067c0cd81a713ee280c4ee859d0b56037c07ac5e70d661bb206fc11b022a033c06b80ab11ba069c4ee8117033e27dc2d68a370b56454c7dd825d14561e8c448858301bd031608a80cf01ae02ac12e892d0216045c1678521018a13f42818447089a114c2288a4d148e282c517865513e6037440c8bed0d1e453c31486ce818b045406780d7015624b408b80c50426088410c8a15141628248b280dd01e23eec8a9914f0f462244443889501ea1374526865d23221ac44ee40f58236045406780d701562374085882b078a1b5c4ee8641232103c616785210c56036689b86ce818b033c06b825d018a24b206bc0cf0236045408581170a560b6408c8a23128623ec06b8509057217ec50586f708a603c42a091332336037414980f5168e19fc2aa86150b1e03645a1912f0a6d036608580cf022a288c08d88fb0232250c2fd8a0b0dee114c15c80d7022e03c42a091332336037414980f5168e139428483b900aa03640cf8ab50b563eec25d882b11221b1206cc7170f861cdc06c806881e304644a185fb1416114c37b82b901ae046c47d81151446033c0858263168e069c1e280f101e9098e08a8a23019e146408b852b05b20b1c1318293051e037456885e70c2a1bb43e7c6ef0c77153c61a42638232250c2fd8a0b08a61bdc15c850901ae046c47d810b022e14ac16c867f0aaa185413188190c76224c55a8035179601442d48fbb0ebb12ec36242638232250c2fd8a0b08a61bdc28480d7023623ec08a8a23019e042c08b819f03362ad456882630b5a179c7dd8b3f01ba12ec36283bf09ca1c0233fc6f70f9e19fc5a588790b5620640cf8ab48bf70ae428480d7023623ec08c80cf0a4e0b5408591610bf62ea43468555233e2d1c3f2918c8bf7033c8b082b90a12035c08d88fb0232250c08a8a230216045c2a091332336037437985fb168e069c07a88190a0611344498b450d8a18a45a545fb8a82465215cc50901ae046c47d81191286045451180cf0216045c15c8213044208644cd8a0b160e459406e84e50bf618ac3178fbb168a12ec22686c50566224401a803710562ad47e483c50b5a2d1a2fdc1191286088450582131336087454082b70a4e0b5416785210fca40d45a386cf0bf63eea284c1191286149c16785210c2e20f45a586cf0a12084c110899b206a282a284c11b11f61d7455a819f01ae04644a180cf0216243c284850308a61d3c505858322c20afa487c11b11f61d7455a8035033e04644a1890f0a0a1c12487c11b11f604644a1875d156a00d406b88ae907b046c47d875d156a00d40cf81191286045451180cf097620f45058453044220b40768a7e907b185c08d88fb0eba2ad40cf85fb168e1bd406b81191286033c29382d502161a348b087e50ae22a0459e821d22920afa3aec61701ae046c47d81191286045451180cf0a4e0b541318fbb0dea12ec31d82b70346069c5408b470fca16b45058b3f08a60efc01b890f107a1d74077875f8e96027a31dc2631f7612ec08d88fb022a288c28c852b0bf62d1c2d68b3f077e00dc31d87370fee01a41b0805300aa0cbc5688b430bd20eaa31dc11b11f6098c7dd85fb168e16b459f80d70ebe037a2fdc4bb0dea035c08d88fb0232250c08a8a23019e149c16a810b022e17ec1e28a0b0d1a45842aa88f110ba217c43e86f11032464c1098a8113361f148b28b3d01ba1144272882484c7035c08d88fb0b5616d45a38b3f006e12e4131875f121d098e08d88fb078a069c28c852b0e6e1fdc43e863b06c218041c9832f0b860eac5a140d7819e0abc158826701ae098c1358ab5160e2d2c2d58b47023623ec1e281191286149c03687050de21134229885d168a282c30285552289468636283bf0e01467e0d383c501f1467608b811b119a26cc067819f034e26242d589dca337146416386ed23121baa8c7c5a91451211e1e2884711e1461e1df80370f821fd41b0515f819e46648998617022a045c08c918701ba457c08a811712ba0a4c26c811b118e149c16a8119137228a425686bd110e223c44a887d0dae1904345855511e2463c4da5199a266185c067852705aa046c08a8117023202bc05a88c3230e037434b84d7050e465c4b7825f0d7e221c447889510fa1b5c320868b0aaa23c48c7896aa32f046408b915e94ab045408b80cf2266461c06e8969050a24b430b810b0472453c11f862b133208643dd87a903a9277608a811713ba02ac52a5195a31646428c9c21d00da035c40c51918a4e0b54345811b0232463e2b9918d8ae200728c5c52b05b21a0430a91898b1e416a8c3c519058e1bb437586531693163c6114a0b819e282c5a44fbb819e045408b8fba96230a1c36b4a579fea0502505c115022e295a4cdc0cf022a045c5888a0b015a266a38ac1d10e2a0f7a8c2c427165516be2c885af0a6d460e2c890fca30315345b240cf822a045c0678c04a2ff163c303854d0be945f62c790fca2f7069c300484d834e0f144264b8f88a62e3a8bcc6d30ca145de2c9837506a945d60f181c88c67072431983ea9f8b3f14036517382c204da8b8c4270591296e2138cb8945728ac34a869314b528ae5158a22a2df1c24361516d822e045408c8913088e114c4b3865512d9031608580c4a2d7) (ReplayFast.packedGroup 6 0x1a3404d85550232248c0d1821d0e6a1bc43a5885d0c0a28942b88cdf1431026e1e283c3144a15c450c40878082033c29382d50236045c06b915f0d1a021c0628919118e026c06f83c5078626d42b889ac81bf046c08b88c712ea068c06f806a8137046c08b88c712ea087408a895d05aa149c346855501d6014c4c680ef136a23c442e8675013503be16c82c70c0e064206fc11b022e231c4ba81a3043a0b54293868d0aaa1cd4378874b10ba18144da857119be26b2062c2d50a4e01048af868d0aaa031432080cf0236045408b8119016a037c4a980ef231a25aa077c1150232045c0678041016a244c08d88c311e2214c42e889501de45b406e8697162103be33a9166810f033c02080d705aa149c8af868d0aaa021c3e280ef214e046c08a810b022e246446388a912ba26d44d680b309b21be40d383c511e2114442e86f10f6e20ac0368323095612a4003901681df0b54293804122be1a342aa80cf214e046c08a810b022e046405b80b51186229c489896b12be1be40d383c511e2114442e887d0de21edc0368323000e000c3e880df104a12ac5f940df8082033c08a811709ae134c06e865512cd035e08a811722ae02d44b640c58082149c16a915f0d11021e020852705aa045c04389b722be1f92043c041019e149c16a8115022e02d44b691990fc90106067852705aa046c08b80411366233406b819f0346069c4c4897f13ba169c0438a0b0fca15cc8c5868a810f010406b80cf022e26cc08d88cd034e27740cf89890b4e167415b811512d2046448f82d5058e114c062809f010e02244d289d5041a199429b40c58082035c8ce8fbb022e046c466819f1312033c4d981a713ba16b44e184b7077e0ac415e811512d2042c3a4874b0e12208c36184e3018a272204ec0eb01e6027206bc115022e01044b48119123e046c46689b3019e037c06b80eb00a601544ca89c9072203bc1578259133203c45058453013e045c02080d7022a25a408d88cd00a6265402a89c9072226cc06780dd047203cc1428747112a0972077c115022e033c02080df01ae25a408d88cd00a6265402a89c907220374379823901e603ac4d982850232247c29382d5021603bc505818f0f72216444a874b0dae027c320844d0d1218a44e8425d85b20b1c28486d88473045c020811512d2035c06780eb01be26cc1428119123e042c16785210d1e08e43678541233603743798a55141603be22982210f79035e06f80d7022e01044d980cf022a25a41428119123e046c466810b059e1484077868f04721b3c2a0919b01ba1bcc52a825c81df037c06b8117008226cc08a8969050a046c466852705aa042c03586f101de098c5058689031e1ec489989991756096415f4263822e046c02088cd01ae04544b48119123e0b54163880f010e08344d240ef822e046c02088cd01ae01ac39888950de226cc08a8969050a046448f80cf0c82098c505880f010e022407789a513aa1b5c33180dc84c7037c08b8041136604544b482850216063c13182bf04b609644c489990b4216c411e80f084c7045c02089b3019e045437c86f31756277406e85910b4a08f63298536831f046408b8041123e084c10c89a51332459407840df81ae045c02089b3019e04544b482850236233406f84fb047a098c06e818f00d61cc415c889519790ae606f823d022e01044d98fbb04be1bd408a8969050a046448f852705aa042c39986f10e120afc35f82210c2e1a24505418f822a045c02089690236233416c82c700a626540c78041022e04544b4811b119a01544e48053132a033c13180dd01be08f406b89b30b8617a47ea82db13b9098e08b8115008225a408d88cd057227241318053132a0e462f8916284c7010408b8fbb01be045427d89b304be1bd406b8969050a046448f811b119a042c13142b9822e01047dd80df022a13ec4d9825f0dea035c4b482850232247c08d88cd02160154131cb71134a459412eca0b0442454211ecfbb022a045c02089b3019e1464163868f0d261ae406e86ed0dd6163c2a88c2318f5037e08b804113663eec12f86f501ae04544b482850232247c08d88cd019e042c06f869301ba03144e4805509c62dc45c789a522ca282a062c68f0a320b1c08a8117019e3eec02089b30d26037437586ed0aa2170c29382d5018a17ac61189df21fa1a3206fc117008226cc12f86f501ae04544b482850232247c067852705aa042c36188871122224c44a88190426088410c89a5141626648b280dd09ca1b5c4158641089a457434440d7822e01044d9811512d20a1408c891f02362334067852702160b642858505077e0f141dc8fc913ba27242d6859b0b523eec4c580c50d86224c40c821d042608844bf89a5141615cc89790ae818b033c28c8115022e0b1c3478693015703742f286ec8083033c08a80d7125a02ac06f8263018a0aa411e86d51416114c12e8fbb22a61e8c020888c84bb033c06b892d0156037c13180c50daa282c2298115022e0a1c06e82831406046c46e825d0a32042c29582b913ba0f1422389f70b6a28dc01b84b90bf6217437887f9105601a41b08391065e28ec2f883aa8bf7046c08a88dd078a0b64163917b0a13170c0c54447878a00d40b687950de201b215cc1150236237408b85a90b5628dc02880371771098e08d8115019e035c05588dd022e))))) (q (q (q (ReplayFast.packedGroup 6 0x96c0cf88188157021c0678041006202bc08a8119022e02d4489822108a6046c46186f70216097c36188191122069c0cf882b12d627dc1df85ad12c1026e04380cf008200c405781150232045c05a89130442114c08d88c30dee042c34b84d7050e026c4b784ad04be1b0c4488893105620641df83c5033e25844b585ad13ed026e01882870082021c06780af022a046408b80b51226088408d88c30dee149c085852b013612ac254896112ca16a42da896b13ee096c04fd19f0aaa155c863895e8137033c0208031015e02d404e828709ae1a5c3688087022a046408b891308a61bdc16a810b059e0b1c3df88950dae1904322864312b6259c04d85270a3210ea04ec1170236045446183bf078a25842d4896a8137082c89b86328063021c37b8041019e046c08a810b022e2464229822100621504899809b015a12bc46a919b01ba135c06f8041022a045c06780310a8244cc04d80ad2336037426b88ab023623542578617010e246422986f7214e042c04e83bf230e20ac23d8331066e21dc83183091975027602080cf013602b408a811700621504899919b01ba135c08d88d5095e021c48c822108a61bdc50d80ef022a046c46a810b01ae289204dc115022e033c01885412266466c06e804112ba136408d88c70c2e021c48c822108a61bdc085809b013e26d404e82b1033e26142d685ab135e46844dc409d822e042c48c811b118e04544ae84d9013e26d4149809d077e03648c789ae813f069c1e2809c8137033c0189133008211b42348739199d00c604380cf0082246411084530dee046c08581170136136405688c7015626d40d383c50062261404e84ad095626e42da89ae8063033c020809b015a045c08d88c7015626d41e281a7115202cc04389190442114c8538115018a03ac0298055013e26344d8874d07221cdc43e80dd00da18042e280311601031608d8117118e0f140d3867681570104067809b015a1364043891908a61bdc085818f0156143c58e89190442114c5d140ab8082033c04d80ad022e02ac4ba811b118e021c48c82210dee04541df83b9078626bc4d889ad0b5a15d44c280c5033e037414980f101b102ae0678041015a063c08d8117118e136404389190442114c37b8519022a042c16380f3077e0ee44d789b10b5226e4076868f0d2202aa076c0ad022e046c463810b123213640c780f3077e26bc2d489b90b5a262c0d180d90d8603b43af888c831f045c25684ab137216a44d740f38346027604e883081b3046c08b88c7021614141df89af0b5a16a44c589b91032224c361409b810e033c02089190442114c08d8115022e23544ae84af013603641df83c514362894077c5ad13ee099c01a88ae8137045404d89eb023623540438041019e146416380ef077e0f144f08a1b144a1bb42cd85a90d6503be48c81150236235408b895d095e088422986f70a32042c1678521058e45a4449885f0a1e11cc26a87a3143a26e436780a1144a03142f287ce81431564478409b822a046c46a80cf022e14ac16c809b22b2067c0cd89f713fa16b450d83bf01b202842f386148137010408a811712ba12bc08d88d5010e033c48c822108a61bdc085809b01ba135c06f8a1901de03c406c83bf078a0ee450d8a25143a16b42d4908f13ee26e44fe82670d860a4464140d9819e010408a811701ba03c426b895d095e021c48c84530dee042c1678521105622443d180d9137103c616785210d1e1b3c51440ef822a046c46a810b0aaa15d407740df878645aa04dc041022a045c4ae84af0236235404380cf1232088422986f70216026c06f8555014203be4238a248143146416380a081bf045408d88d5021614ac16c80df144a18544f0916a81bf042c06bc3c522d5026e08a80cf008224640438519058e13fc26a84d3143a288404d80c5144a035c37786ed0cbe16443fe910681af045408d88d50442114c2e1917b22d2217a062c52b05b2179430a409b822a13fc28c82c70aaa026c3028a250143181c2b48c350dd9026e2aa811508e6045c4ae84af123208842298519059e1484163885510ae1c2484a87a30cfa26e432086cf23061bba043c041019e149c16a811b022a042c08b8119010e02b425780af11aa248c51380a1018a1f1434687e51432155404d8a2508a21be4478885d229220ac10984d70d82266a062c0a10082033c04380ad022a02bc51384af022e14ac16c86170a8244cc8cd919701ba26e426b8a2904d61b144438895018a0aac8ac86d90ae6170c30a40c58c2e021c0678041015e02b408a8a27232e26e413584af0d8a223c43e8887112a045c2a091332336037451484d70142046c46a852705aa031415486d70c821a2c2aa85730136181451240c58c2e021c0678041015e02b408a8a27232e26e413584af0d8a224c44881170a8244cc8cd80dd01421bcc2a081150232248c29382d502160b64163914910322864148857713fa1a2c8c4818a814301040678087015a04540578a270232248c08d88d5095e0b540858117058e27ac10e81a3018a185c2a091332336465c06e89b90de609ac362888d11261d2c839881901420a3450f899b0c5e281c0ea81b9040d03160678041010e02bc08a80ad023623540d18a270a4e0b5408b86890d1a153c04d80c500da00d401b89f71436168c83640c5822a046c46a82d50a4e) (ReplayFast.packedGroup 6 0x36622d8cddd07f2375206fc0410b6235c406f87331ae2366429c811d0c01037e6c68dcd1bba370c29c8dd7029617c406f81d103de071c6d845b19ae200242d88d988e6b109c28447338b12366a398c4bd098a0d5238fc14b0cc91bc63788da28e371b5440588628de30fe46ce46d58052000a360c14b185d19960ff814118261de2020c0411b3116860e88c24813b19941aa40419ae2010404e85a107de36741f483eb09ce1b02362c09901011b0621e845b01011afe1d0836906a51ae61689177070a19fe23390268c671f6c80881fd8622074e1c28b6706ad0276004867f0a7216c435c809d1bb2052c18c82f70f9220bc079409d8a72366c2e18d9f02960c642f8863319a6037c0e981fd013916c629c82d1070a16c435846b99bc237446ed814b0be2037c0e881ef038e36ca358cca905ed1a5e17b831f061d19fe0048d911b1e14e46c583190ce60bdc3e487cd10ce20e45a781d11b06071c0f7864f085e3532077c31901dd19de24c82670ccb412c1ab404180823662331d0af08be0fa2330c671207d197676e809486730ce480a464383a23efa020c0411b45187e3ed87192251010629c80410c3e170c1708d81023e35c4004864307de366c32e858b1b4e36746cf8c9906320fa46b2841f0052222a32ec009023e0b8441d8833106e20bc6cf814b063204bc30e85648cab052c322c1d1025d190e6cd8d9f02960c6431985f101be334c0e982890139180600486008c67002418c8ca50c632d0417b462b813221fa30fc5390c3e368a314c3091075187e1fc8d711b02366c6cf814b0be2037c0e881ef038e3652300c2e10a5e1c642d882f68bd70cdc19d85768b8b0c64404408588ea162c80740419b3217140208d811b4635c4168917707420e8c6ca81d10c020fbc0428d9d090617aa300c5390bf7367c2f8c14b06321dd22f7c53905a235ec1c290f28bd714b421983e8810b046408b80848adf14cc29885f30ade19a22f4c1ef0cd9179e20f81ef0ce219b22e2c5c51b3117960e88da28b8b1684299837506aa0d4c2338385202a200c29c8fcb061a16c618c8d9e8b5f0d6465a45ab847e11e428f45a986e614b22d3c4a5006115ee214857a8b3f08fc23c85248083167c0e381c9040a01042d18d9c808314cc1ba83550082095c24d8d9c80830b3413782710a660d541a9804100a1168e24c91768b3f36642cf85a187f2368a2cfcd71001215ec2148d4e8af714cc2bd459d88ce0d641aa459b87f215ee1ef880310023f2c7ec82f91fd20c422bbc807202915ce013894e813b065c04e45598226461a2abc58913c5142e0908cd68a130b9c500450585c22f4227fc113109913ee09090b889ab009c87d44af823a3faa239c10d1fad11b6088871a888f0ed48a3443b824245021dfc0091f810ee62a490ac8757009c5a642b384d60aca1c8c2e112050676088871e81bb153406e40c5834e0312043c19d010d0cc62a88b4886130b8c89e42db844a43e215fc59520b50af637a861e81ef0b8c07b42b9878a45ea15bc593227d0ac62a38cbe8557165489242a98b1e4012153c58f20190a46014903c84cf1664811426389761e8a04dc5450135097622f914484731514881420b88b240c20c8c5432039063e14d90d681eb152c18040f3863203c681c856481df0fe4076cc01084e2c4a06fc11f05c20c640a0877f1f861f6c38c8833061a0ccc17940dd8c0e15ea06cc31919b5035e1cc818516a1033e2588360818b0f14034870f22f502be217830e815b21a43bd40ab89821b3a050c1a90311027e0da8569225d02760c3878d02d9026e0bb8136810f17343014041879a01cc438804e8063146408a8117058e033c0208031015e02d404d80dd013e021c27d84ff09aa258c04e896f04be1b0c447887d01421bb42c886b28143045c08d81151186170c2f2917b12d5027608a8117019e026c06e8041006202d4057809f010e13544b184d312ce028408d88c3013a16442d7853712c216c44fb805100722ee2050c519058e17b432f86ee813b0b3c290809c813f0b3c290868f22b6027636785412335021e08a8117019e026c06e8087008200c40578119016a244c229811b11861bdc28c810b058e027c15382810506256c4ab80ab013a25bc361889110560efc1e2896112d6166c07a409d810e1bdc0678041006202bc05a81150232045c4898453013e0a9c04d80dd0502256c1418957015602b43cb82ab0236230c08582d9058e0274412887d0142258406289f70b5625ac284884c818b00e40b640a1813a045408b85a9014225aa055c115022e0b3c29084ad095612a44b7896112ca167c05585ef0b5e18c436740ab8a320b1c37686ef0cc216ba050c2d9058e1424300409f822a045c0678087008200c40578119016a244c11084530236230c37b8527021614ac05080ab13ee096c05684ad095612a44b7896112ca16a404f896a815b224c08a810b022e143c361809d12dd02ae08b811b022a230c08580ab0a1e0efc1e289610b5a25aa055c115022e02aa050c087019e010401880af022a046408b80b51226088408d88c30dee042c05689f7014202ae25684ab12de16d44b040a1819e045c08a8041006202d408580870dee02bc08d88c30232244c11080ad13ee114c16a82d9015625bc04e882510fa16ac4b581a7108e02843e1855512a6096458a8958815b)) (q (ReplayFast.packedGroup 6 0x32ee2c58f48974f11dc5d380de88a7114c0ce4b0782422c1a654c5890b0e3a422fdc0270bf5328e0e688c70c791a5634a8c2c8b4f0fe48074255858e148416782550b4d324e2c38e1c8cf7327431e40c3818619ea376c4f10dd931ee70081fb1de531de0e08fb7047e38740fb8ef4943328645ca4c15804a03ac5e88b04944f00940758a271609304e21581fb02423fc4598874120162e5405a83e297fb2e8c5fdcb1d11412fde401880b1f861e9c0a08b8b184925d6003897497e707ac60a4bed972a2ddc02c800297a31d0404b4bcb9fe221ac8bc4bab88561ef461c46db804e36020dec6db01fe06f44504ba98d0218f25cfc6810ccd2e3e23d834a96e73f840a04b718542081a5a5c12120122d2a5b3c6ad169f0a6c3774b4d804e36725a5c1f70a162e2c0a04b47845e40b246ec11f11b92d162ca8f46967f1adc59f4b43992618f25a0c5990a6d2cfe0e6863e961b07dc5864b3d8a723ce2589c2e10aed2afe08e814b157d2c464178562961707dc5854b0783ee2fda53fc00914fd0e061bd838095bb162441d4ad380523c5a568c5410a723d6a563c35919b52afe3898946956b127c8bb433980021c64808833905f11f2e3e582f8950316241c98fdc94ff04745154a598b1214ba52ac49f06a90ea62c383a88ab312e42ac4a4d80123aca523c5411e7928ee0108cec946f1dfc0a04a2f87f23c7a515c2e1160128a61709016944f1d5c060429d853a062250fca1f05f128968048a1c9447152429f8f5a944332d450fc59d202928760fb8ffe943708fc7a04a1981660f8a50acf3d0a763ce206fc02901bd282e36a880b13bd2826014838f114e44b2503c2290d19280e21482e3160214bc3ed9011100e0cfc1f14a01830a27fa4fec7f7104927de70e8e1720a2386a4f9c6b70c4d27ae37c86f70ac1278e19e83e293c322bc0e149df8852218a395c2e3071e1caa036c0eb00ca01840bf806c93bb025c05a81c286370c7418d908c93ab0fe428449d186321eaa4e4c5450a823af24dac5451369270e29c8f4e937314e47a249b785c62b1c3d549b58a723b524d9ceb90a763af24d8c3f919c126be171843b071e1fcc85e47c785c61f1a48cc0eb123126b6339842f14ce02ba4d2c38517f5266e29c8d2093331b7435a499587f243924c6c02100051f3e09082e30f9d262e3d5901b21c9262667f80071d61261621483f916261eaa42fc5431a311e2e7f781c082ab05543c5885e92ff0fe48614975804240ca4b5c17d129d25a6321895f9fea21fa4abc72900c1254e339842f03f629a24a7d05f0619250e21781fb20f524b629c8e6692470b8c1cc81850e55247e1c2907a923310bc04b490f8132023a481c77f1f7923ee24f83568f8f1f1c86c48f187b604ba46ec025160123561ac8fe70619233618c87dd0fa20c347f480d89117009440380eb1115231e3388564912f0b8c44b4633884e07e40a086330efd19fe1c2867e90ff052c43f48a983ee22a2457cb730f3d22ae02f8fbc9153025c3a08edd0fb2200c0fe48a785c645023a4c81d0e91224e1aa831915b9222e82e8060910b0514629487f83ee0502287cc771969084e2878091012e2c741098ba290f31f7440581fc90ef07e4388487183de025a42bc42910ae1eaa28fc8030a3e3b7442cc0b1012d215e80d83e2909b0fe4758483d882a20f2423c7a7110920f619382fe8adf1b742b7471b88520b8c38d483187f215de23b80290aed208e2148477204d203e18c8ca901b1202623c8587201d201e21483108cff10a433f47f9885240a487247e586ae0d4c233835921391f3e40390e48f972ff43e547cd88ee1b5440583dc8f8b0bdc18f87ab88520c3a378c5110a3610e21c0c3810a5917ee0148d648bdf038403f45b1883a424213bc1ed04ee01fa2d1c22f0d1915762c487aa817f035405f433780121572020c041066e168c6cc8d8107de0fa420f81cd1ae214e46cf800902960c64097872f061d168e6cc85b100810cde37883368af714c42d143378082073417085390af616c46ba8d851b7e36f46e0811d0012052c1c8812f0ee63fb48088135066e40522d8cd710a7207342fd8d808af714e40e6917708ce17bc2bd8d891ba617c46df457b801207342bd8d851b82052c569812e8af715ec2d883191aad17be8bb84671af235d465185ee8f7b40041ef47b185c22afa3d1c0e5009d1e563ee830e8f1b148c21e477b852a0b7a2d4c3690b5117962f28d948eeb16246d0477186ae44d482445f38a6614c42f985a50d59040e27681028ebf046408b807c8e9b10cc296474b825e33543b8417982f205cc16f46018da219a22d8d09905ed15767f68fd9105204bc17b855d0c49168e36e866881bf11dc1a540418082037c2d185b10c021d2c399c7331b411d2e004811d07de0b843a5883b10b61d346de86d51acd1d36170811d0a5e1f6c1f4841f1712366a3a5c3ef05c237346e183e910b614bc1f5841f1ad61f6c3f88467061e00a4175834a8c0316c42d183ef05c235bc6be8d77023e162429787f110b60fac6b0846719ba0e346ba45b18b460fbc17085b10c020474004874b1b9e162442d8d6d00522c023a5c11d07de0b841fc8dc90b1220ec42d8d691b92002408e82e10da918066bf83f91af1168e6b886f10b4618043a3cda10b0e369a300c11d07de0b8429787db07d2107c16883850622) (q (ReplayFast.packedGroup 6 0x1c68d40b19dce02c40038009016e3aca3c4c26f04a11e0e36386ac8ceb0484586465d86262b1a2e7c0251b3102c62e780b10a8a3aca2e7cee701620b8475985ab004202da2d5cb0b17160b5a05bc59f1a3502c6773822105c207dc2d58f3910fe052c3bf877705ae1d0c8088fed016202dc0479015025e02641f781cd010116ae0fb81c312be3ce22cfc1f71aed147e1c28350844315542cf82370b56147c110853f0aaa08dc0b08139039a31ec32e8fb6844300240908eab15c622bc8008221062e262a28fc5ab0aaa167c11b82e10a3e3bca11bc2e1046e08ea2d5c59f0aaa16ac11b85cf02c2001c04d8d008b9f155411b85ce8cbb3f043d245cf80123a8a11bc009085207dc7e0877f0f4a3ef40a081c31f6e066411b821702ae1e243c186750f52075c4ca898510060c5c32e45ab8b3e04841708a0b04763ba4170859f0b56173c11d86c5804a36022e7c53b0a9e1f3c1f78ba9039a2d04404423b885207dc2e7823b016e02cc4f045cf83ee10a40908b0509f6173c5834601839a1b122d5c59f0b5610a41fc89950f9e200c40580251dba1e9c30081f71b01180642c81c28b570b842148ef1024207dc60a8da28b3f167c17086010b56002429d85551e7e3b9c7598c1317ee16141f7901c908f3b7440183e28b5718042cf82e11e7e10ac0fd85ab1e8240ac79f8ee703f610ac0908a191ad6304a418c3f91f35180679e83f90b3e18040048f3f1dce3acc29f8bf68c033cf41fc859f05c23cfc2158bab07be200c7738edd172a02c46b4459f8c7618045898477106231dc29d8c170b16167c1f78846982f14ec60b8ed098ef001c79e83f91362202c3d38c7703863edc11f81cd1ace08e46a04c7783ee3c1463b8ea6906300a409082e11e0220c46b64b1396261802423c53b047e211a589c00900520b845898d6d1e0314ec23b80291e020fbc5d481cd16163c1411f858b108d2c2e0908b0a9e0304842bb4b1380122c4a6b6cfa71ada3c02300c601214e3cd22f3c3f903a218941ef85e71f6d17a620f85e8a14f14e48534a1f90161f4450f4a2190161f4451050a78b320e6a7cdc6430f4a1c648088a208c0318047a0480583d61ec60b0909a8d3b119c82746018a7208fc23c87b10a9e3efc7cd859f07de211c2c285368b3f1a0411f84790a9e43b42cf88051016073482287a7221a070c35b81ef0c021a727cdc23f1f360fe4876880b0f4e070c0fb8efa98ef08fc09090ed0b3e202c0e687a70472070c0fb898d1a0d1ec629c87b096e30fe450a47b18f623d943d8823f08f22dc41f783f91ec2211c2c2840296e308fc876880b0f4e070c0fb8eee8f631ec47a0480982422c147ef8c768f631ec4404484797522cfc0e686b70382211c34f47b185c208fc2c386fb07de153c0dc87b1083e429c3408ba90cda199c1118b70a14f0fe478047b18b0e11e409087b090133d0409088089acf3c1476886431f4d1576170855c992b359c64a507f8d8e41fa2bcc6070af123563ed88d4a1330c6478d508f863203b2841c3191802418e3ec87dd1fbe417e8178c1e96e7109c5b94c959f963f0c1868c95027d41261fc8b16a07b0b1412850138012404a32ecba30cb90c7e18f82f8a06b10a481a83410686425a81ac12115920cf427d4a558b32295247dc59911f540c6170852f06722c02814c31913a2215c3e984671fb2224a813c3191eb930e60fb8ee8915f10a417081fb0a3e0bbc7e088570f561e943ec8c390b9f1d0405a80968a3f10a40fd8d69047602dc05988af187108ee214851f07c508863fc90e51006219c76e8429175607ec11d86510c9e02542e784e104421b62584c63f0c6e07343388fb71612193a811c3ef0c7d40760fb8bf3a0123acc2158bf2a03740245fb8eb2a01b06cc8974d6b8efe21b479d8d6b1f79402679f839b1e712dce3de83df1006202c7e187a716e63092802c31902961c422bfc6710afd4006170852f0fb6109c18782ef0a112f1e0fb8bc69feb070c5b9c1cd03762dca3dec4270f7a1c327f7c4550cd93fae2c98f349fcf3cd40118d1a9fc30434088808e9faf1bcc37a869a97db1d148178bec9f93109c1ef4c1783d6305a33fd1770cfe0b427e0c7db20221eac17790e49f7f165c82d4fbb9d7e08e4693498d85c2001c4c64b3f8d0218da441cfdf1106070459f869e95c72b8c0fd85aa9d23058404d4de19e82162c79a4dd59e82161c79d4dd3885211d41c6902685e311dc01482e1201e0bc462c4dcf871a0eba6e6c6c70b6d36fe2158664943328648194ca99952162c74e4d8f86b216fa6c5c1770b81362623b8cdc9b073ffc6b24d7f8d8e44cc35790831afb0b144594d7b8b12385a6bcc5891e3933b62c58e1c8c73181c2be415d8c7205746764c95828a32524bac2e112e935de11c809b1aeb07340a281be9adf16247a84a1988561d0c8088a189adb08fc5834d6b8ba219426b4c42b03f6048458284fb0e823f7c04b80b518712cce2c38b329797161c5e54d678bfe1762389c7131ffd2d9e3638b6722653586363863e9a9b07e47ff4bfd803e33ca110c22117f933b622f868a97ef10ac5fb83de99bf05f41544bf783ee2fda04fc09f0b750bc61788b0099af3bd42c38eee99ab3d5c2c38f5099a700a40128dc8999f3d0c2c58f56898313042db4cbf81d60302589c3f902422c4a65dccbb1ed132f67a685871e8d) (ReplayFast.packedGroup 6 0x1d043be814080f307bc03b8079188901ee0f78077188a073403ccbef0222043439e407783de01dc601807d03ba039403c81a100f6130c1f541a18222043c0868107122501e619d8111021e043403c83e907d62fbc20f84670126421405d40e5980604440878113021a041c07281a1122503965e981df18320474088810b0226043403d807501ca0fa41f588b91146107c2738071008614b45f7883d182a02f60048c4c80fb01dc60181ef039208d403e83e907d6107c2338bef19a22f4a03ec077020e0724601810f021a07bc2088c4d05c201f41f6841f017a186426488a517de30545e946198822313405e82e104722f4c60c811d182a2fba05ec00700122edc11c8c1880fb072411a8c0306760444087810d08ce02f43a98edd17a644ec5f740778c3207241218a3f00fa1ce41f683eb17ce31e410586cf2156043c086879700ee25644b7861b12d91e5e088810d20f2248230cc111021a07740f181c518f20d84248849d0156321457a879700f601d41f489291262082c30c892e8f2f0444087810d122625744b780790d260fa4812897086c307141f5807b01a10cee0128bd280fb043c089810d018e032403e81a18016230a016c2e3029604740048319101e422c18686b10fa63f2c2588fed025e0984445802d03420cec41941a1877a06841b087fb0f2e05b23d1d1150a5a16a43d1477b84461dea540c2e720652966363859122661abc27584bd0945211e4338fc31f96109c0fc8b5f1801080e1018846944b14ec20983eb07d22ea4273869908791cf67db873d011d21de2138876944312f4275852c8f3b07dc3ce48a1804a32fa23dc8a108f611dc23c8f8a88f73e3423d8f8691433a1473e84751cf51cc63988e4f1c9211d472347319db211ec23c8ed28e271cc4389484783b6071a3dcc42b108e025a267c0cb053e072a10bc259042d039e26780e68f5b1eb445044cd899a039a10bc2170f7107860f081c707720722505c3e90a8e115a449cfb70f3e3f2c05748738c7e18dc231822f0d1515e629c85788b8b002408e82e10b891ea629c86070f0b16ec2db827d098e1b3a04ec53501391c4e22a877082a30544097445788ae0c0a34ccaf90c7919d6011835f06950f561ea85b68b570a6412944fb84a60a6406644d990c6418406f4457860a115c1f542859e5a0614772419d823e007c38940fd830a3c7205bc59301fa167c05b800703ee346c2148fc10efe21e47de87451126339c04b83ef00be1fe207ec0b70012001c0fb819d01fa10a443c87450f4e02547db8099039a33fc4118e4281fb293405bc2e1023e03f405b85850a6620ec297902f0fb621fc4e88b4b1d6502de07e9029016d075e1fc8a1e816f0b8405b81210a8a16aa05bc1211b32007c05b415783d62442090c2e101fa07dc08f81211616000c5828b0705ae19d412c8741029605340a782831fc230743dd8a1f0f520fe40eb412181fa07dc0ce8eb31cc2052c43f874b205e073451083ef10b6346c00f8d9881fb0cbc090887302ae03f42c2811f08522754170883b205e1e9c505415788520b8408f88af16162c1c16b84fb0a5e085c34c84d881fb10a409181f7033a21e43a2902f0f4e025404b81411f7a3edc0e18219050a066402c8a250ff2138c07e81570f0a1d9a512c3f91417288c5e3487390e60484299858505c22d2a439c1211e7214fc43983f917ee3ce429f900890e73ce429f812303ee3cf480d83ef17e51d4600f8cfe8ba7107c60541218242174c2c2842905c2047c505883a8ba70484439842905c2174c2e1887903ee047c3a2902f0f4e000c04a80971fc23ef40a08fb7043a0a3c02c8199039e061c3a88bd70f7121ce21481f710f21d1481787a7012a025c7f08fbd02823edc0e1821d051e066412c8c1d10e61c5a2e9c2e10ba610a40fb811f10f21d148178003012e3ef402c8da08ba710a408f88790ba6282e44983ef0a11174e21481f7205e224c7de83ef0ba61fe24f0c02715010106015804093bb0b9456e495f85ca2962491c11f124522be17190328dab0b9436a44fb85ce13ea27fc6f909fd222e1718b7888e71bcc2394831865e32a233bc5990ced0ace37a82b2872300241c847498a76443235fc53b167d18ae2cc8b44810f0edc04340dd8a72037228bc5970d7d11b637a851682433b9c75981210b2e20c46cc846d0856222a090c12105c21d242158d990c5620c4445ca1520111d2609082e11b3211b4315c585144a3cea236c1f705c218ac236801f111508b611681ec89b304841708b050e82000c40581f7016213ec58783df012e0fd41f884d909021d245d1488b87de222a449c1f70e8a1e9c300c0950c023eda315c1f7016211b41f7862a911707dc090888a8c5707dc7308d1b01c2216c03f81cd0c55222e5858601161d208e070807c88db2884809850f0e8a1e9c1dd80951f6e086423647d78132437a110c38f104502c60ce80b108521f5c110831913a2215c7e087d908ee1e943a08c3913b91f5e0ce80b102420b84505823b1dd107ce0128d9e833b02c4214812104420c644e88b6d1316215c4c287d30fb21f742c288af08ce3f643a08fdf131a27740f981f7112600044e887d90e821f5c82a87d3104e0fc418c8357070a360421480eb11160194048819b033a1c141e2855e846f002467f42218162088411b8eec90b304ec6ba81369013)))) (q (q (ReplayFast.packedGroup 6 0x3ac638870712ba00d44ab4c7181d6452c3854c6d870a1e5a62ccbb917aa067463a4c398062146408a81170a42032c2524c1d8b1642ca60ac2cf058e094c08a81170196305260bd1111771305608d8117182a012c5dc4c15859e0b1c1298c470062119c5f88c4f190e30141708007047e1cf45ea4c138b2616fa5d6d015061a0fbc5d640f3829603ca605c83710752fde1af893884ab045408b825501992fce08a811701952fb624d8a3c97970c4c4f34bab9f861fea50cc2e71431240e3e58902974310a443c412b829604aa477c02711dd2e460128a3696f30b8c5af813e96db0e4c2c48d8896bf3f0c3834b458a9a413259fc7d910d61de2589ca73152e017c4fa4ae588ce24061738ae491d7232c475803d12012c3e8058832961b08d40e54b0587de32d257fcfcb0ff52be6004812e84ab126c24f82548c33046c08b91150c32012a572c79507c52b7e16782c7093200c457c82508eb30b8c3ac4ac98f962bfa028c0a100a128f608a8117019928ce08b8119082201fa477c38f10c23f6c1a348ed86da1db208ec11d025d23a6871901480330e3400c48558b22308a3cac00310151aae3558b9c8b63149c29085b084ab447c28c82548eb3000c3ca46798236045c474803d119116d628c8115022e148425080cc875710a42178ccc874b21ac41942dd81121e5a0c5c17d18e1042e18680030fb9028628c852b074e0b1c050911303161d6416a82cf05b231748358c5717aa0eac1d2817718ae0e3c08b811b119204540bf81831772151408588ed06be00ec62783010626222a085c2a918da163c08b811b11922e84293851905aa045408582c70b6a16b448385f90bee09ac25d85510dd61a2c640868f05ba1b0c33c8c82874b0eac1c785c30a32045408b82c700a6258c0bb8bb90b1e00dc51985b50b5a29042fc85f7074a28f21d5c38f02ee046c4778117131e170c28c82c71772163c01b8adf0b6a16b457485f90bee2b941d2c26b0976154415c86eb10aa1a3c8b7418b8eb2146416a811b022e0b3c29582d9058e0e940c5817718ba31d48358bd517722b240c2898f11de00dc16c82c70316146429583a507563172571c519059e14841638ae29603163c3fe4af9822a045c16782c713f6424a571c257094e00c256ec5910ff92b261c6839317b91d663ac82d9059e44440bd4ac7871e0c323acc5b3059e0b643ac817a95670b8c1728ca6823b1f2c3b9407b823a01ea540c11d1fc928de08e8a808e6b047439a455d823a15724eac11d13a928ae08e9030945304745f6498d823a2632513c11d1795286608e8a1892eb04744ba4629823a18a2504c11d1455021608e808485e3047417849dd823a27722d3c11d0b4d280e08e8c1493c304744f0495f823a257a4e2c11d141126de08e8a0292db04748a047c7823a1f1a4aec11d1fa11cae08e872a912f047444b48a7823a229a4acc11d136d24e608e9016915f047445747cd823a1f322bbc11d0aed1b5608e86d48e37047438d492f823a2db22f5c11d0bd5248608e8b0089ab047426a48ad823a403a452c11d1fb9142608e8508875304741d448a3823a316210fc11d043d14a608e8528906b047441a4707823a1c1a381c11d0e051c2e08e870a907b0474582483b823a20ea419c11d1fe104d608e8134903b04747e3452f823a14ba3fdc11d10651f2e08e9032800704740014797823a2b2239dc11d0e751d4e1cc83108e7b04745134505823a14122d9c6190b660d6416c82cf02f61cf408b89c48e7b0b64167817b20ca1cf408d811702321d7c03f88ad07de2e4400e473d85b20b3c0bd90650fa21e9c3e48fc305aa0b3c16c82c720d62fc45e38c468db3047451446cf8a4e045c29081190ebe01fc0f5841c8d2f107403f46198c320dd462e461b88ce08d401846198a4214ac174832f070605dc1ac832f05d2146429582c7222e02841d382a90757315c16a8115059e0b64163811918ea41ac5ea8bf10b120e4c0c283ab127202244ff42db882a106429641d98536095a0acd01121c9047e20d85470c7904760ac90dd023e047475181d905b6071a2d1c3190d2d056608f811d1d4643740ef9067023e168c08e8ea30c3241ac0ac90f68c33047c08e8ea304de151409d460386be1f2a2d1c11f023a3a8c86e9053023e047475190dd052a419a286c3990bb9131e26386ac84e709cc12b450188b611841f444cd88b2168a264cd871b1a0e346c244818662185223ec53f22e5075610781bb03a90cee3e0881d09010c86183832085770c1c1cf42ad8a1a0aec15685010b92180c23e86d8834314c455940e58a9604da05ec0430999024e23b80ba80fb056409b407b9fca28da03bcbef00ee318c0f78c271fc21d0476e87d90efa200c03d8c7918aa05044ca90e50f5631341f7831313ce420460c814b18d501ee0f78fe11dba1e7c03d81cd03c63edc622407b83de01dc6318c2700fa01ec622407d9fc21d043be87d9023e0b9c0858c5503c23ef45e98c19100e1eac02e8313160a0ac405e407b83de01dc6318fe11dba200c03d807d07de439462a407d83de3f8476e879f038608d40dc8889040e0a7c0698c03047e44cc642407b88ce0f8c03cc42918a901de088810d03de01dc622807b00f22fbc03e8c1903a231e420983e9083e024c3a0877d184e21fc5128c6a80fb07bc03d8bef0a8a04e40a28c271fc2) (ReplayFast.packedGroup 6 0x45c1d58235006e42d4163802f17e2311c5838c28806f00dc01c802f18ae0b1c17180030fe60d6405c8467116e317201cc03117da319401c8c5680770e3c85e403797aa00dc12a8bc3178200e65f88429058e00bc57280b8806f00c402885270a32046c08a8117059e0b640508bed017210e4233803b007205ec64f8385007a0b5451a8967006e236a01ec05101ea0c4c08d8119007a0b5413388c085ab0b545f84267822e046448e8037128900f617182c7005e2fc404480030fba0c2a01cc03b058e00bc5f888bf007a015416e80388143014429385190a5602841d388bf07ce015430c803d97e222fc01e80890236045c475403d8236046430d803d04cd00e630d803918ed0f9e08b88ff0cf200e401b898687572fcc01842d58852319201dc03b058f447405c403b805e00ec001880b00a2045c08c8a3311d232aa05cca3d006100ee2b480508063014401d8519059e1484163825705aa00c201dcc0500a2045c08d803b0e4616cc05c83ab07ce15a61738a3319550f9e01d8051022e046c39185b307ce02e41d58bf1005e25b44058a33195610ac1ef83ef21210eae5f88051005e10bc3cb8385193d02e65f883e701d6014408b811b00761c8c2d985690a4e146421e802f022a32dc5e782e3017228cc1d588db006e0db451a43e797e2014408b811b00761c8c2d985990ad2149c28c843d005e2f745f482e3085e000c860887917c500ee01d80a1222900ee0288a330b6600ec1f78ab30ad200bc5f883e7196e32ac6068ca708561f322d9c69718090f9e2b48bf107562acc017883d20160f7c632403b8cca15a42938519087a00ec1f38c57221e2fc45598569005e0eac3838fcb00a20c3c1898302807700ec0284569980a15a402885b10b651a5e0108bb88b6700bc5f885b318e919962a180508b6730a462b892317a916c62a182be8ad30b3c1638255156d129657f880685230e3414842fb86da164c2db42d59466129212aca3300a100ee28c85211466128a017c051022e046c01780338e460284024402f8b6200cc5dc906500a228cc5f885270a320b5408d8115022e0b1c08c8207087200ec12a8089122e00bc45e42558236045c4d1802f11e900ee5f8811b022a045c08c808d1f9e00bc87f40338b6200cc01d4133885e199201dc13300a228cc29385190872095408c811b003a419401d875e8267014451982c705aa0b3c16c8bc517e2149c28c8439178210a42d9403380a22fc416a82cf05b20b1c34b803314662f142148bc08067014401982fb212100ee09980510a962fc401d8429186e15a4647403b80a2152c5f88c330ad2322a019c11b022a045c01d88c30066258201dc11b022a00ec01788d68d2f2ee412a80510a4e146430cca33087116ce0918bf105aa04541638c59177e081c5d981f7142516c660d80051771095608d8115022e236c017896680a301442d8825505aa0b6483281648b6314ac2938051065a046c08c801c80a316cc2d88255022a045c066854d00a242d4627911d182916ce29086cf022e16c45f685b30a4e046429b85410d2d16ce2c986ce84ab1b3c12a85b080a3313c30c80508b631e8c2d8405180a2313c2d98009000e11f45d745b197e21b3c0288375189e16cc2d88009000e2ebc62c8545177e15a45d945b1989e0b8402883590b6122ee18c85048f47301401086cf00a2313c2d985270a3214ac3d18bb8916f0d2c2c58c868d9f014462785210a5618641c145b58826078c31f456983ee216201ec03d1175099e08d81170232186c48a8039116d02e65f8883d0eae02e2028cc4f04ce0024003856900a22b8c5d78bbf01422fc45d981f70a8a2162028c11b022e01422b4c267000e046c08b856900962b8a2b4c5b515be099c003800922221b3c5d7426797e20b3c16c8569182e00ac133893501d622fc0bd86cf0b6a419456f49358b6a15a452a8c0484cf16d42b48a55180a16d42b4826717c62fc449a842918ad24d62b485b50b320d542338c171237008448048d388521e5a2b4c9c10ad20b8488485b1822e046487189388ad302842b485b5022a045c1af8c0f197e27ec2d848bf936a234a30dc1170232246c08d8119126a00d445f40b981d602e430d8c70936b046c08a8117136a258401a88d6936b046c08a8117007a00e44614569a12202844e0898d0fa200842da83ef17ee33342aa82e112720d7c61089b50b222b742b4813697ef26343e8802105c22fdc66082f70632329a666ccb506be317265fc54120fd2b8e0048c588b6b16d460b49c18236045c0288bb88b6b27042da8ae28ad315a42dd4c81800e1b622dac02b138216d462e8c4f06be442c0038c8108ce270462e8c4f06be321c2c5802b221632a61a587f3000e0b840014c8187d631ee1f786d89383313c0038bf1022a045c4e08bed18ca0334233911d18ae30e62148900982b321c63a858714112ade12b8c3893f3153c33749c1980a313c00382e1182a2fc416782c704ae2f5401884670e792556215890091a7046c08a811713f2255401b88d291ff046c08b88ff156e00d44e04c77822e046448a8037126931668328bae982b045408b8235182a032c8328c1b189e002417085190a4200c42539111039607bc6148c7706a6165c62c4c7797e2045408b8235182a032c8328c1b189e002417081c9006244440e6911d08ce0e146028bb917aa)) (q (ReplayFast.packedGroup 6 0x148c21c4be38046228a596cb2d068d2f4e2cc835095c315046b0413b8276419a4f3c14b11e1097622f825d193a071a105d03f06624624105905092af0b9c09a47838b221e0a461c3990ff1129617384a491730b8c29746638a9a230a105c5390a6614c410586628ddb19b4334829b0dd91cee29e8712848b0774122472d8a9604ee0ef813b038d00d60cf80348d2f05dc1bd8cbe84b31a9c12c433f8a6218f2165c2c30596076c129429d86322b545ac410398aa01de03b88b918b601e46318bd3003e00945db8c0309360384066869715bd01de613810d13ce313419f800918322f4c089810318b60e3c030872d0e8201dc14e8bee867f0cfc4ab8bd2867f040c19f8c5a8207279c626810305c62fbc39d841f17c51c1627987048e7701dc4f38c4d02060b8c03c8c63021e043457090c1180632145f48c45161a1cea5f1c111021a2f8a4abc2e3022604344ab4be9821e043411f873a93cf01e41678c62867f0e3c5e9407982222fbc5f8810d18aa02443a087d90f560c4c40389e717d23b74401874500f2313487283e307de0cfc1818c5b0a6621e24f3c11117de2fc40868c5501223b7440187410fb201e462682e70f56201c18990e507c60fbc4f382ff183220cc002833d176e0dbc62d4093821e04340494bf382260434030905d062118662c5861897e331542148bee97db162c1c7861880f32fbc62a807918320444086842901221d0476e87d9100627444ca8c6b100a31e25f4c2e7022204342148be38e0e3b7404840798222043403b8c550852024476e8803132a31e403c8c2718b602dc6228bdd83c6071a03cc00905ce044408688b90e0e3b7403c80909173009c5e9473f87f2021216fc31912b1040e088810d000200240038c19176e2fbc62a8c270206318c05b8429188a02440178edd18f2200c4ca410398aa2f4c5f780770226043414e873f20aa01841c28399020631ca14ec111021a023c0fb90531889040e2cb8111021e044c086904f14f60d4c081848d05be029445c8043122505be2138a6906220b2430e816e835b165415585fd035a0a725edc779012e1d144374bd58a8a04da5e7c4e7094d2f2e1ba8c12853f0a5414f80ca8f470c643d1489383f6224a5e2c3191801056e0ad8136950716245418bc09787148c84445738fb61fc42b94bc1804e162485d47b983f61ee24abc9570e0d09c62c3852e81cf09c406380e6875709b41d54bbf89d20f1c05c4bb988c61a22300c2e70e0d0b1e3a08fdf0c0104ee14a813b027208941634bb388be3fba5cfc54f173d1e563ca83de975f0dfc3c04afb83d6216a4b0c55112c12b961f78bca91f30fac1f48483086602e2114c2290cb623e2571c2b10026020247cc56b11f10d2633983490ff507160e28bf484ef09dc04043db829607e41ed8af895bf033438280d095ab107c62082f6859b0b3416981ec956f0e34546895e95670e141ac8cae947b052c57c4a358fb61c641868fe905e928ce1c288fa8e9f126c3a783ec9443310c3bc4a138c4a20a409a4a0b882232624e0c413193126d664d807e8e9f14cc24d874e9333116c03f498787da1d3e29083ea807b165c1aa900300791a4626e8690806b1d3c01a8fc492c31b742ca85f48e9b16643a64201842204f4100419b8786066a1fec3b5057505561e0855b02a906f6272805f0baa06f2043c08700be0a3c1fe4945876e30c21cfc3b70b9a021c821839e8543092c35a82a1039524e614584e301fd1bae15186ea8e1f16dc89c85ba84330f0c10c43c5a1e21c3c1e24935800e008c49c491d846202823aec26b0eb9245608784bb0e02098a2bac1b50aea433247fc44905d6423247ac02711491d6e34380b88337014c0cd806a8e47138c3ad470585320422349c46504661a22348c6490dad0aee26d82ba89af1bd425684d70d22434a2e4c6f915a9036e26f808d01b5114637c82870b921a4c2708bfe878b0f14391421988a2086438248eb9d3637c40ff8e5891d306146d348db84da0a5c05048d788ea228a461c607194122fe64f8543056e045c47648bd822e0d5245bc2e315fe300240fc1ff085e02521f3c40f07cd1a8635088328c73153429c86388793118c1e480b887fb0ff407f425987ca18fa0eac25903a91f367018e09084e381a3d1caff06191dee17287fb1f9618a419a830c8ee30d6441a476b85b60c0a3afc8a71b491d3624383548e47069c03547138822115a1b0c49d217e0d8451f46cf96ee03ac82c469789da13cc1f646799f7a19de81d80968ccb161c665461b8b2a266230cc475114916ce1c782c885e70c64179445788ae0fa22d4c13f0ad34084188452d8a2e121c05c452b84da0282293c5391d7107863fc8df6805f00bc0f04457805e115a16dc02f05b5148601787128a3300bc3b843e7805e282a04ec02f01390ee60178a20875700bc3bd4381805e0e02185c02f0ced0b7e01785a882f300bc0bc42dd805e43aa16cc02f07710b56017904a859f00bc83e42c7805e42a200ac02f0029099e0178bda84ab00bc57d411b805e207a08cc02f0ed5045e0178ffa822b00bc85840b9805e14b2050c02f05bd01460138002807b00bc1ab913507da0e8c3a64039800e168a01bc0e5213e14fc07a83030b5a15f42c0854f08be18bc117868880670b8417c8fd9026900c62c488a4805f014408b811b0066315c1718031022a) (q (ReplayFast.packedGroup 6 0x164405e823d0d5d032622082d2817b15042c88537019202f400b81af035205cc2a086c70c6e1a0c32085910b6e185c34786530cb619643c1808b065a122c0638bbf014e0e0c1d8811b16fe2d6c5c98269089211ca08dc10d057a25f44de89c71346273c4eb899313b6084422484e30516173423640c9817a005c0b985410d8e18dc34185910b6e1a3c42a86530cb21e0c045832d091603240638bbf0706293c51c896714a628b45288a4507621be427080db8892245205ec5410d8e18dc2c885b7083e0cb411e80170a821b1c31b8c99014e06c40d781a9032a1a0c2c886410b6e185c3478783031e122c24b80c701722efc08d83b1017a196c29b40bd87fe110406d8447056a02f414686911132227438487ff080228c45028a4111be015c2ea82ba888f110408684df011a0b4c58c8a7d16422b2c59a88f716760c1c2ea80530ab6251206dc44101b602f408684df05a62c84565828f167502f605e895a81b7036c15a828d0d221374220889911361c2440b8431080228c41838a40880312cc35e42b594c60af44b840db8882043426f828b05a603ec0448387096a036c15a87be87ff0ffc26f8401011a0a2c07d87670ed21ebc44f869115420804578440193420af459343ff92ca0af452542d38dea12cc169432d802e05cc2a086c70c6e16441f48537065a194c3c143d5858a0f421e7c51b0a460e0a045c08b079e0f521e8c1e30f110cb625f84a30a2a0e0a169c7c10e121af2149c11308862ffa10ec511097e2d9a0f4c08d010d06f6151801482ab084409e8154836b2064223419f8b221b1c0d9825501421acc35786e50dce1b84245819f0a461844345419f8eb618520c7c5910d8e1abc3c184bf09da03242514111897e139c05c408b88c60cb202ac78322661b9c29540178b22150436385b90c6e005c2b38c34802f2b840f18cbf00aa1e0c25f80170b22150436385b907a202e431b8ae1045e1a2c24b82bf0d5e09b46194089939a27a44b7899713520a340de40178a821b1c31b8cbf00aa1e0c2c886af002e0f5c2c885b907a2119428984bf0112128c1ba89b480ab32fc2c885410d8e16e41e8863715c208bc04584bf00a9022e65f85910a821b1c2dc83d1045e44cc136829b0142184c305808b047a2d9a00bc5910a82005c29b408b8a260b4a044c497018e02e4232807e80ab13ac05c86870d060154372860b03d2028202acd7d0c29005e2c885410d8e16e431b8567002e1acc3578653031d005e2a086c70c6e16442dc8567197e0f44570826d03c6005c23282330ca612043c182c5097e02e424b8250802f005c20f83e915c207ac0f1826d0a821b1c31b85910b72159c65f83d1045e07343478055058a0a6c12682990c2a1204897878312821a2c25f82b10a26128c1ba84c3052a02247108dff1c6a38dc70383db1c4d015657081e304da150436386370b2216e42b3822f0142182c04580550f05022e6188250811310fc2318089011a022c4938925122601d44984089922e02f426f8089126624ec49e893f0de60ed448a40bd941e283450b807589b60ed437a891480ab194c345851316cd005e2c885410d8e16e431b8ae1045e07a4088843f002e1e0c899829b0142184c11e868a802f044428184fd087e2b840f48cbf0b22150436385b907a218dc11786170d1e12fc05c84eb09da139c00b8b7f148a2e0435e8537110e159c44a868b0c820a4a00bc3d1087e12fc05c849309ce13b424b8bbf0a0e140c30b868f0892113400b86bd111a223c44888110e6e160c20082e9070600ac4a881b500ea02f449b892b1292230402a819f00d106d64de85710659005e5ad8abb129a01d400b89d9006a2422088cae103c607a46138ae103d6078c0f48cbf0b22150436385b907a218dc11786170d1e30a425f80b90d0e119422c868307d214dc0c786af1862128c61983750b86182c2f184c3036a028413f829902220874134c4b50966276210ec80d07fd0446576811116fe29145c08a9b12962ae40cc826909ca087453a480d901a204c44a88910d7a29447ea8b92986740f430a4c31818e01fa0c7c5910a821b1c2dc818f0bbe35fa614cae103d216442a086c70b7218dc117878322660a6c050860b047a1bba613ccbf0b22150436385b907a218dc570822f0a26309c3c186e705a6184c0504c278a2632fc2c885410d8e16e41e8863715c208bc24b84eb0d5e14dc2b3868b207a120257fc3990b0e2bfc18848bb800e22ea5b7c38d16de2e22253c4e7087a146c2534c2183c6104c04046cf830a1b3a60dc59909320d4222ec36d0a86117447648d585c20c643e388d50a5d306604d800d1ee9305e0f58082951b2a3445c4c158fa220dc3e48fc318270504607cbd915f130360118c0586be20d2601c6810a9e2e7c33686e1040d00de0b08329006d01260708048928340ac4394727885e07fc06b41058d8e041217cc2e3124100fe3938fd9007e0be406a912a92672504046893297ff0f0c3e049299342273c32489d282230434088892897ef091c35742d38dbe1b8c34582d30c290a3e14781bc836b06d40b24bf1815e1f6c45c4bef8466020253ac6f317fd299626d84dd153108ce23282330d1523fe532828d051229d23fbc3bb096223fa3b0c4b1089220943fb876097d306146a7484d9d6e213475e42878de60a1c7e6821685270a4c36b44398a2a) (ReplayFast.packedGroup 6 0x5e40b9827f00e608440d3806880e70acc37a8929080212cc034888f0e12046c43e83c10526233a02ac6c70b2215042db8637008a1a1c35f80a915c208bc00b80b90a6e15ac3c180550dce05cc05e86c70b2215042db8637008a1a1c35f80a901922b8400b827511f6078c128406ba2fa1e1c276878280af0f4c0d88072808f2b842a086c70c6e08bc00b80150b22011435f853722fa01d42b585b70d0e02a406480ff010e01ac02b80b909a2011a02bc6c70b2215042db8637008a1a1c35f80a901922b8400b80ff010e14dc2b5822f22fa01d400a806b0aaa0ec428a836716ce022c3548057171a2bf459a8a5d17360234324828e80af0694089860510ba1edc06285cd00ae0f12035cb5716422ba4483815516e9011e02285410d8e18dc2c885370ad616dc34386bf0152032407f80870aaa011c5ae890b171a2e0c57e8449076a068c02b83210e3a01aa023c6c715c216442a08637045e011435f853722fa01d42b585b70d0e02a406480ff010e155408982b1008d044e47e890911ee23cc183813d0b9a3bfa023c1a5022621743db885320820edc02380c595de2bdc56d84410641011e1db85cd00ae0e74062832f008d045635984eb0d5d044e1db860481ff16442a0856d0a6d02a68be80a881930f1c5df81150f05021e2a086c70c6e011434386bf010e03243c180db89ce10f2064c4f10879021e02285410d8e18dc2c880870ad614da043c5410d8e18dc02286870d7e16442db801715c208bc31c80a9010e0d9c47d80b9092601541ea9132810f1b1c57085910a8218dc11780450d7e18e403a85550b6e005c30b868f0116021c1d883d301b606f408980c9152627c45438a9b154a138c07f40c98192136c26f89ec819305940648a9715522a2c5398b13060e0e7a0b2ca7913de29ac54881e91539044e086811311a1036e04383b1031e011431c854101161b1c57085910c6e08bc35f80750aaa16dc00b86170d1e1abc00a80c711fe066c532816503321bd40d4864912e629dc06d8a78835308f4550419b95262a9c5438a9b154a2a8c15684e101ff11241694087808a18e42a0808b0562063c36385910b6e1afc0548ae10c6e08bc03a86870aaa005c30b868f0172134427584970d5e09ec00a88ff02ca0e0c01581790496066c54989f114da2a8c6d680ff010d066e0cc82b3130619244b94199955e192453e418f808a18e42a086c70b2216dc35f80a915c218dc11780170f0644cc5b3829b0a2a05e405e40a98b220872045c0450d8e16442a085b70f0e0fa40c74075838a2fd414a8208802b0a5c00a404780560e0a022c6c70b2215042db8ae1002e09d431b822f0c2e1a3c022868b04662d1c43985230a2610fc0458199008e0dd447d827b116a066c83a80750b861bbc16280a88337051400e4075840201d44708a8b150e2a2454284bb033501d603a81a907861bd43ae8915111e21f415c8aa309b62a5203ac8e511c601d4473420192f225dc462897b12fa260426d83b502260b4a0d4ca9f154a2a5c55484b50337136c27f41998a821b1c022887315c218dc119822f0d1616442db81990d660d3c023c01705620f3c023807e8333022c2a086c70c6e2b8411780450d16144c14d86ef0bda2d2208dc99d0c9226fa07fc1fb1611031e063827a81171b1c2c886af0f06150431b8ae1045e011434585230a3621cc5a385b7002e022c162817307a2127c05ec2b10705022e36385910d5e1e0c289851b15c2150431b822f04aa022c1ba90a081172b8400b82750151011636385910a8216dc570801704ea18dc341811b017a0114044c3810151011657085410d8e18dc11780170b2216dc341811b017a2c5413a80a10dc21abc126827b0f0612fc5df829911b60eac13f86410c2e1a3c26884e7011605941088199034e02240f5817b008a004c07f86d7113a1cdc43e819b14620f0452e419b811a2b2c58c819b11ed03fe59d808d14c502262208089021e12d40d480ff14c62c0c5cd805f0df20edc39140ff8de61b5c44d889f102e1da4415843107120edc07f8a5c83532c845bd8ae90dae1eb410041a7888210044438895070e1d8c40a86d7034e06a4086808d01fe0b4c218820107122baa0d4c6f512e2297c0d48a42834f1bd459189ab03522cda0ccc2750c2e07ac0bd802b008a004c034890915ee2d6c5c68b2f02ab069c0aa406988020acc44789c71326232c4b389bd0e6e017c0cc83c300d1084613a822f014209fc30b826304d229145bf8b7d164a273c08686f50eba0694108826b1905098e145821104c61b5c4e98af1170e2e1413582010f5e043c2e442639132226c38487af040226441318aee85172ca45088ac5051e2c7a134c275045e028413f861703d605ec015804504d226841598b2684d3023410888d912ca292c52481a7105905961348a9b14f227bc046816484d308f436b8899113e1c243b48401154a29f44fa8b13152e023449c423d954e2abc54c8aab1306110437a81a9876e24520b2caa113de29ac1478a90811715043638637002e16442db8683023602f428a808b00e70114039408b95c215043638637045e164400b827503d605ec0b2837f0116007208dc36706e202e424986df0f0502f600b82c50a821b1c31b86830b2216dc57080bd06fa0ddc05c86df0d5e1e0c24b83d080a7258c4648053131d02f62a086c70c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d441d8fed205e304a1cfc58b10750e7606c877e85031f6c38c8281061d05460a885431a5508de1ce82371336150c2a08d11073e342c6838d0506320e9468989ad19e10eae42188410e3221ac510811e874b33c40a88d030a82150c1018d05001215541d583ef08121a341d243ab85c60fa420f892f075633e45018ce487571d3c1b083aa874b150c682831900120b8c5d88bb50a6614c42e2811f0d62033c3e48fcb16b2107c1f483ed0cce10241dc83a500050eae1bd8d14874b0e141a08d0906ce0d4a1cfcd071a0a0fe400483190f8a33c21cecd1b046e266c42f84370eee209c7f6877f0e3240bc171814b0a82002418c8af9023e158c2b286f90c3a2f24067883a846f08dc4cd438785a61f7211bc2371a010cde00483f9066e1c0a11bc15110be15040f7800902960e1c0e38d331a5a0c6411b876f0f9204bc4bf811f1a621874843829c870f052c0e68af90ede346c11bcfc3027e05f44178fcb0a6614c418c8b59061a15942b1841f070a19c481c85ff0b9a19b42fb8d4a82a314c429987fd02a208dc42f415182a2217a06cc2e5004e1f2a067c7d10fba0c64186830f01b244a408f84db0766033c258844113f90a0620f8c41023d054e013838f021505462a08d2502a214e4690838702a6052c6834153870e05440e8874b19ea07dc6834151870e074429c8d210632054466c811f07de0a040f7815302963402140c1d116c61d2c3cf814b1f960a046854153825e1dbc7e5882f0aca19c433981530a6219b41f48d4885030fa40a9c41f16b105461c381d10a7234843e888370f4e04bc0988151120a2d8c0a5815304b60a040b6878f176a2ec43dd43878a6214cc3fe8cfe870702bc0ff907112310dee2c58d1c832b078c0ca4243884e22e4808910083bb077412143798e9e3efa1adc38f075d0d3e2138878865b061450e905715ad0abe214809684cb082c36e82ab086617cc3048266821f0fec18b82f6821b0cb41ad90ef0f8242543848265055e19f205dc10d021e02ea157c2af04361b0c31342658c4a188413286c2865b1bd437b862086430f641a342fb8f1622c2169d02f106e304a162cbd902810af61bc82fe8223116c08842bb87a6044215cc22b11b50896112822b038d0ad62a0863f0b7e0fbc2d7405d8b1e14e47fe405b870a1a7202cc2e300b219e404b907b0e82017441e405985c601643ee831100be016c4814059a05e0c2402c8fbc856719cc1d2864c84671b7482882bf046619a2156c38d01ed0a8e89a835506e202e214dc16301410a6630e864e85270e8c05c405180a22772147c2e71e6d09ee0fc827a851b03ac3dc428b90921762142c00519d109ee52b8b62811711d4045426b850a365a134c4830171098e0128d9c84a320bc078424b852a071a11ec1e7111108ee18c82f318860c3a119c62d099908761fc85b28423097c228410b85c6042a104c02518e1080652c801483d3105c34c41c58b122dba0dec2e315fd06a601286ce834f0e4c54141a58b16235a0d1c58f0f51067e171823a833716445b340938052024a0ccc029171d065620d8ae2831f124c296417b8492133a0b2ca231365031e2a580c682ab150c17d411f80120bda08dc54d0af104560f1811e822714ec5d4407980f2318a072c2e50bd5036e171862881930b942bb40c783220dfc0bb809b047215d483b80e50a962ce407a82790b7a16fc2c78574818b10a449740bd85ce1e52054ce7503ee395a046c66f0cd21bc421c84f308b202e2045cb0f07c502261e585fc810f11544cc4075882e0052039c72f025901ae221832080d312dc37c87010d85015e3e680571e0610a47874057885610bc77e40559cc2109c7324047804e3c5a022c2e7146e1bfa00bc26707d9005636385410b2218dc00b80150366011429b8567225d011600b80150a822b8413a86c70c6e08bc0d980a100aa0a6c3c1859100a6067c02b8045008d015e570801704ea15043638637045e00540d980a100aa0a6c3c185670d5501562c885410d8e1abc37086e500aa159c29b40558c2a148c345405385460a5c35740458eca15443458b470a36144c0224047802e00542a08ae104ea1b1c31b822f036602840cf85910a6e159c30a851d0a2a148c34586e10cb21e0c022c27503d60fa40bd82d1094500563638ae10b22150431b80450d7e45f42db8687002a045435986af11660b1400b8275011100662788b4e802b01148be86c70d7e164400a80190f0613c45b34019802a15043638637008a1a1c35f80da802b1504363863715c208bc00b85910b6e011435f80a9002a015c8be80750aaa185c347804700aa0ec428a836706f62d9c35480c70032014c4948401111e21f48508255032a18144f289a70c92275a029c6c70b2215042db80450d7e02a400b805722fa01541b3851516ce011c30b805280331b1c2c885410b6e18dc02286870d7e02a40648ae1045e005c02b917d01162d9c03a80ff010e0d6430b806b1de60064029c2bd014e428200cc0191b8a3e747d181850726263a00cc0191f5a377c1c78052803301a46e88589071a008c00c88c91396267c0aa898e80d70acc6a58d131a7e33bc034c1850732263a02ac5410d8e18dc570822f002e16442db80450d0e1afc05480c9002a015c023853722fa01d42b580ff010e185c34780b909a201ac02a84eb0926031c5fc83830056) (ReplayFast.packedGroup 6 0x390c80c88550c0a1b74105841f086609942d2896102fa399c1c385bf1949169629985a50796099c3564387829639841c38b588c170a3c605860a8c0b15c473145bf80121dfc3bb87db0e323fb414e860a8ae339a42c4828f001217ec49044a78a760e6c20987390d461afa1d4c849192908f67288e6d051e199c1d48e631c86129c11e85710d06191c41d87a70b7e0a3c3fd8fc310761e9c302814b1896379c2d0867d1d15191e1478e630d0620ec3d386910b7f39e42d08e9e8ae3398c2b885bf051e11d42c582b10626192c0a5839f12ae20cc8178827201605042b286470df9192e15883131d0e215c6f745bf851e39e47478e9903f2109c423814b09c2200c4f187fa875f162c2df423d8cce129c72183a91cc61a1c0f4823d0c9a0a3c1cf902f1896162c3fd886712ae209c29689bb02fa37bc6f98deb192e19cc1d784271b9e17fc325838511d61b442fc464d851e162c419900b02961934743423d9d3e3a3c74c84270e3e37d20f4c547083604540f181e9047a1a2a20ad081023618e420a8be48d0f0ea429e84a70cce398c34186870d2302141f78bf88d0f113474744a7851e390c1d486670cb2398c2538e951d260e7c0a5902f189637b2253c411208e129c1f446838cf220c22bfc1450afd19f6213884710061bf233cc54316d1199e80383a88cbb0f9c732465b97b204ba2dbc4270b6d196639d8e648ca7200c4f143a98752397a045c28f0b16022a326c4270df9022e213808a8c5b162c2d343a9875239b2304c31900121dec3e343ab86be00ea02ec6390cba01721d4c3ab1cc60ea4728860903de390c31285eb1ccd18263048e4281e720bc73a80f31ce518261478e671cde0e7c41b902f147a07340e38e5d03f218b21d4ce6307560ea4728828f0a7207bc3128e6f073e1fec817884910ce39840a08637028a39a4369838d0bae19342ff8b9887530ea472845c982ce22c2257c28f095d0ea673186090c4a390c1d485c88c6f3ef40a0817d028a45fc06e86d10ce219322e4c28f10761e9c2e443a9851e189441d87fb1f86071c0e6917d07521852304ce630c120a3c31287fb1f8645f430a46258b1639ba304c1f917ba39721d4c28f106e2be409e8e6f1cd239841c683a88757397c1d58e431cc6215431243ab9cda30d43048855075518c61af8be318d20efa1d5ce431ca207bc7328e671cd639840a58319075518b621b8e668c530d7c01188ba8c4f00243074625801239ac30ec3f90c1d18566c18e688c131824736460f9456039436c8343213918263048e508c1b0f5c00a820107de08d43de46099cbe30d4721800910aa18242f1460b9d0e3a2c73981d11479178e2f18e6a8c1321540e381cd1cce3984735814b063214aa302ce750b423a5a2f9c1ff0a5917ae0a5852c8bc7397473385e183f207440a5874a8b970d7c64045c99cd6168472e45bf83f214b22dec41b00290b1e1f782c70fb1031e063858f14dd1136213844c8b6f0dfc59544cf851e20ec09a84cf106e209c1f78ca315f116ce1fc87348b5f1e04194854f0b5a15f200dc1eb0562006c85245838ce21e722bcc72d20cd15de21481f70e2115d621481f7159d15c619482b08adb4324600456b8a96418c2a58b7315ca30022b4c399030a16a214cc42b03fe312c478877f0efa4044435829918fd156e14781f915921f2c0e6877f110a244228fc6710a3d14b61478aac8a170a3c285452b985e44c457c451f9f96147a290c28f11721fec3ed851f9f860c3c88c81408a3b183c050432b865618342c0450783de2f72281c28f16be3ffa193c11b0cc619c443a4325864e0c9222fc5510dba40fc22f82e089ff0a3c4f1852e89fb050418c86308497092c0e444f3884e0fbc05e43fd88860ff2278c58b08ea2f8a277c26d04a5139614789ba886307dc27043fd89b60c1c1fe85cb0861030e37b81d1039e030a270c5690281137e0e884131cd513766b2838f1cc513466a78e0f071e3842267c28f16a913361f780c88743073401f419b8f0613d40cd42e5851e0b921a8cbdd1d790b961fc8a1285c3199c503866e851f0b8414742e391f212341f542938b2e0d441d0829285c30b8417182e51e4912ee35b85b684fb08fc0e04119a06e104408c82fe82ab150c2c98155056e09f42dd44b78b7616dc13ec27d0155120e6cd81851dd109a6134835488cb120c5f343e58b2e0d4c1aa83a104d10b9620882e516710b9e2088b3885cb0b9c1f2903705c2119417242e785ce11961b68464896b3c5450d8e60896714cc38944a38a621c4a05fc0bf01050c9619280b88917387c6d580eb1ce51206233851e88db12145f342e585ca3c9a173c2e505ce3d0a1f2c3e5051f0b8c147445589ce13bc1a843e588aa0f94232c2e305c23c9222dc5b70bc214da1f2c36d0a86164c18283e50a410dde1bb83250ed9115617182e505c20b3c7c0445189520cea226c50916c222da223c54b0e25103e2078014813b126c04e443f9b3a25b47324439839609b40e34269891a09a2200c36d1e510dc61b8836701710fee1fd80250d8a36546ce83ff816e353a1fdce5d1bca399405b8e50877b0c6451a4069877a01a20d7c1af12390f563d58b6121c90f464538878879f109c43043c5804a339214dc14b07490896112829a878307fc2178b3f16b10ee641b902f0296303c21b43ab8ce60eac2b243a585c2)) (q (ReplayFast.packedGroup 6 0x137e11a8200875f0ebc72843358b120cd21d7c0f300aa017472183331cce0ebc1edc5511cd10ebe2988e6d1cc23994213825d1cd61c7c6f2425d8d8e005412e8fd28667390c73185890eb6052c34c8fc3128e359217ac535201620fa079c3db1cc60174079855110621d6c29882f51caa39641c6872f0e610bd61ed8e6300ba03cc2a888310eb6390c73086090c8d03ce73183db01e60bd42c58e5a85eb03cc3ad805d0a62398c398875d1cc103ce3ad8e4307b6015402e85311cc60bd438980f31d423a34741858b0c1103ce0a580f31d0a0ebc73840f38296002407981f90bd6162c747831909fa310c38842f580ba14c4389875b1c86052c1ed8e6305ea162c7508e8f1d0a0c643928df485eb052c34c8fc3074a3a0c6258de881e700240a58e771ce603cc18c876f0f921a6417a86bb066600b21edce6300ba390c30f80550c8e394472e8e67001217242a88e6d0bc60f6c26f80148c3f01743238e6300ba187c2a88e430eb61724728475b80aa399a30fc05d0c3e191e298875a8c3f398472180551cc6191c30f8e668ebb0c6429787db158e358a30fce6d1cd619cc72883190012052c1d285650c3e210a323ce431cc201547338e510632052c323475b8e26397a3a5c42701ad1cc63898e528d9b06143ea45718b6a1ce466186cd179d128e209801480ab01742a78e6d1cc601742a684a31cc20e7c73480550721128e02e84a31cc601747218e5f0a9a15c2376c02319f51a961c78a68890b10441f49047086a10cc2428267064a0af2350c41107d2411c20f846703891a0e21389008cdf2f3445c466d83a2142a32ec0050c0919360e8811c8c7f402c351462d8d161e92312cacd114917163cb8acd070d11ee18c800914fe042c1998504872317a45c4429b870a0c4c19341d9957a1a6202ec05d1ca102a62a3905a80bb0a6c73181d900ba0e44721862501521a647e182739cba21fc6f240a99c963a5c74c8e7503a2162c28580a91bdd08f67e18fcb0dba16540a0813f03de05f482889a50bf901762e281d91cc608f402e829b08f6399c72186790a8e09ca23dc5470a6e16145d28e671c861a647e58fc31cc2397443f862d1be1092e417869883b30a6c02e823d1cc6092c8038e671c86052c341852d03de072c21c820303b2432a139c683029609ca125c05d0c9a092a139c6990d4614b4417900b03de09cc04286fd07de107c181847b0cd909ce7478df5066a3a72125c5470836078c8ba824b04e618fa32cc37f167119362a3860b0a6d18b65c484291bc9182e2a3841b03c61a948ba45e99f961a622e2c05d0cba399414d823d0816017222bc18509c9102e2a1837708ae102c20280b9086a4314170c4eb05c10e46803805c870f0d343f686be85370a6c02e90071cc61a447374335871a129214dc65900b9075637681ca80bb0e1c2f4805d0536075419a8e451cfe39c474089691bd10cd6731862d001219341c8858b12ae1aac3058fd906121cbc19a90d88723052c73c8e9f1d1e0fe40e885c5072107561c3829b00ba398c0ea8e451d0a39fc738858b0d323f0c43f8de888f70c4c46341d5847a17a41c3805d1cc6390c737858b08ea255c3518fed2016399c0a58a3d0d761bf420f82610296162c29787f10cea1a647e18617194a14b40cb81ef02da19bc3c886d120e60754350429b80ba0e1c2f483d7047a398c14d8e4508f63a1473f858b0d46402c34c8fc3086e1bf40f7841f0cde1b4458686a08c5b0f5c7318e4f0e6218b4726429b80ba0e1c731829b1c85017602e8e5e8e6f009c5f64645a0162e5c44145e98bd2397a30acfd9026917a61c38e4300ba399473186250bd218545a4860b1cce0c64140852e8c2b172473345e99cc60a6e312829b1ccd17260a58e611cd20c641c6830d005a20843e942058d161dfa02ec23d070e390c29c805d2312398c31281351fda1a6410280091cba39ac3a58644840b1a0431286991f963f0c7308e690c2a17a45c4405d847a0e1c72185391cc6189439b875b0c0e163c09a8fed1fb217240e381c903de08142968257028a09bc02e45c9839a1724265475b9cc6189434c83a50e973f0c7308e690c2a0e3409e83a88e6f08f41c387368e7b000c3e84737a2ea078c5ee8749040a09ca1c3c3871cbd14860f785208e6b0ea434c45c5863200242e283330d6117162e2860a8c9b187474b439f8b1239a21c3c3870c9a390a147c28f073d10fe147843e8e5f0a3c3d1411d851e0472159c28f05651cb61478baa866f0a3c19b4051851e0142138c28f04e10d2614783488e470a3c49a46a1851e1a82332c28f0cc91c761478ac884130a3c104407b851e01ea385c28f15011c26147873c8e0f0a3c81a4703851e2c2a37dc28f0df50676147819c8e030a3c51446ff851e289a37cc28f160d1bde1478b4a8deb0a3c55f46f1851e280a377c28f11b91b9e147896c8daf0a3c4ae443b851e10ea16bc28f05ad087e147821e8a530a3c29446cf851e1c1a361c28f0e051afe147870a8d7b0a3c41e46ab851e20ea351c28f106504d614781348d3b0a3c40e452f851e14ba34cc28f0ff51a2e14787ca80070a3c0014687851e2cc2333c28f1ff1193673186270c970fbc1fc80151cd50e1e1c38e648c8f005460a83ef023d0e1e1c38e5e8c0b0a3c49045bf8dba082c132841f08660e142d485a502fa25821c3c23d186a) (q (ReplayFast.packedGroup 6 0x75c70d84031c311c5e0048e0c8c67229c6a74233804a08cc78945e583ae229c02042b78a860db415b8c9f08ce0e145d6458d83f21c722b3c30b1e5113ce1cd8f54898f3cac789887f1c1908ce3c38f2a83e31544119410b869e40bc62540f18fb640443c84077885203ac454406780ce13cc3c780771b2e178c6ca8ce71b3e00140a5811d03a216f46d140778f1e13cc0338337021601dc3ca80050a8603c4389856681e303c424c8b4107d6154c1b68405098d01de2f1868f065e01dc78983451a323144795868b0e62052c3b9807b15822de4302828903e2065c0b5858c82170cdc03384f30f1e17940858d171a42052c38b8d230c66151c692896919e518ce2cc8633057e349a38bc399065a33ca2c6c58d0e2d17962f18f13068a3cac2f286cf0296211c1f08f308f1f13cc033878f0bc6365c6738d9f0f4612046ce47a3800a1e1a3cec49305251e562408d1e8f1f22fc3c744818932411a085c543000a178c184880b0b320db4476830506260fbc085848120291e467e48b6118011e3e27985e300ce0d1468c8f2b029601ec3b2cbd90239192631d8f3089e7019c27986491b2e1cec6ce464989e6178c03383370c9200141a287638e76347a3a6c399030a2ac2324c6491e5212641f6841f0f2e0e648be8f2c8bb70c4c3b644f38bc6019c19b85db09e61a4e0028ce689e7178c2ed859909e644846cb44f38bc6176c6cb8da509e62fe22edc63b0bb60d14324c32911d9176e2cc917d06120d3c3a64581885e0cca0d0c1ff123103c668f8f191eaa36747a781f9029601ea033c0670342178c004833701e20ad42b3cd9d1e9e052c2f186cf0e623d441f0c551047903c60048337056a00247aa8f4f02960c6418486cf108a03c2033c63b0342178c004833700ce367415ac49907d60fbc1f6841f0f2e0ad436c43ad9e323d542d08f52856b0e141ac8c1a83673c647aa8d4d1ea1019e61a854d0342178c00483370ace0c2c7aa8f510d9e1ca4457877f061221443ee89470732140c0c2814506220c3403186490626019c2ed801d0bfe1a4c2c041a18b320f841d681a10bc6002451b87731b3e052c15a8a3c83431d8c1d683e1066e178c00483090fa2202c51b88650f4a1b3c0d088550366179c4bf8f1a83673d6c0d984d7829608f20d0c763075a0f8419b85e300120c242cc8551031a06840eb81b39eb61cc47b041a180ee002418487d1101628dc42786170d8e00541f786f1023e0d6418c8315062e32fc0d08f1b1eb2059c0d985ff0732061436b912f0bb6405457481cf09ad1d8e1d683e1066e178c00483090d9e1f4440583370ec60fbc1fc80151eb63c7c4238f668ec73f24813811e8c6f07e431b474d9ec6248c70d45678a62002400a86c707de1bc41ac8cbf0342059c2b38b530dad0f862f1848b02960eb46cf83ad066e178c245814b00120c2440583e116822b444ca8e1487c30cdc2f180090612122c0a583ad001216640eb8f5b002a1b1c1f786f106b20d4c65f900d03410e861d086d6875b0cdc2f18009061230d48be854f075a0f842a787dd0b32075c3b1835306aa1d341c28493191202e47d986110d8e06823b1c54f0b320dc424985ed06ae3ecc1c28c8887c3178c004830910160f843538fc91b491a9e1f783f9002a368a1f0c00906121f7449183991912386a1d6cc350a9e45f42f18009061216642918513075a075c1ab835307c2119c1ac86d907de00543418fb287c345f42898523075a30d42a785e300120c242cc81d706ae0d4c23383590db20fbc00a8da312460f8471f45e59e5a365c3988f2a856b179400485e3146e000c08e87730fa2073409681670d8e0ad22f1c021004a339a245c0090d4d0cde19b80090ec90cde3c887630916178c3c790071e4a3c540e885cf066e3ce23c8c48b10aa3cf23c7c7630f12178a08bc36f198a0d5429e811706011d8e2f1848b0b3215545a08b650b9e285400181d71e49122e24587630f17001468d4769862630ba3b1c7630ecb22fc792476389161d8c0108d1a8ec7178c001859903ae287c329c3ef0ec9122e2cc87690bc6122c32987630f13173c79c878782961a9e51b811d0efe0b12329c5e30ca6122c2e785c30a6216648bb837505a2124c1d686110b7606840b386a703921dee0e686d689171664245876980121d747924765802a3cf2245c48b0ec63c5479d85510b9e28dc3bf8f390296314c79f47638a9a3cea245c48b0ca73ce43988d98891716643ae854f05a20e1424586528ebb14c4530836f117a3312245c3d7014e0fec3678edd09161d6e0588e0e89173df42458c088e63009437a4503804a140a378c0250db1194e7b68e23065a36d22f6c59906ae153c2a6819a898f12642cc8c1b052617b426346479f063db47c289691c45187e10281408bc70c2c79b44df999204d21edc0091e510d1600480051a310cce0ff86f080ab09cc02a805d0a62398c2c485c91cc20e341998e5b08ea395c4af87db0fe24044186834521a21cbc189835907de0bf4729427384e639421d7c427108e07e432984e084e703cc731805d075e09cc3ad8e4309be39740a58e6507b60e7c2a88e6d04f6183473543db8d32211c1ed8e6c89bf09cc3ad805d01e60ebc721814b1ce63a242a88e8d04f63a2c629877d1fbe137c386427384e639422e4c0f31cc909ce7218e63075e1d6c4ee902f04e5) (ReplayFast.packedGroup 6 0x383216fc591114e202c16f8f4906e6448479383d1932a38421b9cf49114e202c3ee8f4b084e32241878a8f07320c4c79384151e8d0b7e00a83ef1f923d2c2a7885481931a2c064405f80be3cda064c77f05bd017e6cc805f00ce032216fc14b05bd032679a80c906fe0dca064cf35004a1af480580c907de005479e89b11e490e8678b8f4b0b423d221b9c4cd167101ae0a58f4480bf3cdc02f8067024201ac6758a370006210c3f985431a6e2db469d82bf1a7e03241f780151a7a2d141818d3906261b02035cd9900be019c03542df8eca050216ac14b18a50ad637a8f4480d7048400187f30e16210c3d2877f0a863cd45b682b505aa01ac16f80c907de0dcc32181d1023a052c71843739ef23ddc15f814b1efa1da418142df9ef63e847cf82bf0296314c7d242d582423cd43c482b580061fcc5b68543050f2d1479d4263a0563cb20ddc5890c09017e02f8f24836b3e447b9887f1c59063e0a5864c82d3162422b40c187421b0a05dc1f91a9a314c3868c250ca2051c143405f80ce063c79b81210d7a402c02f8d37136234f4035c4cd0029017e09086bd0eae02ec00187f320161a2c3bf87731e6a0d7c33a87230a0a0d1c2c483f107ea0ed427f84db00d6122c08e86bb027e09840b4805f02822f7c144820f0369017e05d807b0512083c02f87c3018206ec646406b89b60ed41898145029601ac3f18825195a18e4658418f80ce3cdc23b8f34824300a40128a3a812321ac19340678616019a03bc0070c09019e03380771d6d019e185807700ce024455a8e64812301dc0488121093e23ec52a82d508010486033809100ee39942408e5e812301dc004809111f6295424f826305aa367478c8d1f1c2607dc385877f0f4a10dc3218f4f05be3d4a048c06700ee0244732800919f6359400f82b48123019c730407781222ad403b8e43117e01dc09080091cbd048603b80911cc235940908e691bca10a402c81ef03fe063c7364121812201dc72f83990b3245dc32584670d62407c090436986461f843b3409180ee02441b483d106e623ec1c28eaf1bee0b1e21481f7100e0b1c3fc43fb83ee2d421e8c0911d650dce03b80911c850da61318e4286a3142c094852c82df07e40b742df8b3217b45ce41fd8b760c4c608409183fa045c0fe826301220b7a19bc1f708522d4216fcd171a3202dc67941fd80ee33ec048c1fd14aa0db40fe88fb05be024419b801f07fe365a19bc005070a1e5c21481b9066e3854345877f11160c642634337800a0e143cb8429084e166429c839b1c350b7e04881fd04c60b7c00f8d9484c7127c47d859904c50b7e47d8385093e00142cc87970852098c70541fd83fa024400280771aca0aae00f800310161f7415b41fd800a024403b8e5f1aca007c001880b0fa216643258fc9023e048673683191cce24b41cd4091812201dc730811786da2952048cf25012207f42cc8009024200246aa811719e907f604881fd093e23ec2cc8f1304c7093c13184f50d6907f600481fc84c742fc1278af501a507f66cc8d1b022f007c52a83590b32000c36c81d70ca50246730807787ae098c08b80770121063e2cc82bf20a215ec22c818f06aa0dcc28c407780ce166403b8df6827b35cc0038ce2816722e480887db084e07f2048c0671ae202cc08b806705be3b1404888bf1d8502460338ec7004a0c646fc842901d627444c283830fa61f6476588270e82025c04884530abe15942ff813d129e0e141cc82ab1d910b7e16f8067117e3ac216fc0b3022e019c75b80671d720c646fb842901d627444c287d906a21d0443840b380ce35c408b80671d6e166403385551bee03ac0598ebf0a4e0e6a131c0671ae108ce075891e833f0db44768b3906260fbc4c58df6822f019c759407f83fe10bc270406786160cdc033807f033e045c0048368822f36741318309022e166416f82331c25045e2cc811707b616641318d9d0d161dfc3d283d108063d4c3218e1287a306e41d6c3ad205606ca0cfc07f0616067c1b4c8bf1e51067e03f830b04c6067c19b859900120c2416fc8cd1e9d08ce2c082630d9e16647948f4f03e23d543ae84d6833f01fc0338599022e159c03f8337061608cc0cf8f1900122d141228d9d004a225c367877f0e520b7c0be85811eaa080c893851d12c10b7e56b8b771f7a0e147aa81ef0add08ce1858009033e07c66ce89231ea1067e1858e12821719842b240b3869e1d145ca407f8b320cdc03f80b3033e07dc2148879205e1e9c0a081291f6d02ce45f80b3066d02fe1f783d9017d02ce2cc87311c2a38346a78009114e233203fc8bf00ce0cdc059836900fe002421485991b2e3c4c795814b021615a47988f2d05a20e1427081ef03e2071a03fc23307ae029c03f83fb05be3c6a03fc42900fe20dc3738d9f200a2f6451e436981660cdc38b863306d208ce1198d9686d316644668e148167019c19b85990e6202cc1b480091e6214e41cd4369885216641b483d11b2d0da62cc836903ae01fc78f84031e410da62cc875f0dce0e6c20185e51b4501fe2cc87dd0fa2075c403838506a60d5c1ac837306d2119c2498cb501720fbc052808100fe078c06a82091b4502ce214834f03fe1d148178919012e3ef46cb817d00122864184886d0a5e02cc328901f0da217441c28da10a9a17f2398c5990e2e18cc1a78e0d0b32)))) (q (q (ReplayFast.packedGroup 6 0xd4012805f00ce1b3c79a83fd056a3d1c03583da87fb009435e8fdf00ce0f6c253828687b738442c08f4a850f38443218f4882030d6459640a786be2cb41a3841f0fd20fa47ec8b04806b017c01a80a700120eba053c05f020200d405382871e3601cc1d7c2cf1e2501ce0a5838f063200b40398ac6850f382c491917d1e39029e0338f17006b040402f806708da00d40048287071e0ebc0538411208e0fa4233848f083e23bc1b9c32517d5029e053810700ce383479580eb02960dcc1c58f310b7e0afa1d7c38f014e041c39d8e0d01d645f41b9438b885e07fc83d43738326063413589fe850f00d4002800900be019c1438372866710bc19943739e4e34747a28e1107ce104424280eb1e920fa47a5841f066707fc5ed42878e763c9a01ac05f050e00d41c7802501921e5c2e28e15083e16242c083e919863d6422f8f5c806b0e3c01283090d7a1b3c3cb85c50fe61d5c394841f07d20fb4204846704ce0d1c1d8831b01d622841048061046a12e40e480350ef50c6e8be8d7a850f019c143802501923d12143d17d1c22248c7a34101820207a6004805f03530b3c7924115883e0cca080c101004a3c540648f388203019c79a85551c1e2cf42c8839b050e3cfc1c981a880bf04046ce81150202017c03381e90452001400480011b3611dc6738bd700f22ebc6cf814b047a0c6c452896909a108f639983af0a860afc6d242298012365a08ac10100be0014004800100ce07a46cb823d1b36045423b82291146229434c86a3115a0d641c2838d1f8620bc80583ef13be218c182842707fa14c42998d57029632942b1817d0bfe17dc6ac431b9146229434c88ad07660e2c7e584b10fee0c3c210908c84531ccc6738da31b3e150c0c8918902960c4c2b68da4822b365408a860b17ba0ac4114844a847b2ebc67341e9820236620d3c0671b35049e07589428203019c02f8127020200247948f43034e0e3c11e8f5105fa07a418d423d865a384a080c05f024e0f6c080823d063716c47aa423d824e069c033805f07b63d0c08082fd03d30e3c7a7814b00fe384a080c127034e019c0c6819303d23d0c1c780a71eaa3c647a891271c260614080879884673d547a8854f06e507a67a881b38e4e384a0d3cf37024f017c0d9812708ee0a341c7901f034e019c11e8e170b62386a093c06700be06cc11e8127035a165402f806700f207a47a580a922423d247a289691c2107a662f8009084e07c41f183df08e211a41f78bf91e8a052c43b827b063506b67a38399065a3842093c06700be06cc11e812703d2165478b8f4b0406154436e80a9224210048658e1103de08cc0d641e9824e019c02f81b3047a109c320859500ce3c5c8c08f4503d23d2438f8e10824f019c02f81b3047a064c0c683ff1e8e3d2c2008569028a052c0938f450e9a14f42d74401885238421ffc0671e8e1c9c708423d801208f41c78477212e3832146c38f212d07c640587a710063f0c6298129184906ce04981f10366017c0048f25051a154433c428d88ee3c5479f828d1c1d0e860048f1285ab34bc6a28d4712d233da0d9c1b303e2154433c805f04bb0024792423d80123c9a0d9c05f03e2024c11e805f0012001423b8f250a863ce479f8d1b0366052c1bf81911e7a0c1418983ef185e40548088842847b165400491811e4907c60498f3b034f11dc5b68185072616243f587f1034e212429485d88127019c79a405f8126017c6ce41b38a82097202fc1f10366017c03380931e86334c16a86cf0c821a3c78c8f4f080608f216acf4319a6135420f86bd1fbe19043478f19047a1b748288b9f03de2d8c7a9423d82a6135422186cf0e520c24428838f1ade3d444e289af030a0e820f8c1b300be019c0498f4319a603247a781530626334c367854f03e208f40a2863883e307c470942318ae614ba100c63902360514118868907fe04fa0d9c20100ce024c66986cf1f8606cc7a78f1905aa3d520d9ccd303650ffe5e18cde874301942ee83bb08d611ca0d9c68b03663c642008f5483671b3c7e181b28403019c0498cd3040203247a7420180be019c0498f4319a6080217ec59523010b7e0c2838f1f963f0c42488611fe63ffa100c30910a23d5426a838f22fa35bc7a881851fe6140a0c7c54f220903966eb8db1031e3772049c05f0126019c6cd871b1a9d024e02f8067004a225c45386cf0ee61e943ee87f305be024c10084d5071e0f3c0a9847716da0ffc20f8313068e0d6407283ef05d60e8400a82fd08a6115c2a8823d20a2052c0f78b631f21115e7c786551f29114e7b884031edd0e8679882fd8a860bf2100c06707420802201c14b07c10e8601286cf056a3d1c035c55100d608f2100c68f00f23d2c1d08f168127019c02f80250d7a1d5c45387f30fba080426a838f079e054c23b8b6d01260ffc21283470b0a039417583ef07760d6418984032242314479687610c0e14e4015870f12c1100e798853905f9080616f8200880321b43bf86368743225c43687a50efe0094213868308e202ea100c8a71016225c43287a5014e164478b82011e920e842a791210bce3c9a100c60d04021b1c7a5823515e61d221ffc47713890b7e01280c905be3d1426a84291c290ea61cc8373830a0ea216fc539114e1fcc01282df09aa0e3c0a9847708523624189834706b203941f782eb05fa) (ReplayFast.packedGroup 6 0x23c68d406d804e2edc5dd868f07ae346c26a81530c1e109418a876100f1017e033801704e6007402f801f00da3c941c784d5083e30ec794808d91a63832036c067002e09cc00e805f003e000c3e8868f06be336c36c83ef193201b403cc0790892000c3f9838f09aa0c541a384d307b212a423f8c67103501b61af801d0182383c381812505ad017e38587a500be01347a1405f93820a1a026cf351c2200d60fb806a803b00746ca8067002e09cc02f801d0069003e0c8837f001e012a01ac3a100123c5c01a8baf1e36052c0708e0b1e2a0e3c1d7807f1e323c84214828d0b52138423380fd03de03342a886dd011900d60028d16803b017c0028067002e09cc00e824f217e0394673401d80ce005c1398a3f217e07bc0e6805f003a052c0a0877f0eee1f6c7f6812b02ce001401a806d06c2013468f8d1b071e201c679406d849e42fc0728d1c806b28fc85f8223068a0914070804902f601bc050401d80ce005c139805f000a007401a404d83220dfc007804c806b093c85f80e51a410076033801704e6017c1b080350b22019c00b827306c2050c8c0912100da007479b406d947e42fc2c8822303de029c036828d041a119c1504143849e42fc0728344806b42fc0f78005028600247a18f271e6a00d429e817f968a3d1a0a1c24f217e3514072cbbd1efe125c57a405f828636540a180e500be019c00b827302fe3c6c0da82051e323c8461d841f03763c7c38f8e0a8377103c0f441b59e36052c6bc80fd09c905fe0728143036a06ec0bf82058aa219e40f4cf1300e63c520ddc14300be3c6a0dac05f01ca050c78d814b1e4206d478f82991c1506d600a8f1507de0e3c8b8417f81fa0e74652414380be019c00b8273217e07bc51f81cd13ce367c033801704e628fc85f81ef039a0d844f38f4f00ce005c13990bf03de28fc0e689e7028601ac70a4143802e019c13990bf03de28fc0e689e71e71039602f80671e2e019c00b8273217e07bc51f81cd13ce3d1202fc0e500be14e45a28142821b0d74086414382863652029c5910d8e014a0a1c0271af21812072d17d00be0394033801704e60d840a18d9d01ca019c3998da1071a12946a7414380be03946cc4111884e0872087c5e9079d03968be801700ce09cc0728361021e007629c85911ea20074279410f8a7216441c7802700ce09cc469839b00db42fc0f7810f084e01b47b1410f81ae385a080c4271c350396033801704e642fc29c8b4503de029e79d806d8b121cb47ff405f80ce005c139805f06c23c5a02fc0671b36019c78b809300ce3d0c033801704e615544dc90bf168a017a035c42900b1017e0f78f47006b100406b4031871a00c200bc01700be00d400482cf1b2d00d601a801700be019c0538d9b00da00a404784a300d6039415f8101041501b6033805f002e00d46cd8029014e01b2080c265083e31b2053c73b1b3600a4088808f0d161e9408080a7205636e2080c6cf1dba000c3e8868b10da1dfc04781010946043a088cd9b00521cec088808f22fa36e2088cd9b00520224047868b00061b3c3bf886d0fa23b74080810fa2fa1a3c6ee810f186a153c6ef8c4b03fe10bc40f81490ca2025c5d18bfb1fa904068be8d58819310bc38f40a79aa636a43218dba811f0e342c485c480db03246cf403583d2005c033803500da023a035c0a700d61a2c16b87a50296190c6ec40a79aa2355c6ae85e11ab5023e6d58dbd1b8200a40a582d71aa9022639c8cc30a8245d40f18258806b01b400b8067006a36f2036c01700ce36f4014917d0376370a035cdb31b5e35440a58043840a312a01ac0290192370200ec58905be1a6200bc02500be00d400e846d0086002400b806d071e023c0358411208e0fa4233848f083e0dcc596406b871e022407581f700d641ec20f83e91986029c22f8f8f12d23e52053cf9312d23e62044c38f08da38a4717814b014e107c21a84330ad216a405c8e2b02fa165436e855101122582053c3e907da330c22f846713c238aa047c38f004a19040938e0d0822411c1f48be108ce107c080406d80be00d400e8043002e00241678e2301d607dc0dc86471f06330c43f841f0ced005e0028009004a155439d808f071e029c08880eb03ee01ac83d841f08460fa466183ef0812005c1d8817f02821dfc3ed8143158e1c84036417f80120514094863b1f2e3e642c1832a82231cec70640a7871e049c706408f8e760972021c01d006a06e4012805f0d7a1b3c3458fdf1f861dcc021808f071e13542e2841f0b120fa4661903702fe029c22b81b508be190c71740a789aa107c1f6846707d200941c785c50b1201cc05381111c7a117c71c417f804a1b3c7e186bd1fbe07e42c08b63086e38ea047c05f006a007402180250d9e3f0c79c887f1c1d010e01286bd0e8210ec3f985550e76010c1c784d502a6171420f84430b120fa41f6840908ce099c1a383b102fe0d7c19187e7163a086407581f7011e459c16b4219a2fa38aa0bfc025071e171418d811182a60e3c01286cf0e521af43a080eb03ee1cac047870300c205fc10c406b87260cb2021c0250d9e3f0c35e8fdf0086190c50e8f3b20563cf2021c0250636181200ec0350372017c033846d00d600240028f270822411c389873b0a8e0fa424782d5064a121417f82bd087a044404382770102010c115801c80d7)) (q (ReplayFast.packedGroup 6 0x1de2132c49b130d098e316870c84bb06142c384e484b7009411f86f884b3126c39c424f804a366a122cdfd002e3812120c72d1a9908f675280051a0908de0fc852d1716142a09ec13d00120a12119c1f910b108ae0038d00845307e41a842198c2a0bda10bc1e5213508362c58f32840b16242c58f648403162c7b541f18826216a0f4c58b1d81073e36a828e8377151409d41b58046009c67341ab804e365a0d3c54117ba078c33d41998b163bd20c3c58b1ebd060e2c58f2282ff1014134416d8b1e116a0aac5410ae1054e158841482a30db40aa4143868a2622095c5930545049601486ec8037006c0ab41058b22041208fc58b033104762a085b481f706ac15c40178246005a01fc007007d03c6075838a819f019c75a40c18aae0fbc3fc40bb802e3ada04cc2652311024e4568b6b1145023e2138f20811b0d642ed407995b209ca036c5891e59018e2c48390809b40447e44035804633ca00cc6ad00321aca015c0030fe60d7c33a8c690db100761ac84ba802f019c00b82730056007401a804f045100d600e86930055007601a8067002e09cc015801d009e00145058d1e803b0074015806300ce005c139804d006a013c0028009000206e43478d1d00da3484693814b02d2348c0a882be80c700d40158067002e09cc3c5804f81c2003a01ac035005600140048067002e018c1394035803a00d4026802b00120004033801704e61a3c0278f2700da3c9c1c78f2b1e62052c07081691e5a16542a886dd00f205f44b085fd07960e9c24b90da80f30cdc706406d871e109c1e7901f17e61f643ee846f1fbe21ac81780ba809f0d14015404d805600740338017009a013c0368005175e1d8a036cbaf00ca0e3c036853d000a0004693839b0f0216143b8406d884e32243ed809280cb001468e404f8056019c00b8273009e001400480639a320394794404f80ce005c139802b0012013400e8649000a00240dc81f103f2109c7e480d707c60fbc2338d191586216c13182cc809b013401a853d0e263cda026c035011a007401581f117f20fbc63f8e0e806b0974015c01d00ce005c139802b006a013c026806314163672031cd9b00ca366c6cf814b04790136027803500560074033801704e6013429e8d9b00da018c29e8d9d18762d1420f83911b4101b603681f90d1e199c355852d0a1640bc0a381cf1f7a0a0c120810317ae023a036c0791b35013603380170a7a366c026806300cb26dc6a740638b0a0e6c6d2404d8a7a1a3c0268051084e07e433386990d46076411a82f50a3d01461a18341203d013e01a8d98809b07e4345858d0efe1e940e78c531f7a1c340a38605050609042c481870f361ed201ac05100560074033801704e6013c01a804c80bf1c4c7a7404d809a009c03684d5083e30ec7aa85b11e9e1bd47a8404d94163d0a01ac04f00a200ac174801d00ce005c139803500be0134013838f02a6036426a86cf08861dfc21287291c3616c403181851c2d018e652806280bf109c03680930e16017a027c067002e09cc00e802b00a2019429e804f0132009c1c784d50d9e107c61d8f5507360afc2c282328133019c39d8f42809f06e4320804f01b213543bf87a5083e30ec1d6404f8a7a013c6a6817e809f07e43bf877d0e163f7c5b18fb7039a1c4c6a1804f1f51019629e855505d2026401a80c1004e0e3c0a980d909aa1b3c189877f084210943948063030a18ec7b1902b0401018e7de806500c607d407d83c306d1030629e8f4b0a9e0e6c2c2862b030a0e6439a4099884e03c4049c1f90d1e1dfc3d2886d18a63ef4612870d0ca2051c0c181cf0de60904081808e80db009c06c877f0f4a0262028c06d012600ac00e8017004e03643bf87a501323cfc02885b11e75026634781f90b1a314c3868fbd039e051c0a581830482040c637808f8f66085a036c093003a009c00b80d90efe1e94036808d8c763cfa036c68f03f216346298d4d0b421c347de81cf028e060c12081031e761ecc8158c7d042d017e0fc8f451a3a052c4f3827b039a3d24027c41b10b500ae027802b1b2e019c00b827300be01b40728d9c80f345f43ba406d99ce3674011835f18f6326202fc6a70c1d013e0d3802b80ce005c139805f00563c9c070804f01823ca2027c0271e4a0e3c046402b80ce005c139805f003a026401580d90ee604740138079039a0744070885b07de1b641ac804f02ce1aec0a58f4f13823d6a015c11f0d1e316c62f8f450056073442d83ef00da1dfc43f8e1080573d1462f8c5b0056023c7f688371e6a033c09a409980be0074033801704e6049401386cf1dba000c3ee81b9023a01e40e681d10256218420f8c3b1ea6208c05180991c26300c40f8f548257074479b89c11e7901e601380030fba1a3c36b816702562b1c430841f187629c41ac80790db104ae53883590db20fbc64c8f36823b009c06c87a500561a3c08e81cd10b60fbc307411d8dae047438e81c1028e07d412d816d0f260902092c05f00ce005c139804d023f3d0c072c0e10183127461d89fb0e0a212a026c067009a0072036c719202232d408f83df00da4052053c3ef07f200547a4408f947a3d12036c4d30956110c1dd833a80bf019c00b805f00d901ce1c780270c1e000c0a984d50fe60bac190406d9a3234740368d2100e6346a036c02700da347c11b8b451a46) (q (ReplayFast.packedGroup 6 0xda40aa419d9d6a05f61c780270c323b020a8c17d065e05540a880991d7e041c75b829b205e3ac475e8ea3084e041c82483130c7205146258df682570e8c30385390b2e037431c846307920dc4260812a82fb054404c819d05423adc0838449071105460be832f02aa0544083417d813205f40cecedb1dae1cdc770417d81320cec75b41518c0e054204cc2cf01323aca093c0070339026621d809900ce3a8a04cceb11d6a10ec0938361071e041c36e82bf1d4602641058bc30b4a107c4b08df702fa0fea1b0ceb5004e0e3c08386dd057e3abc04c917d06c22f0c2d28eb91bee03cc4b0831901d625aa093ceb1070610ec0838ebf1d6a0e3c8be8eb906322b1c3e98fd905ea33fc07280f3024e37da1c1ceb10876041c7518ebf1d5e45f41b08eb9070603ca21dceb108d211c4083917d23120a8421d8eb90e9e390c11d8143072d11c675884711d7d12ae53d8ab3198d11c62348ea30b0a11c415044a983f210bc02c4471820e45f42548eb907070c641c18df683b310bc0ec8bf088d33ac423484711d6912a61328e4288e33ac4083917d1d720c64397838505a2050c0ea4469820e0e3c397917d1d7110ee0f483f5a2fa05521cbc43b05390e2608788b71d9e0c6476a433b8542043c75a409d8e9e0272037c06f0091084e4db805112aa0cf446940bd884e30e4469860112b202f4238846907123b7418b80eb042502f621480bd12aa1d643cb83f507e20c541cb833a894f3cb42c38f32891f009472f429b8fba21bc14d44498a5e1124351448b99da3842100c2011e9512162768108869337847a08f3f1e6a3ce479e8027034a24341a4447f8d6211ce1c287e4853b1f443ee829c88df407c75f446d9d623adc5e28eb888870e3c221446b8f3a0c921ffc45d07fd1186214910088bf34742c48d2287430e8479443cb870a0f2c797401980320fbc4f9440b9e92102c7a541a78006069a22dc2311e2d11666bc8f1688af178c6b244539e960cc47a443ff86da2ce41f783fe83470dfc0d18b38889728bc78c44498fb621ac14d41a78fba069a221c429183910f62b68f20886b0e3c01386250cdd00c60318acd0061027604e85930a6d10ce01f87e88537109c644829b1801105600f8d1c882334a42c38d2285cf0db4173440f8e7a3362205c1131e89101629a875c88070e3c2e2422d8bde08b442d401388360ac400985ee8803163c303870e87ff405420c846705250eb62c883ac87fb216c230882287cb00240028d3487bf007c68f43db893e23ec06684f715bd0f661c687d48797383479889531e550f0e6498e1687230e4478e43bb9ed6161c7b143b19ed2161c7b043af8ca2219c34c406d80da3c9a1d6c6cb17ed0e8680f8f30873b0dfc3ef409388ea024a10fcf3f043e3cea1bdc37b1cd1060e0c18f168723161c7914205840a32f21c5c0311e490a2e145869883a710a435184a52016074a1bdc5871cdd0d762a282dd0b750636014818c857310bc15c42418a9e15f205dc0bb1d51071628d85130941064e0108002831b11dc0e24107820e3aea0b2c31903a9041e0b2837b04820d847218df71ae2041c1cc830b01d6064c751818d140109060b2837b06ba3ac41858eb5048216241c6872f0c763ae2120c16506f63abc1858eb50b123afc6b882411d450dee1ae8eb106823b046fb8d7106f63afc1cc872f1d72153c34c852707523a8a1bdc42f0379075634c8fcb061e310c10c40ad9a9a02b40bf41659d763adc1ae838b1bee10a41bd8df708520d7475881b91d6a3a8c0aa80670aaa0d0476089d51d7a05941c88ebf0a9e07521c8c42905710756340852103a90e2e1ae8eb11d5e37dc214837b1d6a02dc751437b8aba3ac21b9c59318450da62a7859320d90d7675d88bf06ba3ad435080271ae10d7675b88bf1d6a0cd46fb40c1885203021a8c36d0fbd05fe1cc86cc82ab3acc75a8ea302aa05fc75741a790161e420bfc35102fe069c0ca86171d6e3ae475889c906320cc475f8427178a2c5c3ec83ef10d62f740f181ef1685069e1a8817f034e3adc75c8eb11d7a0c644c28df6834f0d440bf8eb70a860db47df91851d7d05fe0bf861713923efc0d3434386e20f920bfc17f0b0a099475c8eb11c860c641ae823b02860d0a1aeceb91d623af475f83c11bed05fe2c2836d0a860ddc0bf830486a33a8c03383419d82161c75d415582aa3aca11dc51706ea0b8c20483e4834f104c0d38501184105560aa8eb5047622fc75c8eb1018a37da02dc52f202210a4252805b07c508ee75c8ea306823adc2cb8eb10e5e3fa429787db0e3208ea1a0c3411d6e0f9c75e83510aa2102a1a8cd711c863afc6fb833381d60cca1a0c59704ca3ada0aaceb51d723aec75988bf068102260448154868f154c29b43439d6233fc010832c86833ac46b883990e5d0cb636187591fb22b52195c63f21a1036600280d880ef008c03b4323804629fa190c6f71c250c6e02a8e6885ff001c307407b80f62e2c38e42f78296133a17ac00721a90bae3d3905e85bf00240038cfc83b30c4c0ec42d580463402166cbd10d790af60118d18857307fc37f42b586f634a20ecc6ab205e07fc625857f03b10a8e15486eb0cc500ae003802a830f061c7a242a183d23ad214cc0070c050a1e0118d28850b00843024283803e33ea13dc01f1a01098e11f826284ef001c385426990de) (ReplayFast.packedGroup 6 0x22fc032801702de152c15f857908b20f2202fc065002e05bc0608195117e03040c58065002e05bc02f81a3071e0a34032801702de15ac1638e1a8183063445f8065002e05bc2a582bf036a366c6d08d9d071a03046a7418d917e019400b816f0a960afc0c681fd1ade08c20fec38f00ca152c15f81fd058e385a0fec58904f90636032854b057e3d1c7a18399030a0cdc70840f580ca06342cc818b002e05bc2bc854b0036433c07a82210a261a341a384930b321b7c0fe422181ea124c289851106da0a4a02fc54b1eba15ac02f41fda26e1ab41b686cb08aa41a433540f58a9603d20c6c18b00ca005c0b785790a9606340fe8221057e006c78d8f1f1cba3c846ca83331c150886032801702de15e422c41fd80ca005c0b781fd050e06541c78065002e05bc00d818b04423d3c146cf551ea6254c70942218ad639b41108e1a850f07f40c68065002e05bc2a582bf1ade0e7c3ba8477051a35ea0fec18d00ca005c0b7854b03fa019400b816f0346398c032801702de152c15f81ac83fb1ccc6e482bf03f906361438065002e05bc0c685790a960c92143c065002e05bc0c6824b8af23c5a0c6c065002e05bc0c6819504fa068a0c6c065002e05bc2a582bf049609f46ce8d651b42353c214818c84fb152c118424b86c23d0a0fec56b1ba1068e7a1856b1e9506566ce856b1b49062e0328017006e05ba08fc11f10f609f20b4c54b02d2054e37b8e0e81b3119425980d8823300a475a40d986de04646624065859e0192063c6d3180d02a68108946811b0aa427a917e80cb22fc032808d018e150c054820501b2054a054c065011a150c0548ccf02a70c8478c40a980ca02340638543015203646f0856b23120802087c551216e062c2fa40d981521bdc7088cf305de3872054c183034502362bc8065917e043c046829b0a8606541ce80d90152081403240d9999e054a054c58f01521f7c1ac82b106260e740fe80d9030e08040a588771bc103661ce854300cb14bc0da80651b32346c06c8f3483fb3c5c79184f11a2d06560ca810f011a0a6c7a78f191ea625a47094195821e023414d819503fa32ec0c3818312d2122a0fec29b0a860bf40da80658676019406d41a39e2e345c0118350832b023414d85430322196418983ef009e06546f0898b091506560b481950d4614bc80587db0746137418641959e7a12d4257416987923c52087c8bf021d054e68f8f43000a008c06d8f36821f45f41028382811b22fc046829b021e054c7a78f431ea2052c0b48d9c825f0b140974153821e023414d815302960814351900b0d5640bc2a18195036a068c0498f6502d2369a0d1cf47128e366a0cac659009e0fbc1d1831a82a7081434e87ed1ebe3d147ac84751782367a087c08d032a0a6c2a19189021e32ec66781870402052c6df848a821f150c8c4808d0536043c7ab8f4f1e863d540a5828f205e312c709410f8536065404685432312054c2c781b50346052c09a8fed104e092c0878ac102ce07f41ac81a505bd07f62a181fd0ed9043e68e8d2719ce043c1a4424b8d5640bc0a5836a83473d147ae8d9f021e3ce20a9c58f0a86064432c837f06260fbc3c285ff02a6052c125856282a73d7c1958f44811b22fc0468153040902360ca81a30712054c1438f431ea2347c1c680230d3220d47e5808c850f0e240a981950346150c1b0854306520e3434c869d1f961fb4186831321021db41f78359010a0a1c6484329846236820a9c32902a50e261c48f368347064432c81a306260fbc1ea83f51e863d441c68a8c87eb19641f781910626068c4c58e1713161a647e5830d071a38421eacf411e6e0cac79a41538a8646240a943c988b636521d1cce121da3d321c1c53d0a5e0e0c3f88389055e38443c083590d2200ec6d343899e821a4479a43839e6e3d0c1188d9c86fb348c0c28ce686d738746258f6a86cb383c79e8f391e6e36fc79f4361855e3842046c08d06190d460498f22867706d404982311b4d0c961188d9485fb3d0468d8f371e6a0bbe0118092824304840928e6285bf38442f98f4a836b06d420a8d9a853722fc75b854305420a6a157c6990d46402c7e583d485371a643518fcb20163acc1ea8df685333d741758f1a81eb0a6407a830508320c9214cc36b06ca0c943b542838efe1e945e342638b2e4602127c023053108f60128262833f067c22b421b8b22373210bc2d51dd1078616f823c833f0094141419d8052093a0afc15f042d030e10d80c282fb06e41fa416f80f235c204cc543013105463f687a081330df420c830480f33acc04c80791d6d033e2f48ac680f33a8c03c80cf02fa0e3c00a83ef03c1033e067809902a205bc75a819d033e041c3a8814300060a6c75f419d833a067e8bb82d108ce0e14237419d8ea2050c75f80030fba11b20b7c079033a041c2a8837282b314bc3ed830f05de14220a8ceb506a201e205dc1590efd01e604c815101763a8c157807901320e3c42681e080f3054404c80bb1d460544033816f05fa041c0cf8ebd1d5e3afc2a18b45084e0f3c75c87d90ce6402c435864f10c601e20cfc19f02a10bf608382fd02a90abe067815082df0544067838f033e3af40b78ebe833f16c4083415181323adc751819d02a2067c75880b71bed067e04c8eb7033e0672105c4a503ee22ac15741518132054475b819d065e))))) (q (q (q (ReplayFast.packedGroup 6 0x385a047cf170dee3842046c06d0b220e6c7898f271e5a01ec798808d1cbe30ec20f826b197102362c8839b1e6207e43d881cd1f6e1e7c3d28fcb0fe22e245668cdc80f73c9c1c68f2c80bf368421a8f46808f397c7938f2d005200c2022c1bb008e011478c403f807e04d2023c1bb008d014e70a80971c31011e0228f150152049c02280471e360c6455b8f1d00a618a468b4053863208e404d81eb028a3c7c085843c808f057c1978d95008e02f46bc807b011a014c78f805f011e087205ec38f0c0a20d417680ce8153049c02280bd0a8a365478b8f1b1e2a306418c8d17000e007c09b8157020205148c480a91e3904de2078f1e817b049c02280bc81bb18e45dc80dc817b15142c8868f0206365478b8c491e2a30641cd8d171e42001c00f80bd1c15049e02280370a8a04ec78940c19a9e00946f240bb97fa353a05acd19003e365a053c35f00d3008c034409f83ee02ec0a04069800e00fc361404580d23cdc022809f020201a42a281691e7d027e0348591006e3cdc792809f0b82055c0f586c702e205d431a8685035e1b8435782550eb6398204fc03700d23c9479b8f3d07f204347078f350b3e2024307409587f20bfa034c04500d2025204bc3f9063211fa04ac101006e02547a78f29024e3d5204ac1010a8a00dc04a80970632027c0e680a7112626147b340a79c36030470c409f8632151409c81450aee21dc70d40979eb603047ae40959e623cac79781f9084e0bac13440698b22025c03485c102ae07ac363801502ee05d40a2863507de06bc37087830d5e119c11a824d012a399468f8e130042001c16b4095a02a446c4058cf3131a3792034c09700d2011404a81cd013e3d3c18c8e1303ee167c7db8d1f0f3e1e940038fcb0e3225d4894830d1cca28cc7a1409f839a027c0fb80b70aea3edc05387a51f821c1a04fc5911c2a386418c83f9013e051404d8cf3000e183c35884731c21027e70a85450b2202d40858177013635ec7088b4105a20dd404f40a9815243d204ac09700d215142c88045027208e40a280951e9e347c18c810b000e35bc7a18e1303ee050451a877e812b151409c81450472025c0348045012a02d670a8e1919e60c6408583f9000e1ac470b897f0b8e2c443e4409780d215142c88045006e025c2e0815703d61b1c00a8175028a18d420b8671035e1b843c186af046a0b648a6905100da124c1358371027e3fdc10d877703ee17fc41385611c5102560fb81410efe1d0c8088429012a1f5c872409780d20114347803702063ca46288f2b1e5e02d40e6811103ee10a42ba8fb7037e0fdc1f9879f029e3f2c76e830f0622025c04a83b509c645aa05ac0371e523cac62885450272051408881f7085205042bb84310efe1df418e83b50e8640447ef809721ca0f8c0e184e3016a0cf42284111806e3832034c045026e04042a2868f006e040c0348110820315140f586c702ba0052034c1b90d321aac09a86f71f963f0c41787a705323f644148b590e5e0c6426d8181039a01a40a7814d02023d547a981f90ce60acc3118fb90422157a034c31918a615942b18f551ece11140e083f9185a0bcc12f80688303048c09c814518a63d547b38fbb000e25fa09bc5450b2201140818195030a07340f581e50d5604d437b87a7105206040a2813705ba448c37086af0d6e384c6168e1883031a6441786410d1e14b427283e103de062409a88290d561e9c7ad8f4f1eb20fe461682e503820604284825f042906160ca854502720514320868f0d321bdc1f08184832b15140c6c03703171bdc706410b8632154436e810b03de4144334841f0ce2421c5ac410b82821c443bb841f104e042a0c2c4e50a5a07bc0c58f59030a367a0c5c699105e06263978319125e158c20f85cd13ed056e01b8f24824f3d4c1e08e1282231a647988f29108e3caa086cf371e4a02dc70740ff800e067c3454045808a055c0f586c701fe18d207acd991e4a3cfc68d81f9003e0192046c53f05ba056c0c44045808a15342ca853f0a6d01ee303859522fe023415486e5074e0f1c1ae4065800e01ea02fc53f057d011629f8037008a16641cd805f1b323cec7928f3f03f221640bb81271a35017e29f8599073614fc01b805f1b4636746cb80c11b49017e01b805f00ca03d47a881b31ea903d629f80b707f22dcc70d40659ece3d4c7b081f90e95017e796839900c9011601b85910316011429f8f3b0b120e6c07a4045806e062c081805f008a368c6ce87331b2e16cc6d24045871e019402285891ade3d840888f62808b009c1c7853f0d321bdc41a8fcb158e0bb40228e1280cb3ca4798826b14b5017e29f868f0c82153c02f806d0eea35bc039800700c9017e2aa86990d3a04d429787ed1052017c6d18d9d1b2e36841fc89d5084a108419c810d1921062e79a85910a7e0e6c7a58f491e863c9c060c3f916e50196748845e80bf3f2c01383a9158e00ec45782ed1e5900de1678065002e05bc01b857900be3c5201bc0c1006e006c2a5805f1e7e3cdc0b4c1f91e7a3ce4175886f0ef210ac70740f5846e3cfa060c8bf0182017c032854b057e15e479d858902d1030679a805f81ea013c032801702de006c02f85791b2a22fc032801702de006c02f80c10af2062c0c6838f1e363c647908f1f084e19cc53481ff1c150636032801702de006c02f824a8183) (ReplayFast.packedGroup 6 0x17c01b8d97007200fc05e8037094e462486780d700da3cbc7988f2b1cbe0ccc706406d806e16141e58a7a80bf1bdc08880478a8a017c78a805f0072011c03681830d323f2c04d81611e2e365484c8ac680db3064023c05f1e2a017c04780dd007e011c86780390722462406b806c81bb14bc07f8d16811f017c78a808f00be3c5c01c81831b2a14bc3f890e70075023e04e803e80bf017c0478545007237840a9408f8a8a023a054cf7f104603a4487408f8152017c01c90cf1b16023c2c282051976026c11c81772312035c0a284cb0402061c2ff8c5318c2325a047c03f00be1bdc04784351a9d02a602f80390152378468d80771e6902a62a2803900be06d405482b50916001c45782828103104c008c1eb02ae004404040a980be14bc04786f70fe2353c1d58cf280bf151460c80a91b32346c00f805f1c1d02a660c803f015202f639c849b008d02a62c990cf007e00e405480bd01ae037414180f51a4a349c1e08d2081eb001c38583bd1b3d03766a78e1d19e6385470d8007047a12ac6f240d782c2037205ec039017a1bdc141874704ee104205ecd4f1c3a385c0568e1a8153164c01f80392312113c13280a90dee0a0c07f84108153353c6798e151bca001c1cb40a7841a3c9a023c5c10e72011c0ba84c2813f0e3c47a4069800e1a2a032c51309ce0b82029cd5f03fe378a01fc1bb006e014c79480531e32014c6ce803f0a8a30647098d1f07be017e0fb806480a7014c0ab814503d600dc02f8f131c1a0044792808107de027a02fc05302ae170401f805f0b0a01a40bb8d171e2a001c0b08f1b2052382a034c5c10a9200fc01c80b71c3a161c0bb8e1719e602ec7df80070ab6386a02fc05302ae05142a4803f00be382c27285f31e423efc07e8d9480bf00fc05b80391c3a055c0a285490d56353c12e82eb1c2e3efc70d4053807e00e401b80531e26112c78f805f1002402c7ec86a30722306468b8f15000e25fc66c8f1b0626058431c405f9e2a4394705405380a6306401f4053807e00dc029805f0b0a151479280691c19017e01b86a30d561d048178e0d1b2e082c792405380be00fc05b80a700a6001c67940538b0a00fc05b803700a60432053c03f016e14bc2a280f504ee353a02fc03f00be00dc0af816108fa365c79282dd1c1a10a40fb80d71e5a04ac1534069885221e481787a7178d017e01f8039016e387401f805f0b0e02dc70b854d1601017e01c80b71c3a017c0e687b080bf02dc3518fdf1072070470c86950b4d00fe02f802f00be17040bb8039014e333c034805f0b82059c0f580371a3e00fc79440a780d2017c2e0816703d600dc05384750b1602a478980bd1a2d02a6034805f014e162c23a85c102ce07ac2a480a901ea02f601180bc81eb1bdc67940a980d2017c05480a7006e3cac792867d1e6203d41988f2c81eb374c70640bd8cea0d7c21940a78b82059c0f58039006e3ccc0538d2880d33d0c02f803900d2081405481871e2e00dc79385490c2e114c8418f348153201402f406980be1524047405f8a8a04ec034805f1e32167c709405f8152017c03480bd08ea162c07a85a71e3d03d623a858b0b3e169c70c40bd817a3c5a067c6e922fd02f6034859f1c2102a603480391e46167c70e409581c213ec425405f80be00dc01c820d027600dc0c58f1280d31514034403f86be008c01f4069827601a2046c475049d01a604680691e3e00e47918f170e7e3c62046c069011a00e40548039012a333c68f80771e85025601c83f91e6a02540428d28811b01a401c808d015332ec7b48f531e9234941af802308ea32a2046c039036a02346678d1f1b3a3d0c1c78c04811b06d401c808d19ce34a439b8d1c811b0fe401c800701b61f3c245406982b600e401b8f271e523ccc022c7371b2d00e6022830b037600e2015c023005500e62a2803880bf00dc79340478826305a01cc039008e3c5401b82bf1e7e03d40bb8232808f011401c8b45057e017c023806900db3c7c78d8f210782382a034c045168a0afc02f80691876107c03680a9011a2d62054cc3b083e32641f780e51b3e34844308007020101b67a28f491e962d6433981f914cd01a60228b45057e01a42fd806d1b3e3694119862902ee339a036c045168a0afc034806d06322b1c046c7d90fba3f7c8178bc7183e0afc70d406d9eba07e442c806502ee3482034c05f1e8a3d247a583c11c21017e2098cc303d618f4444902c808f00dc789804500720afc79881f9168a3cac7938f2f0ce6011c61d841f0d4a365a023c2bf006e3cc401b8e5f1e4e365c1c780f11c1900e601c8f151e763cd42c481528073011456e859100d2154c023845900be30ec24e865f0d6a08d461d841f19320fbc01b806d01ca117c0da800700721be470a405f806e01b4399805f0b123d64314845f0b3e35ea02fc1ad1cc5011e0228069006e02f402386991f96017c04685fb006102367a290f51b3501a60228591006e0e6c04680a908b201a461d841f19320fbc072873308be001c067886102030d7c18f40cf9e8e120c7a58399197101a6067839f0b1200a47b1823302ce05dc22f800706be01a40e6858c819f398c7a581f9046605dc090845f000e25d42c6877f0f4a3fd2054c045015202f661d841f0d323f2c072805f036a00c43a98d9a8153011423e81770242023c0188f1d0dee)) (q (ReplayFast.packedGroup 6 0x340400281a681271544298819106fe0c4c18283ef01da3bca03cc045002214c403c8f0501323bec04283ef0b16024a04cc011008a01e400d8ea7080a341c08080050006202c1ff4079808a1544008807906da006c0b7812d084e14c404c8301060a117418983ef0526119c1ee88031f960472096c4051a26364400282aa80f33ba4022855100f23c4439b8d9080f30114774801b002214c409680791d5904b621380790b6e345400284d51b2501e62c5844c8037006c03c8ee8823b015c1874079917e004202cc36d11da117423584870d9205b45e9401b9dce154477980450a9a004402c8eed1b02109c1e787d910d6006c778877903f6380202cc0110af23b8a022ceeb006e004602c8f2900b20044022811d002e3cca022c11d0aa2004402c80791e6214d479280451e4e04b40a9842707c6119c8bb834f02b302d418441538296200c4008fc3108e3fb40a0865b1e2504b61a282d122ee0e1423383a0823b01640a94079825a01662a680791e9e0564008814b002e01e402c8531023a333c26783191e6d04762a8801100f204740ac8f370632052c7aa8169147a09443b74169829607340b4877f086e314c0f781c71e3105a618c815e82b3004401c80791d6d047601c80b280f3004401c8079016700240b740798166004401c85511d7e0474059801100b215442a6853102b23d7418c807907de057c3b9884302b9057e29a8a3482b3005c100815906320bda0accfb11f561cdc6ed411d8166154479f40b3802201642a8854d0166055400b8f39023a3c540fc85eb021a378208ec50700123ce408e80171bc2052c29a89e7028207348178a1f07de2fbc19f415580723aca059c011007201642a684270166056418c8bc5162e1f4c3ec83ef1fda209c7ef886b02ba057c0e68c2502aa00540f4415f80720cfc338864f03de07e40e38eae82bb28f40a581cd0aca19c419f4159816600442a6853502b200e400b8eb882b300e40c38eb900120d3c70a87011b3d02ce213801100721534497816f002e02cc7af808b1e8902ce29a80b281bb03743024153802200e4758414f80723acc00b8f4081bb109c0ac40798a6a11fa008cee71dd6016406e80111dca15442a685351ca23bcc77684271b022f143ec900b07c63f2423383ef209e0d541c283591966203c6808afb00f1004677580590aa215347728ef31dda360418c8427004a1d6400480ed00f20fbc00840dd9dd23bac2a88ee500b215347798eed211e022c1f780151de9016602c8eeb00b203747728ef10a9a3bb42a880ef1de50376773805980b20374096c54d1e55037602c80391d6201640a585510a9a037202cc0591ea6016479e80390aa215340968ebd029e0c6400b814b1f6a1c94720414f80723b7c00b8fae825b3d6c01c85350a623d9c045812d02963af2096cbc50fa6209c7ec8fed063200e443b8155001204b466d856302ce0d642ff85ba80b3154402c814f07f2038c004814b02a60c642f8856d09fa07340e881ef038e3c820a9c14b0aa215341b2414f80b2154479b8f55007205bc0a58319019214ac61781cd03a22114817843703de071c705405980b215347a7408d8b16023202cc54d0aa200e40b785351e723d74004842700b200241fc860f0b3638ca02cc42703fe084c02c859b1b9505361aa90e106a504ee1fc80fe8127196404980231a0d04e6686872f1a090406683801f1b0902f605e8d63003e33e205ec021078900fe01f80e3017a040479a8fbf0b2e1aac01b8f25001203fc1dc8b70820300dc09c8597027604cc0a7814d027e04020a7c05b0e2d04ee0e987170276383209cc6411e4e0024297811d2022053c30b81390a5e40448728e10829f0f447a4414d823a3caa09dc0ff07f2386209cc3ef03c6102a05ec03f01c602f409c8f3504763cda09cc037027604e209fc14b05a6233209dcfbf0b2e08ec794800911aa270a09cc0371e8604ec79340bd807e038c09c8f351e6e346c1bc8005017904e601f80e3006e04e409f8039028605342f180da829b00e40a1814d1a3e14bc3858d9c829b3efc1bc812f125904fe7a1813b825e45f47a241398072050c7938f2906f201b4302403fa2fa038c01f8037027204ec08e8f38827704744db8e148273005c0048f33008a3c9208ec9571fda024201fc0e3006e00fc79b8f4f0c123ca201fc03f1e723c946cc814b0012009c073403f807e3cac6cf8009004e100a01fc12f007d038e01c816e8107216c04180e304ad039e3b2861e814745d40f1811d08261ce407380828113078c0f8808880df01bc0ed80a3104504be004814b053a20dc817812e826f109c7e480ed0592200c189838510ce0c9a048c14b0cb617aa037c1dd01c205ec050817900dd01fe2178c4b0e4a01fc3be8313070a024207ac47501e904ce29d80e8811f08fc04741278a9241342ca86c7002a05dc34b85b9080e177c13387828217346c0108e608203074c70a40ff806603f62ce88ac81eb11e4731407d8a8a01f2032c065218901f605082dd00f903a62cb8c3e81bb3c947988e0d1e5e04cc79540d78a6a15f205ecd1b050a3982047c4790c8901b668c80211cbd00d601a8e1080bf0af479340478b260d5c24a82a2807306ec023815b0a8a00e201fc4351b2d00e601b80471e26011c01f80370072017a01fcc19006e00e4023803f00bf029c0c6403f808e) (q (ReplayFast.packedGroup 6 0xe400080e90082365a029c0111b02016434c8fcb1f8601cc6e38de300a6357c7de842f01ee17541d740739b0236646d282b91a9d01ae6c08039027a164c1328d99033e0172032c06500cf00dc6c040659b0201946cc40019b320f9c0088d81007205bc6cb8a7f0002019c017816f1b0201946cd8d971a9e004429d8699074a07547e581450626063c6d281d9055a15346d040679b0201946cb8259002201646c0803902de14ec0748da11b4e00040608699074a075443381450626063c0638da480cb00e40b78d97025e367a030c01109bd017600882f880b301446c0404d80220592022c0110c09010e0a78ee6804b39bc0128da6807b22fc772402d8db63ba200dc0f30036017200ec03900cd004602c805100b200e40228011003a08141508de1007a061c02182010aa200b2021c31900720a840a58725091500f68be8204803b004402280590b0a007401e804304ca0dea021c5850a720e6c1dd8dd5007205bc00483c30b021d1a01ed17d003b016401c816f003a16140088059008a010c2a88265065e00240268f3918de399c19880651c2a00f41a18d9f03e6119c291832d05c603ac1f78bb30de201840f78307059901360228009003a161400880590086416c2a88265007200b47308331148e01344ba868b1a360094020404d82961dcc3bf8a3d028207340e881ef038e3c52016c14b0012161418c829d050220dc81788430d7632942b188810059010e2c280390682375403980090632010c1d88c2302be1dcc421841302b9010e6ea8039068204bc1c8896907850076008804500b200e42c2801d06823754039855307760c640a58c23076214ac0e8812f0721007600880450206016401c801d02de00240218f1b1c2a3ce47ae84a91b3d010e004804d1c1e3c544b4804304b23cf2026c5c30632052c0048585119a28d441b902f108628f435d8ca5028227ac2b1820f005a09840cb8289076e455200ec011008a007402c40439e723cfc730814b0b9e010a00ec039065e05f4004858504ca261c246801d0686011c2048f3f1cc2366408a83e8808f00240978e671eba16046cf401d9c1e04bc70a4011808a01640088ccf1e6e335400d80391d6e16147098d9d003a3d541b98f5306d23d3c4b4813f1e31007601c8eb7001219042c0842f03fe39948028f4f008e01fc0a2812a8023016401c816f003a01141748059009a004403583b101323752035c0091baa0f0c3a380b700d6141c1c8404d803a011402c804d0012025c04d858518460ec204dcb490b0a3cf48148ba11eb6368c1b487011ecd025e70c8b490785013600e804500b201342c28009012e00242c2859b084e10a470d83691c2902662c280090b3610a41e1404d9baa002417485851b32075c707810d0e023c5479f8fbf07722cf200ec045020601646f0804d01320074214848a803b00e41508009003a061c0a583190b4640145ac904907e207bc3e987dd19762f747f68827205e060c51e86bb0aca32940fa8197018500761008039054208142c285390c0e026c1fc9049003a0c4c0c182410236058c05381ef0cae043a053c2030396071c21c80fb019e028204dc4530409026604c8cbb040a006c5a44099840a0fe40778137030d0136102801b00720a8400482051692187465d404580b201140268059006e3c9479485851c1a10a45d086b900723ac41a28158809b013410282e7094d013602c804500b201342c2803704ca397c01c8eb11b2e123c04d83451c1a3c9435e874100723ac40d0825b1e623c4c1b4809901cd026e6cb8f2505a208ec1c28e0d01e23cc204cc14b1e550136026805880e73d642c38f5e803b161438a801d0a1d016602c807301323bac7738d81014e3b9404d85851c022e84001867f04f502667738d81014e3b942c2809906b2331c728809b0dce03568be829d1dd9018603084230f2d026e004800702de3064680406181d61b3c10487970e5210b42ac806081333b9c6c080a71dca1614700809918320b441ba917702de0e1466384670012203c72882091dda0354095800d009502667738d81014e3b94680827b117645f4776407380b2029c7728ee90332026c775807900e6085c2e58d0080e73b9c7748059014e3b9404d8eeb01323bb46c0807300123a440b740998332029c77280790632026204dcee9033201640538ee51dce45f477683191b021b6c56387d31fb2209c17a8d01013611ec0b7409ba2fa3bb456e8127013615447788145185e3bca053c0a7059e3baa076c8bf1dd1029e1eb801b0cf101667778cd70b123ba402c8ee509020db42a183011dce3bac182831307de02664c58e0080b33bbc2c48ee919ae0164049c30b1dd501667778cd700f20164773407987de0fe400a8ef080b336044618e0080a3005c071404d806e3cca022c037014d006e008803700363a8c773807900360114008854d0a6a14c4028809901da109c02c8f071e1619cc1bb810106fe024c684804d08ce047485182db092e246c139411d88ce0c4c42b8244809b01341818313042e2564122404d87de0b6c37186ad0d6e188402688648203004429880451dce01e4028801b00b20c1418083ef0626262c12240598a620162076c551117e3c32028c55100a23bca04cc0110b7a01e2049c0051a0101460228ee70022024c02882d50cba3402028c0451dce0044049853100a2) (ReplayFast.packedGroup 6 0xe4700407180360c6a037c00b03c100ee01c8ee4802709e405583ea802308ac09b80bd001f01440088ef10076164455a806f001e004c77288fb070a0fe409d87f9000e33c2008c591002214e4028803b073623ec24f902b033501be02880930075013e1fc80328023003c00980511dca014401d8ab500263bb452a835911f60e140088007024d012e6c0827b0089012601c8eae8077002c7748d810092085c009803b000e3b9201dcee70026000c3f9803b06be3b92024cee91dce01246858c3b083e06146c0404980923b9c0098d050a8a3ba410b8097219e344c0258d0f066a33c2025c0131a0a164436e83ad00fa0934357861b0d8e119c0968ef08093004c0f080491a0a085c09b40499dd2004c024818b1dc9012677480230026078409b8ea4805b00dc77340138a8601446c081171dd2061c007c68f008500360c38d808017002c025800b032201bc0078071001601240098a71005a0aec0d184bf017213ac07084ed1efe13bc14f800d059609b40f685ef0c5e19ac24a841b07de08d4233835902de063408e81ab0201004e1fe8013005b003c03781a6802701c4005800f14e20dd40e2400f8016068c0078497001a01bc01682db0026063a016c00b14e20d64038800d001e127c0288ee908ce00b407b87e91fb205bc0d184bf092e02e41fe81cd00de038403a818f01ca0fbc65a80a5046a032a007c087009e003a043c00b00970644411400f8016003c0c885ee801f212c126824701c203340058049001a01bc00780a103da06dc082400f801629c4262807103ce10742898108801701bc00782c10016212c12680948017021c00680e102ce01c4037846701e613b47bf823500160d641bf816f009607340b980611e4a365c7898f2902a200ea025c071001a021c07984ed1efe002c1ac800f052e13a427585ad0bf20dfc24b885b07de05bc025811d1e5238347998f251ba63cb2025c11d1f0e3e047c48e25118636da005c00f01e613b47bf823509ce125c2758467010e0034070829f058601c4037804b02ee05a4005882282d30fbc0e6906f073a18bc335816f031a05a46c086db033105a60b48f130c4e3c620b4c5251c263d545a681690e0506367748f171e863cd43de8f4a82ef03840bb40f381c203cc25e84bf02ef06842f74173839a3ad479382fb1e2d03ce043800f058205dc12685911efe0a9402790e901cb0b0c160800d00e201bc0f6819e810f003400782c300de03848bb837505a2122424a804b079a002c05c85ef1046105c837400f80de0384065826f04a60f6c02780e100de01c4065823504de094c028800f06b23ba401681ad08ce2b7c2898511019a13e40b98783083a2b0a007c071001a01bc07080cb04de094c0288d81046a06340b781670096065c52a80a100163ba4016800f0bde208c1f780e5039a08bc0f3841d0a26021c56f84670d52029433588b100ae1dcc3f8901101e60f741c78efc835b03dc3f68ee30f423baa0bbc07100de128404a400d82ee01240068bd481cb144425e8ade814b3be42928ef680e30294204840d00de038407281ad035e012c0058071104602e413a8491012906be05281ad081206c4072806f035e09bc2d541af835e212a0d8c40901c203340d7c491070106b607280a50812103403781910346208c05c8491034f212c1368094834701241e98a70814b17bc0c88c9900de216c13a8095092217bc070800b014a0e0402541a18016012a0cfc85b2286208a0ccceeb1dea3b9c2218e00832f038402581b114e1065606786d506163ba209cc1391dd102be77380650fb63b9418c80af1c0103467758ef107f2065406882f2832b3bac77883f91dda00cc00480071d463a446804191801601220c7c22d01c2216c160826d01950636070829f040e089c11188228273060c6c04011802204e2048c011012101de00880768277004409d418b80220c8a047c011011d03fe00880fe813f004404f402b802200aa0c4c0110a19061e0088230830b00443374183802210d20c0c011051505f600881d282f700440ea417980220ea202dc01100b505d600885ea82e300442e2416d802208620b4c01104510596008838682c70044318415f80220e9201dc011007505760088242818b00440624159802219d20a9c011181900ce0088032829f004426c41418022275209fc0110df504f60088fd681b7004406d41378022282209ac011174d04b600885a68257004437740df8022037a093c0110f8d047600883be823700442854115802212ba087c0111159043600888a48203004445140fd80221a8a07dc0110d3903de008834a81e700441a640f180221a7a077c0110d3503ae00885d681d3004434340e780220aba06ec0110cd903460088614819f004435540898112028a065c0d1090a032a063c0c71df60e4c77f40c787320e3c78440c3820e3a9a05bc0110a59029e00884e48137004458d4099802229fa04bc01101b901fe00882f0807f004401f407380221a62035c01102690196008852e80a7004407e83be8083004446a4001802201940008d81007201646cc8da722fa0da434e8da11b361fb4148803101e601bc0da40018022000402c80651b021a647e5869d10d236646d28da722fa36841ec82ad17d1000603280531b3600046cb82631b4100066cd800105d201aa000cd9b00a636840328fe31b02)))) (q (q (ReplayFast.packedGroup 6 0x32c06140018026000477980230026000c1b480e11dd100060118005000210bc0098e00800b004c0028ef48003004c7778023000606f40004019859e3b94009c2cf0026008c01c8003003204bc0b740198026008c01c80031d62052c0ba80a703de2f741358f2f007e3cc40648e0c8027004c00c80391d72008c00180270002060c7a288bf013a3cac0238e14804f004c00c8003000a3d7c0f780271eb219940004027807e000a00cc1ef0046000c8be8539000a01cc7e180270002060c7ff8f470b260dd41b4814d0032330c037402783de008c04d82cf00e63f0c032800322fa0004135837d03063ffc7a3809d0095004e16780270006072c11a80230072004c75c8f2b001200040c18f4522ee02742338e670e123852009c003038e008c29c917d006a03ec03988690062004c7968d9702fe05e42a78f308027008c001803922fa041c00281c70872004c29c81cd02be01840a2816700562f2c2ff8023000600040c18f4709060e640c040318046000c01c917d020e00147b28f3302be051400080b900560e640524027804e00c401c80271d7234847338021006e026479540318046000c04e80e11e89009e00181cb046a071c0e68439004600e4081800522fa041c01380090086095c13f803102be01840bd80fb00ca051c0a48317062a21a4822804902d6012c02c804d00aa0da4079405992ea39ba026c13d01f2013202ac9751cd9013609e86d3166603bc07584ad072a1f0a025c9751cd101268be8023000a34a46918d1d06d2349c15c8cf28063010c8be8027024a00e4011810702c600c469140438006072c1248439038e076c05086130146009c112802b8072008c8be8107001214e40e6800500c205ec0b3831301ae132a013c039004645f401b81431e5a00ac04e805f004d00ae011806d00b9009e0188f26804706a40018023039608d477380391d6600ac68d80271e7245f40b18f3506d2012470740278006008c0e381cd1dce00e4759802b004e021a011cee700723acc0118f3903de05d2011c1ef0056008c1b48fe71dce00ac01380448047000c773917d1e7614e40158d1b004e00e47598043000a3cfc01186ff04e208d4035841f0e321fc40e48fed07d20fb40e6813107de09e423381670352056465a8feb1b1d01267738f3f03fe008e79d8043000a3cfc0118acd0dfd00d6001800522ea078c5ee841300670a54041402b9dce00e400180cf000200dc0058f251cc229343734023843e3d0200ec1bb000700740018f14803b000c00e80491dc50076002801d00063c8c0118f1d00563c6c29c80731b2a21240bc817f0a9e3c82015c003059e032c789402380060b3c789800922fa013478d401d80063b8a002c2cf0009006628a878c800b007401c800509323ba400c8d80800b007401c800518323ba402c80198072060c773400587d60fbc00e80390032008c77380391a023bb400380048033164400e87fd0072003c31d854d1d221ec40e684a31de203f441c802b07da00641f5402b8072119c24c81211dd202f4086402595a63972011c03b003b008c00b801d1dc9008e758801d82de005c004800f032a0f5c18585c8800b0c640b640038066000c00281f7004a0554015801d004500ae01580dd1e7900ae1f38f25013209640854025806600140128039005605ba012c005000600cc012849b03ee04fc07e82350e82034c2e983ec804b0014001801d006607dc01c816f004a0374049811b02ea39ac04a8e66805702dc06d4005800600ac01a8ea31a02033c002809d1ca100d60158d01088e3b94003804a80573b9c001802b183205ba015c00b0056002472886c500b900ae06c8ee4804f00e4526803707ca0332001c0031dce3cd4013808902b5009e0288033004706e409f800b0969000e09c803301c6014401183e7000600ac7998009004e369a015c0390126002c03840038066008c01c80d500060f9c07183450102330c015841f00c6348a011c1f701c603747a480511ed200e4049803701d203f4032811b00e23cbc11a8741004607340548d248067383c02a80351c22385c03a85971bee01f47068009013200cc06040559c1e01d470080511c3a170c08380cf01f640bc4348d4f17d202b433281bd194a062470d81ef083e385436889f8806b01d47008111065e05bc1eb8099006a00a402a40f7a08a03ea066c0cd1d4d03ce090804481c3060c00040898056346a040cee51e4a017c06d40038102022400183e70e72002c2338143001606d435f81650fda03dc070835f1b2e0e3c79240e19a360e3c6734089815603540448f1681ab0f9c7938eb50012384479a8ee903ee013408d8f45012b07345124003810203cc1eb85c9033a05bc1f3809503720384004800301aa067406d409581e605bc1eb85c907ce02240708f1700120252079c3d70b920f9c072cf251e6a010c52681ce81c33b947898e0d002e024c79940878296021a05bc1f7023604a405b40cd806e3b32019c0731f9629ec663849b070a0d641888033083e30f2065c0090099031e06788370121015600585c8804f005c7a68027071e05c200dc05500363962037c3670c2212dc89a406980de0112011c02300d102f606384c88173014447440ab80723ba2052c5ff0301025e7a580291cd90256014805c812708fc09f4005800a064a043cdfb00d501f601b8e0080eb) (ReplayFast.packedGroup 5 0xc022400d801a00a46158103001e3bd407e807320163f2c00880131dd2001c04c82b71dc9004e07e900b010a069430c86fd0962136c1d984410f821fd41b18044802300346c0800b04f500360008eeb002200340098e51047e04547788547073a3404010841b060a0d641b68ee9023e037c09a814f039a1fbc3ab80be801b003477180111dca394423c80fd025a3bc42a0808e80233bd400a80111dd216640918ee500f202cc07f4015802203b2009c00d1dc50046091832f0036006423b8ee500f2043a006c12300520044774800d002a004c00d4015802a048c0068068802b0044774800b05a900360088ee9000e150c0064011807a00448bb84670b2600a40968ef100a60fbc00a80268023164c45f802b000e00b445f8ee50002004477a802f1b02015c0038029037a050477881331ddd00be0038593117e00ac1b4802d9dca0104776402b801200f2014c0011dd5001e7738001007200b479b8d991e4a29340328b91000e011200fc16102ae3bc200ec039006e050a003c01f1cc2002c68d4005800e00140058ae7003a01dc694401d805200e4002800b0286007423a802b01f6033c3f6883702b233fc0488d208057007423a800722ea08d407b80f10d6e078c29d9023010a0072003c029003a001401c800b028600ac0038eb100be346400b8f3309e218641ac83850a723c9403d8401055100ae01c800b028600ac00580078072187475e8d25002e0d7c003402b8072050c75880c71e5500a6772801d000a002c01481431a020d7c0158ee715ce078c0938ef51dda023404583ef02263bca014c00b03be28fc014835f1a0100a60178028805700040688ee680533404003c00709e2013c7b4401d80023ca47a180050002002c68f81531e6e0e3c6ce40058002001400e80231e863bac7a880391d6e03ec00b87ed1eae0a4479b4023804600740148ee901563ad4793801701f601947a68755202203d41f19015025a0fbc7a48bdd03c645d414a82350106048405f4029803a008c002802900fe3cb2014c023003a11dc014807f0715008e00e8005004600dc7778ee908ee27846c0402797ba078c0199174800b001400e8027006e3ba2013c023003300640164023800200dc775401d9ca200e4038401988ee027c0334005800200147758ee91ca2004e03f8ee4800b00e4002805102de00247938f331b2e3c940008f2906b600fc7984005807201c407280cf000200e4038803f061204640148097002e3d0c0ae8f4c8007002c01b8344800300048be80190026008c7768319000646242a2806505023a8a001c013000245f477682cf015e3bca000c023000200640098eed003a)) (q (ReplayFast.packedGroup 3 0xe0018005036a001400480130006004405a40098002000c6ce83df000b0034001801d0089000e0068037002a000c091800d002a0024002800b001e01c40958d4e800b005c00a8019001e001200cc1230132002c00780710162009200bc003002b000479480010012033c005843e801f0034005800e802700dc0064005800a00240328023001634743858d9a800b0ba40024011800e026405d859302f9003e0048065002e00445c8800f1b4d00460398fcb000e35946f2842900b61d4c734400f801203f48058065146e001c23080c0800703f4805800d002e3ccc0018e5f000e118470640038006002c05a4003801a) (q (ReplayFast.packedGroup 1 0x60008008800b0004002800980063adc01c8eea800b0014001803b1d61001600180090a960012004c007001200e40738e008013000c002c0371d45) (ReplayFast.packedGroup 0 0xc0b78039000e00040028e01018a10a47768141003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33955 : (runProg 6 (evenMask 217) (s33955,get4 s33955 0) p33955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s33955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1385,Z5229,Z1385,Z1385⟩,⟨(R Z2161 u10 10),(R Z6292 u75 75),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z2864 u54 54),(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3869,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R (R Z6486 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3080,Z7450,Z3080,Z3080⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4870,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5585,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2460 48),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7602 u83 83) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1155,Z5086,Z1155,Z1155⟩,⟨(R u118 Z1970 118),Z5842,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2679,(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),Z2679,Z2679⟩,⟨Z3506,(R Z7733 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3756,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1432 32),Z5262,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2191,Z6370,Z2191,Z2191⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7346 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3886,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1605 96),Z5402,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨(R Z3131 u57 57),Z7488,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4924,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1843 u4 4),Z5685,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2480 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3337,(R (R Z7641 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1216 32),Z5131,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,(R (R Z5907 u21 21) u85 85),Z2006,Z2006⟩,⟨(R u118 Z2769 118),(R (R (R Z7114 u21 21) u71 71) u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3557,(R Z7791 u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z287,Z3797,Z287,Z287⟩,⟨(R Z1490 u21 21),Z5290,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2243 48),(R Z6444 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2999,(R Z7396 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z644 u9 9),Z4745,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),Z5513,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6606,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3181,(R (R Z7511 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5001,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1887,Z5724,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7008 u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3427,(R (R (R Z7659 u21 21) u85 85) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5157,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),(R Z6066 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2786 118),(R (R Z7139 u71 71) u99 99),(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3618⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3842,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1530 32),Z5311,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3043,(R (R (R Z7425 u21 21) u85 85) u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u74 Z702 74),Z4789,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2409 48),Z6712,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3250,Z7566,Z3250,Z3250⟩⟩,⟨⟨(R u68 Z1031 68),Z5064,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1948 u54 54),Z5787,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7068 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3456,(R (R Z7682 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1342,Z5185,Z1342,Z1342⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6140 u71 71),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2819,(R Z7170 u71 71),Z2819,Z2819⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1408 u83 83),Z5242,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u74 Z2166 74),Z6308,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u118 Z2869 118),(R (R Z7330 u75 75) u83 83),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨(R u32 Z1577 32),Z5378,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,(R (R Z6492 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3101,(R Z7457 u99 99),Z3101,Z3101⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4892,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R Z1786 u51 51),Z5624,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2466 48),(R Z6963 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3320,(R Z7608 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5097,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,⟨(R u49 Z2693 49),(R (R Z7100 u71 71) u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3514,Z7744,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3761,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2204,Z2204⟩,⟨Z2984,(R Z7356 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z620,Z4147,Z620,Z620⟩,⟨(R u32 Z1628 32),Z5413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),(R Z6572 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3147,(R Z7494 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z897,Z4930,Z897,Z897⟩,⟨(R u68 Z1860 68),Z5692,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2484 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3384,(R (R Z7645 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z1229 96),Z5136,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2026 u71 71) u99 99),Z5943,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨(R u118 Z2774 118),(R Z7118 u71 71),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3564,Z7800,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3820,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1504,Z5294,Z1504,Z1504⟩,⟨(R u48 Z2253 48),(R (R Z6451 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3018,Z7404,Z3018,Z3018⟩⟩,⟨⟨Z660,Z4760,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5529,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6640,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u118 Z3192 118),Z7518,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z991,Z5030,Z991,Z991⟩,⟨Z1894,Z5744,Z1894,Z1894⟩,⟨(R u113 Z2557 113),Z7020,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R (R Z7664 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5167,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z6089,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,(R Z7145 u71 71),Z2795,Z2795⟩,Z3633⟩⟩,⟨⟨⟨Z377,Z3854,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5332,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z6468 u21 21) u85 85),Z2302,Z2302⟩,⟨(R Z3047 u121 121),(R (R Z7430 u21 21) u85 85),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z724,Z4805,Z724,Z724⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6891 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3255,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z1107,Z5068,Z1107,Z1107⟩,⟨Z1954,Z5810,Z1954,Z1954⟩,⟨Z2661,(R Z7075 u71 71),Z2661,Z2661⟩,⟨Z3465,(R (R Z7686 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u74 Z1352 74),Z5192,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6162 u71 71),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2823,(R Z7297 u75 75),Z2823,Z2823⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z3710,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u32 Z1418 32),Z5251,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2171 74),Z6328,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u118 Z2878 118),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3878,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z5390,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,⟨Z3108,Z7467,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4903,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5658,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6968 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3324,(R Z7632 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5108,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1992,Z5861,Z1992,Z1992⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7105 u71 71) u83 83),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3530,Z7756,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z259,Z3765,Z259,Z259⟩,⟨(R u96 Z1457 96),Z5275,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2214,(R Z6412 u83 83),Z2214,Z2214⟩,⟨Z2989,(R (R Z7364 u75 75) u99 99),Z2989,Z2989⟩⟩,⟨⟨Z632,Z4511,Z632,Z632⟩,⟨(R u32 Z1633 32),Z5423,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R Z6587 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3154 u121 121),(R (R Z7502 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z908 u50 50),Z4935,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1873,Z5697,Z1873,Z1873⟩,⟨(R u113 Z2506 113),Z6985,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R (R Z7650 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1241 96),Z5140,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R Z6049 u83 83),Z2030,Z2030⟩,⟨(R u118 Z2778 118),(R Z7124 u71 71),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3579,Z7842,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3825,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1513 u85 85),Z5301,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4768,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1651 96),Z5537,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨Z3211,(R Z7538 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z1002,Z5055,Z1002,Z1002⟩,⟨(R Z1918 u97 97),Z5751,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2612 113),(R (R Z7057 u71 71) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R (R Z7669 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z1316,Z5173,Z1316,Z1316⟩,⟨(R u112 Z2070 112),(R Z6116 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2802,(R Z7150 u71 71),Z2802,Z2802⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z392 68),Z3859,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1548 96),Z5337,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,(R (R Z6472 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3052,Z7434,Z3052,Z3052⟩⟩,⟨⟨Z738,Z4820,Z738,Z738⟩,⟨Z1730,Z5571,Z1730,Z1730⟩,⟨(R u112 Z2433 112),(R (R Z6919 u75 75) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3264,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u118 Z1134 118),Z5072,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1958 118),Z5827,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2671,(R (R (R Z7083 u21 21) u71 71) u85 85),Z2671,Z2671⟩,⟨Z3493,Z7693,Z3493,Z3493⟩⟩,⟨⟨Z1362,Z5202,Z1362,Z1362⟩,⟨Z2138,(R (R (R Z6246 u21 21) u75 75) u85 85),Z2138,Z2138⟩,⟨Z2833,(R Z7303 u75 75),Z2833,Z2833⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3721,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1425 32),Z5258,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2180 74),(R (R Z6353 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2958,(R (R (R Z7340 u21 21) u75 75) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5396,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,(R Z6536 u99 99),Z2338,Z2338⟩,⟨Z3125,Z7478,Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4910,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3328,(R (R Z7636 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1206 32),Z5122,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,Z5870,Z1996,Z1996⟩,⟨(R u113 Z2724 113),(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3536,Z7766,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z3773,Z263,Z263⟩,⟨Z1476,Z5286,Z1476,Z1476⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6424 u83 83),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z2994 u121 121),(R Z7384 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z639 u9 9),Z4734,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1638 32),Z5488,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z6596 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3164,(R (R Z7506 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4971,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1880,Z5706,Z1880,Z1880⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7003 u99 99),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3397,(R (R (R Z7654 u21 21) u85 85) u99 99),Z3397,Z3397⟩⟩,⟨⟨Z1254,Z5146,Z1254,Z1254⟩,⟨(R u48 Z2039 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2782 118),(R Z7133 u71 71),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3614⟩⟩,⟨⟨⟨Z314,Z3829,Z314,Z314⟩,⟨(R u32 Z1520 32),Z5305,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z6460 u21 21) u85 85) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3033,(R Z7419 u83 83),Z3033,Z3033⟩⟩,⟨⟨Z680,Z4777,Z680,Z680⟩,⟨(R u96 Z1655 96),Z5548,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6692,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3235,Z7545,Z3235,Z3235⟩⟩,⟨⟨(R u68 Z1027 68),Z5060,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1924,Z5767,Z1924,Z1924⟩,⟨Z2646,(R (R Z7064 u71 71) u75 75),Z2646,Z2646⟩,⟨Z3451,(R (R Z7674 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z1335,Z5181,Z1335,Z1335⟩,⟨Z2084,(R (R (R Z6124 u21 21) u71 71) u85 85),Z2084,Z2084⟩,⟨(R Z2810 u51 51),(R Z7160 u71 71),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3647⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3864,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1558 96),Z5356,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R (R Z6481 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3061,Z7443,Z3061,Z3061⟩⟩,⟨⟨Z742,Z4848,Z742,Z742⟩,⟨(R Z1737 u50 50),Z5576,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2437 112),(R Z6933 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7590 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u118 Z1141 118),Z5080,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1963,Z5836,Z1963,Z1963⟩,⟨Z2675,(R Z7088 u71 71),Z2675,Z2675⟩,⟨Z3500,(R Z7701 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z1375,Z5213,Z1375,Z1375⟩,⟨Z2144,(R Z6272 u75 75),Z2144,Z2144⟩,⟨Z2837,(R Z7309 u75 75),Z2837,Z2837⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3699,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨(R Z2162 u10 10),(R (R Z6301 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2865,(R (R (R Z7323 u75 75) u83 83) u99 99),Z2865,Z2865⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3870,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),Z5372,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2326,(R (R Z6488 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3081,Z7451,Z3081,Z3081⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4875,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5586,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2461 48),(R Z6960 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3317,(R (R Z7603 u83 83) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z1165,Z5087,Z1165,Z1165⟩,⟨Z1972,Z5848,Z1972,Z1972⟩,⟨Z2680,(R (R Z7096 u71 71) u83 83),Z2680,Z2680⟩,⟨Z3509,(R Z7735 u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1440 96),Z5263,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,Z6380,Z2198,Z2198⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7353 u75 75) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4055,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1607 96),Z5404,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z6564,Z2343,Z2343⟩,⟨Z3139,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨(R Z1844 u4 4),Z5686,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2481 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3339,(R (R Z7642 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1218 32),Z5132,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2017,Z5914,Z2017,Z2017⟩,⟨(R u118 Z2770 118),(R (R (R Z7115 u21 21) u71 71) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3559,(R Z7792 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3799,Z288,Z288⟩,⟨Z1498,Z5291,Z1498,Z1498⟩,⟨(R u48 Z2247 48),(R Z6448 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3005,(R (R Z7399 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z647,Z4751,Z647,Z647⟩,⟨(R u96 Z1644 96),Z5524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6608,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3182 u54 54),Z7512,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5007,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,Z5727,Z1891,Z1891⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7009,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3428,(R (R Z7660 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5160,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z6074,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2787,(R (R Z7141 u71 71) u99 99),Z2787,Z2787⟩,Z3619⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3847,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1531 32),Z5312,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3044,(R (R Z7426 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z714 74),Z4791,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5560,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),(R Z6887 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3251,(R (R (R Z7567 u21 21) u83 83) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u68 Z1034 68),Z5065,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1950 u54 54),Z5788,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7069 u71 71) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3458,(R (R Z7683 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u74 Z1343 74),Z5186,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6142 u71 71),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2820,(R Z7172 u71 71),Z2820,Z2820⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z3706,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R Z1409 u75 75),Z5247,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2167,Z6312,Z2167,Z2167⟩,⟨(R u118 Z2870 118),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨(R u32 Z1578 32),Z5380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,(R Z6498 u99 99),Z2331,Z2331⟩,⟨Z3103,(R Z7458 u99 99),Z3103,Z3103⟩⟩,⟨⟨Z777,Z4899,Z777,Z777⟩,⟨(R Z1787 u3 3),Z5649,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2468 48),(R Z6964 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3321,(R Z7609 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5100,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1988,Z5857,Z1988,Z1988⟩,⟨(R u49 Z2698 49),(R (R Z7101 u71 71) u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3515,Z7747,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u96 Z1450 96),Z5267,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2205,Z2205⟩,⟨Z2985,(R Z7358 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z621,Z4211,Z621,Z621⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6574 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3151,(R Z7499 u83 83),Z3151,Z3151⟩⟩,⟨⟨(R Z905 u50 50),Z4931,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u68 Z1863 68),Z5694,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2485 112),Z6982,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3385,(R (R Z7646 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u71 71),Z5951,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u118 Z2775 118),(R (R Z7119 u71 71) u99 99),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3821,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1505,Z5296,Z1505,Z1505⟩,⟨(R u48 Z2254 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7405,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4762,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5530,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6644,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u118 Z3193 118),Z7520,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z993,Z5036,Z993,Z993⟩,⟨Z1896,Z5745,Z1896,Z1896⟩,⟨(R u113 Z2558 113),Z7032,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R (R Z7665 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5168,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z6090,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,(R Z7146 u71 71),Z2796,Z2796⟩,Z3635⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3855,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1535 32),Z5333,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,(R (R Z6469 u21 21) u85 85),Z2304,Z2304⟩,⟨(R Z3048 u121 121),(R (R Z7431 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z735,Z4807,Z735,Z735⟩,⟨Z1723,Z5565,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R (R Z6892 u71 71) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3260,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z1112,Z5069,Z1112,Z1112⟩,⟨Z1955,Z5813,Z1955,Z1955⟩,⟨Z2662,(R Z7078 u71 71),Z2662,Z2662⟩,⟨Z3467,(R (R Z7687 u21 21) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u74 Z1353 74),Z5197,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6236 u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2827,(R (R Z7298 u75 75) u99 99),Z2827,Z2827⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z3713,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1419 32),Z5252,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2172 74),Z6336,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u118 Z2879 118),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z535 u9 9),Z3879,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1582 32),Z5391,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z6524,Z2335,Z2335⟩,⟨Z3109,Z7468,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4904,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z6969 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3325,(R (R Z7633 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5109,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1993,Z5862,Z1993,Z1993⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7106 u71 71) u83 83),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3531,Z7757,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z260,Z3767,Z260,Z260⟩,⟨(R u96 Z1458 96),Z5277,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,(R (R Z6414 u83 83) u99 99),Z2218,Z2218⟩,⟨Z2991,(R Z7371 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z633,Z4717,Z633,Z633⟩,⟨(R u32 Z1634 32),Z5453,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),(R Z6588 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3156 u121 121),(R (R (R Z7503 u21 21) u85 85) u99 99),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z920,Z4936,Z920,Z920⟩,⟨Z1874,Z5701,Z1874,Z1874⟩,⟨(R u113 Z2507 113),Z6989,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R (R Z7651 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6050 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2779 118),(R Z7126 u71 71),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3589,Z7849,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z308,Z3826,Z308,Z308⟩,⟨(R Z1514 u85 85),Z5302,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3030,(R Z7413 u83 83),Z3030,Z3030⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4769,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z5543,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6664,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3222,Z7539,Z3222,Z3222⟩⟩,⟨⟨Z1004,Z5057,Z1004,Z1004⟩,⟨(R (R Z1920 u69 69) u97 97),Z5760,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2626 u83 83) u99 99),(R (R Z7058 u71 71) u75 75),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,⟨Z3443,(R (R Z7670 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨Z1325,Z5177,Z1325,Z1325⟩,⟨(R u112 Z2071 112),(R (R (R Z6121 u21 21) u71 71) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2803,(R Z7152 u71 71),Z2803,Z2803⟩,Z3642⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3860,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1549 96),Z5338,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,(R (R Z6477 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3054,(R Z7435 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z739,Z4824,Z739,Z739⟩,⟨(R Z1733 u50 50),Z5573,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2434 112),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u118 Z1137 118),Z5076,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1959,Z5831,Z1959,Z1959⟩,⟨Z2672,(R Z7085 u71 71),Z2672,Z2672⟩,⟨Z3495,Z7694,Z3495,Z3495⟩⟩,⟨⟨Z1363,Z5203,Z1363,Z1363⟩,⟨Z2139,(R (R (R Z6248 u21 21) u75 75) u85 85),Z2139,Z2139⟩,⟨Z2834,(R Z7304 u75 75),Z2834,Z2834⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3733,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1426 32),Z5259,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2182 74),(R (R Z6354 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2959,(R (R (R Z7341 u21 21) u75 75) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z3883,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1602 96),Z5397,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6540,Z2339,Z2339⟩,⟨(R Z3127 u57 57),Z7484,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4912,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1824,Z5671,Z1824,Z1824⟩,⟨(R u112 Z2477 112),(R (R (R Z6973 u21 21) u85 85) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3331,(R (R Z7637 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1209 32),Z5127,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z5871,Z1999,Z1999⟩,⟨(R u118 Z2763 118),(R (R (R Z7110 u21 21) u71 71) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3540,(R Z7773 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z265,Z3774,Z265,Z265⟩,⟨Z1478,Z5287,Z1478,Z1478⟩,⟨(R Z2238 u75 75),(R Z6428 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z2995 u121 121),(R Z7385 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z640 u9 9),Z4736,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1639 32),Z5497,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),(R Z6598 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3168,(R (R Z7508 u21 21) u85 85),Z3168,Z3168⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4992,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1881,Z5707,Z1881,Z1881⟩,⟨(R u113 Z2550 113),(R Z7005 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R (R (R Z7656 u21 21) u85 85) u99 99),Z3399,Z3399⟩⟩,⟨⟨Z1255,Z5147,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R (R Z6055 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2783 118),(R Z7134 u71 71),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3615⟩⟩,⟨⟨⟨Z315,Z3830,Z315,Z315⟩,⟨(R u32 Z1521 32),Z5306,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3034,(R Z7422 u83 83),Z3034,Z3034⟩⟩,⟨⟨(R Z694 u10 10),Z4778,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z5549,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6704,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3236,Z7550,Z3236,Z3236⟩⟩,⟨⟨Z1028,Z5061,Z1028,Z1028⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨Z2647,(R (R Z7065 u71 71) u75 75),Z2647,Z2647⟩,⟨Z3452,(R (R Z7675 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z1336 74),Z5182,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2104 u57 57),(R Z6128 u71 71),(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨(R Z2812 u51 51),(R Z7161 u71 71),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3649⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3866,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1559 96),Z5357,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,(R (R Z6482 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3075,Z7445,Z3075,Z3075⟩⟩,⟨⟨Z747,Z4854,Z747,Z747⟩,⟨Z1749,Z5581,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7597 u83 83) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1142 u85 85),Z5081,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1966 118),Z5837,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2676,(R Z7089 u71 71),Z2676,Z2676⟩,⟨Z3501,(R Z7702 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z1376,Z5217,Z1376,Z1376⟩,⟨Z2150,(R Z6280 u75 75),Z2150,Z2150⟩,⟨Z2838,(R (R Z7311 u75 75) u99 99),Z2838,Z2838⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1399,Z5233,Z1399,Z1399⟩,⟨Z2164,(R (R Z6302 u21 21) u85 85),Z2164,Z2164⟩,⟨(R Z2866 u54 54),(R (R Z7324 u75 75) u83 83),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3872,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1575 32),Z5374,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,(R (R Z6489 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3082,Z7452,Z3082,Z3082⟩⟩,⟨⟨(R Z773 u75 75),Z4880,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5597,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2462 48),(R Z6961 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3318,(R (R Z7604 u83 83) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z1167,Z5091,Z1167,Z1167⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨Z2681,(R (R (R Z7098 u71 71) u83 83) u99 99),Z2681,Z2681⟩,⟨Z3510,(R Z7738 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3759,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1444 96),Z5264,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2200,Z6392,Z2200,Z2200⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7354 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4121,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1608 96),Z5406,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨Z3140,(R Z7491 u83 83),Z3140,Z3140⟩⟩,⟨⟨Z894,Z4927,Z894,Z894⟩,⟨(R u68 Z1857 68),Z5687,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2482 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3341,(R (R (R Z7643 u21 21) u85 85) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1219 32),Z5133,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2024 u99 99),Z5930,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2771 118),(R (R (R Z7116 u21 21) u71 71) u85 85),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3560,(R Z7794 u99 99),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3800,Z289,Z289⟩,⟨Z1499,Z5292,Z1499,Z1499⟩,⟨(R u48 Z2248 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3006,Z7401,Z3006,Z3006⟩⟩,⟨⟨Z648,Z4752,Z648,Z648⟩,⟨(R u96 Z1645 96),Z5525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6616,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3184 u54 54),Z7515,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z989,Z5023,Z989,Z989⟩,⟨Z1892,Z5733,Z1892,Z1892⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7010,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3430,(R (R Z7661 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z1281,Z5164,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6076,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2789,(R (R Z7143 u71 71) u99 99),Z2789,Z2789⟩,Z3620⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3848,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1532 32),Z5328,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3045,(R (R Z7427 u21 21) u85 85),Z3045,Z3045⟩⟩,⟨⟨(R u74 Z715 74),Z4793,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5562,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z6888 u71 71) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3252,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z1037 u83 83),Z5066,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1951,Z5795,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7070 u21 21) u71 71) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3460,(R (R Z7684 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u74 Z1347 74),Z5189,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,(R Z6148 u71 71),Z2110,Z2110⟩,⟨Z2821,(R (R (R Z7295 u21 21) u75 75) u85 85),Z2821,Z2821⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z3707,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5248,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u74 Z2169 74),(R Z6314 u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2872,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨(R u32 Z1579 32),Z5381,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z6499 u99 99),Z2332,Z2332⟩,⟨Z3104,(R Z7459 u99 99),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4900,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5651,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2469 48),(R Z6965 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3322,(R Z7610 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5104,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1989,Z5858,Z1989,Z1989⟩,⟨(R (R Z2705 u21 21) u54 54),(R (R Z7103 u71 71) u83 83),(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩,⟨Z3527,Z7753,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z257,Z3763,Z257,Z257⟩,⟨(R u96 Z1451 96),Z5271,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2207,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2207,Z2207⟩,⟨Z2987,(R Z7359 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z622,Z4399,Z622,Z622⟩,⟨(R u32 Z1630 32),Z5416,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),(R Z6579 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3152 u121 121),(R Z7500 u83 83),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z906 u50 50),Z4932,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1865 u99 99),Z5695,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2487 112),(R Z6983 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3386,(R (R Z7648 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u96 Z1236 96),Z5138,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6032 u71 71),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨(R u118 Z2776 118),(R Z7120 u71 71),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3572,Z7813,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3823,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1508,Z5298,Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7408,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4763,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5531,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6646,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u118 Z3201 118),(R Z7522 u99 99),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z996,Z5045,Z996,Z996⟩,⟨Z1897,Z5746,Z1897,Z1897⟩,⟨(R u113 Z2602 113),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3436,(R (R Z7666 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z1307,Z5170,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6092,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R Z7148 u71 71),Z2797,Z2797⟩,Z3637⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3856,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1546 96),Z5334,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R (R Z6470 u21 21) u85 85),Z2305,Z2305⟩,⟨(R Z3049 u121 121),(R (R Z7432 u21 21) u85 85),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z736,Z4817,Z736,Z736⟩,⟨Z1725,Z5566,Z1725,Z1725⟩,⟨(R u112 Z2431 112),(R Z6893 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3261,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5070,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1956 118),Z5815,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2663,(R Z7079 u71 71),Z2663,Z2663⟩,⟨Z3488,(R Z7688 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z1355,Z5200,Z1355,Z1355⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6244 u75 75) u83 83),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2830,(R Z7300 u75 75),Z2830,Z2830⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z3716,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u32 Z1420 32),Z5253,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2177 74),Z6340,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2891,(R (R (R Z7337 u21 21) u75 75) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3880,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5393,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,Z6528,Z2336,Z2336⟩,⟨Z3115,Z7473,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4906,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R Z6970 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3326,(R (R (R Z7634 u21 21) u85 85) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z1201,Z5110,Z1201,Z1201⟩,⟨Z1994,Z5865,Z1994,Z1994⟩,⟨(R u113 Z2718 113),(R (R (R Z7107 u21 21) u71 71) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3533,Z7763,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z261,Z3769,Z261,Z261⟩,⟨Z1466,Z5279,Z1466,Z1466⟩,⟨Z2227,(R (R Z6416 u83 83) u99 99),Z2227,Z2227⟩,⟨Z2992,(R Z7377 u75 75),Z2992,Z2992⟩⟩,⟨⟨Z634,Z4719,Z634,Z634⟩,⟨(R u32 Z1635 32),Z5459,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),(R Z6592 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3157 u121 121),(R (R Z7504 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z927,Z4957,Z927,Z927⟩,⟨Z1875,Z5703,Z1875,Z1875⟩,⟨(R u113 Z2511 113),(R Z6992 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3394,(R (R (R Z7652 u21 21) u85 85) u99 99),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1245 96),Z5144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z6051 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),(R (R Z7128 u71 71) u99 99),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3594,Z7852,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z309,Z3827,Z309,Z309⟩,⟨Z1515,Z5303,Z1515,Z1515⟩,⟨(R u112 Z2269 112),(R (R (R Z6457 u21 21) u85 85) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3031,(R (R Z7414 u83 83) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z671,Z4773,Z671,Z671⟩,⟨(R u96 Z1653 96),Z5545,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z6668,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3228,Z7540,Z3228,Z3228⟩⟩,⟨⟨(R Z1014 u4 4),Z5058,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5764,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2628,(R (R (R Z7059 u71 71) u75 75) u99 99),Z2628,Z2628⟩,⟨Z3445,(R (R Z7671 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z1330 u10 10),Z5178,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2073 112),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2807,(R Z7154 u71 71),Z2807,Z2807⟩,Z3644⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3861,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1556 96),Z5339,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R (R Z6478 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3055,Z7438,Z3055,Z3055⟩⟩,⟨⟨Z740,Z4843,Z740,Z740⟩,⟨(R Z1735 u50 50),Z5574,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6923 u75 75) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u118 Z1139 118),Z5077,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),Z5833,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2673,(R (R Z7086 u71 71) u99 99),Z2673,Z2673⟩,⟨Z3496,(R Z7697 u99 99),Z3496,Z3496⟩⟩,⟨⟨Z1371,Z5206,Z1371,Z1371⟩,⟨Z2141,(R Z6252 u75 75),Z2141,Z2141⟩,⟨Z2835,(R Z7306 u75 75),Z2835,Z2835⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3735,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1430 32),Z5260,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,(R (R Z6355 u21 21) u85 85),Z2183,Z2183⟩,⟨Z2962,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u10 10),Z3884,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),Z5399,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6548,Z2340,Z2340⟩,⟨(R Z3128 u57 57),Z7485,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4915,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,Z5679,Z1826,Z1826⟩,⟨(R u112 Z2478 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3333,(R (R Z7639 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1210 32),Z5128,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,Z5872,Z2001,Z2001⟩,⟨(R u118 Z2764 118),(R (R (R Z7111 u21 21) u71 71) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3553,(R Z7774 u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1482,Z5288,Z1482,Z1482⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6436 u83 83),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R Z2996 u121 121),(R Z7386 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z642,Z4739,Z642,Z642⟩,⟨(R u32 Z1640 32),Z5505,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),(R Z6600 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3179 u54 54),(R (R Z7509 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z941,Z4994,Z941,Z941⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R Z7006 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3424,(R (R (R Z7657 u21 21) u85 85) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z1275 u9 9),Z5151,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2044 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2784 118),(R (R Z7137 u71 71) u99 99),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3616⟩⟩,⟨⟨⟨Z316,Z3831,Z316,Z316⟩,⟨(R u32 Z1522 32),Z5308,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3035,(R (R Z7423 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z695,Z4779,Z695,Z695⟩,⟨(R u96 Z1657 96),Z5550,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6708,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3248,Z7551,Z3248,Z3248⟩⟩,⟨⟨(R u68 Z1029 68),Z5062,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1929,Z5784,Z1929,Z1929⟩,⟨Z2648,(R (R Z7066 u71 71) u75 75),Z2648,Z2648⟩,⟨Z3454,(R (R Z7676 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u74 Z1339 74),Z5183,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2105 u9 9),(R (R Z6134 u71 71) u99 99),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2813 u51 51),(R Z7167 u71 71),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3867,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5361,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2317,(R (R Z6483 u21 21) u85 85),Z2317,Z2317⟩,⟨Z3077,Z7446,Z3077,Z3077⟩⟩,⟨⟨Z748,Z4866,Z748,Z748⟩,⟨(R Z1759 u97 97),Z5582,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2457 48),(R Z6946 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7598 u83 83) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1148,Z5082,Z1148,Z1148⟩,⟨(R u118 Z1967 118),Z5839,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2677,(R Z7091 u71 71),Z2677,Z2677⟩,⟨Z3503,(R Z7703 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z1378,Z5224,Z1378,Z1378⟩,⟨(R Z2158 u10 10),(R Z6284 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2839,(R Z7312 u75 75),Z2839,Z2839⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1407 u75 75) u83 83),Z5236,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2165,(R (R Z6304 u21 21) u85 85),Z2165,Z2165⟩,⟨(R u118 Z2867 118),(R (R Z7325 u75 75) u83 83),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨(R u32 Z1576 32),Z5376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R (R Z6490 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3092,(R Z7455 u99 99),Z3092,Z3092⟩⟩,⟨⟨(R Z774 u71 71),Z4881,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R (R Z6962 u83 83) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3319,(R Z7606 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R Z1172 u21 21),Z5094,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1978,Z5852,Z1978,Z1978⟩,⟨(R u49 Z2692 49),(R (R Z7099 u71 71) u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3512,Z7741,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1445 96),Z5265,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,(R (R (R Z6401 u21 21) u83 83) u85 85),Z2203,Z2203⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7355 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,⟨(R u32 Z1627 32),Z5407,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,(R Z6570 u99 99),Z2345,Z2345⟩,⟨Z3141,(R (R Z7492 u83 83) u99 99),Z3141,Z3141⟩⟩,⟨⟨Z895,Z4929,Z895,Z895⟩,⟨(R u68 Z1859 68),Z5691,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2483 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3372,(R (R Z7644 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z1221 32),Z5134,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5942,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R u118 Z2773 118),(R (R (R Z7117 u21 21) u71 71) u85 85),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3561,(R Z7795 u99 99),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z293,Z3806,Z293,Z293⟩,⟨Z1502,Z5293,Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3009,Z7403,Z3009,Z3009⟩⟩,⟨⟨Z654,Z4757,Z654,Z654⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6620,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u118 Z3189 118),Z7516,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z990,Z5028,Z990,Z990⟩,⟨Z1893,Z5743,Z1893,Z1893⟩,⟨(R u113 Z2556 113),Z7013,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,(R (R Z7663 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5166,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z6088,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2790,(R (R Z7144 u71 71) u99 99),Z2790,Z2790⟩,Z3632⟩⟩,⟨⟨⟨Z353,Z3852,Z353,Z353⟩,⟨(R u32 Z1533 32),Z5330,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R Z6467 u21 21) u85 85),Z2295,Z2295⟩,⟨(R Z3046 u121 121),(R (R Z7428 u21 21) u85 85),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z721,Z4797,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5563,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2428 112),(R (R (R Z6889 u21 21) u71 71) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3253,(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),Z3253,Z3253⟩⟩,⟨⟨Z1095,Z5067,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z5801,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2659,(R (R Z7073 u71 71) u99 99),Z2659,Z2659⟩,⟨Z3463,(R (R Z7685 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u74 Z1349 74),Z5191,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6160 u71 71),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2822,(R Z7296 u75 75),Z2822,Z2822⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z3708,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u32 Z1414 32),Z5250,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,Z6318,Z2170,Z2170⟩,⟨Z2873,(R (R (R (R Z7334 u21 21) u75 75) u85 85) u99 99),Z2873,Z2873⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3877,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5389,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6506,Z2333,Z2333⟩,⟨Z3105,(R Z7460 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4902,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5657,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6967 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3323,(R Z7616 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5107,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7104 u71 71) u83 83),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3528,Z7755,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z258,Z3764,Z258,Z258⟩,⟨(R u96 Z1452 96),Z5272,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,(R Z6408 u83 83),Z2209,Z2209⟩,⟨Z2988,(R Z7360 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z628,Z4509,Z628,Z628⟩,⟨(R u32 Z1632 32),Z5417,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R Z6580 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3153 u121 121),(R (R Z7501 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z907 u50 50),Z4934,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6984,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3388,(R (R Z7649 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z1238 96),Z5139,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2029 u71 71) u99 99),Z6046,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R u118 Z2777 118),(R Z7122 u71 71),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3575,Z7841,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3824,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1511,Z5299,Z1511,Z1511⟩,⟨(R u48 Z2259 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7410,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4764,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),Z5534,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6650,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3207,Z7523,Z3207,Z3207⟩⟩,⟨⟨Z998,Z5053,Z998,Z998⟩,⟨Z1899,Z5749,Z1899,Z1899⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7056 u21 21) u71 71) u75 75) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,(R (R Z7667 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z1312,Z5172,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6094,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2801,(R Z7149 u71 71),Z2801,Z2801⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z391 68),Z3857,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1547 96),Z5336,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R (R Z6471 u21 21) u85 85),Z2306,Z2306⟩,⟨(R Z3051 u121 121),(R (R Z7433 u21 21) u85 85),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z737,Z4818,Z737,Z737⟩,⟨Z1727,Z5570,Z1727,Z1727⟩,⟨(R u112 Z2432 112),(R Z6899 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3262,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z1121 u54 54),Z5071,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1957,Z5816,Z1957,Z1957⟩,⟨Z2665,(R (R Z7082 u71 71) u83 83),Z2665,Z2665⟩,⟨Z3489,Z7691,Z3489,Z3489⟩⟩,⟨⟨Z1360,Z5201,Z1360,Z1360⟩,⟨Z2136,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2136,Z2136⟩,⟨Z2831,(R Z7301 u75 75),Z2831,Z2831⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3719,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1424 32),Z5256,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2178 74),Z6348,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2946,(R (R (R Z7339 u21 21) u75 75) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3881,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5395,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z6532,Z2337,Z2337⟩,⟨Z3121,Z7476,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4909,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,Z5666,Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R (R Z6971 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3327,(R (R Z7635 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u32 Z1203 32),Z5113,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,Z5867,Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R (R (R Z7108 u21 21) u71 71) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3534,Z7764,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z262,Z3771,Z262,Z262⟩,⟨Z1472,Z5280,Z1472,Z1472⟩,⟨(R Z2236 u99 99),(R Z6422 u83 83),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2993 u121 121),(R Z7381 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z638,Z4733,Z638,Z638⟩,⟨(R u32 Z1636 32),Z5473,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z6594 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3158,(R (R Z7505 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4960,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1879,Z5704,Z1879,Z1879⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7001 u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3395,(R (R (R Z7653 u21 21) u85 85) u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1247 96),Z5145,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2781 118),(R Z7129 u71 71),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3613⟩⟩,⟨⟨⟨Z310,Z3828,Z310,Z310⟩,⟨(R Z1516 u85 85),Z5304,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),(R (R (R Z6458 u21 21) u85 85) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3032,(R Z7417 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z679,Z4775,Z679,Z679⟩,⟨(R u96 Z1654 96),Z5547,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z6672,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3234,Z7544,Z3234,Z3234⟩⟩,⟨⟨(R Z1015 u4 4),Z5059,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5766,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2645,(R (R Z7062 u71 71) u75 75),Z2645,Z2645⟩,⟨Z3446,(R (R Z7672 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R Z1333 u10 10),Z5179,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,(R (R (R Z6123 u21 21) u71 71) u85 85),Z2083,Z2083⟩,⟨(R Z2808 u51 51),(R Z7159 u71 71),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3645⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3863,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1557 96),Z5353,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R (R Z6480 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3056,Z7442,Z3056,Z3056⟩⟩,⟨⟨Z741,Z4847,Z741,Z741⟩,⟨(R Z1736 u50 50),Z5575,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2436 112),(R Z6924 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7578 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u118 Z1140 118),Z5078,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),Z5834,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2674,(R Z7087 u71 71),Z2674,Z2674⟩,⟨Z3498,(R Z7699 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z1374,Z5211,Z1374,Z1374⟩,⟨Z2142,(R Z6264 u75 75),Z2142,Z2142⟩,⟨Z2836,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2836,Z2836⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1431 32),Z5261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R (R Z6356 u21 21) u85 85),Z2189,Z2189⟩,⟨Z2965,(R (R Z7344 u75 75) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u4 4),Z3885,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1604 96),Z5401,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6556,Z2341,Z2341⟩,⟨(R Z3130 u57 57),Z7487,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4916,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1839,Z5680,Z1839,Z1839⟩,⟨(R u112 Z2479 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3335,(R (R Z7640 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1215 32),Z5130,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,Z5879,Z2002,Z2002⟩,⟨(R u118 Z2768 118),(R (R (R Z7112 u21 21) u71 71) u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3555,(R Z7784 u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z272,Z3794,Z272,Z272⟩,⟨Z1485,Z5289,Z1485,Z1485⟩,⟨Z2242,(R Z6440 u83 83),Z2242,Z2242⟩,⟨(R Z2997 u121 121),(R Z7395 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z643 u9 9),Z4742,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1642 32),Z5507,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6604,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3180 u54 54),(R (R Z7510 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5000,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1886,Z5720,Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R Z7007 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3425,(R (R (R Z7658 u21 21) u85 85) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5156,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z6058,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2785 118),(R (R Z7138 u71 71) u99 99),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3617⟩⟩,⟨⟨⟨Z320,Z3832,Z320,Z320⟩,⟨(R u32 Z1523 32),Z5309,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3042,(R (R Z7424 u21 21) u85 85),Z3042,Z3042⟩⟩,⟨⟨(R Z697 u10 10),Z4782,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z5551,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6710,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3249,Z7554,Z3249,Z3249⟩⟩,⟨⟨Z1030,Z5063,Z1030,Z1030⟩,⟨Z1931,Z5785,Z1931,Z1931⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7067 u71 71) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3455,(R (R Z7677 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u74 Z1341 74),Z5184,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6135 u71 71) u99 99),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2818,(R Z7168 u71 71),Z2818,Z2818⟩,Z3653⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3868,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨Z2318,(R (R Z6484 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3078,Z7447,Z3078,Z3078⟩⟩,⟨⟨Z749,Z4868,Z749,Z749⟩,⟨(R (R Z1760 u66 66) u97 97),Z5583,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7601 u83 83) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1154,Z5083,Z1154,Z1154⟩,⟨(R u118 Z1969 118),Z5841,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2678,(R Z7092 u71 71),Z2678,Z2678⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩,⟨⟨Z1380,Z5227,Z1380,Z1380⟩,⟨(R Z2159 u10 10),(R Z6288 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2840,(R Z7313 u75 75),Z2840,Z2840⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33955 ok33955)
