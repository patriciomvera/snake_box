import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27991 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1135002771931029550) (lf 1107983372787417138) (lf 548875)) (node (lf 3825541145) (lf 9150404808059149271080) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1157522970835828758) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 108863597101106) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 963870386419859607) (lf 9298239956233342550032) (lf 8781695125257353756746) (lf 963870386419859607)) (node (lf 17114325179) (lf 9298059828740921819182) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 141300532297796) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 945833992576598030) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 7822203199355556839452) (lf 29140078370853) (lf 29140078370853)) (node (lf 118761216090310) (lf 9150512904345811009594) (lf 118761216090310) (lf 118761216090310)) (node (lf 16175145129) (lf 15972810760) (lf 16175145129) (lf 16175145129)) (node (lf 3162439) (lf 7748542320551616135190) (lf 3162439) (lf 3162439))) (node (node (lf 3288670225) (lf 7379481342685233922078) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1319041) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 1126035154961088520) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539313) (lf 129749620391972) (lf 3539313) (lf 3539313)))) (node (node (node (lf 43432789811215) (lf 1080981565829988419) (lf 909835981346619460) (lf 43432789811215)) (node (lf 67624193450011) (lf 7896134297435675148328) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 1157516374034399258) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 115462009143366) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738707979) (lf 8855193843688383250456) (lf 9076897092324469669996) (lf 50031738707979)) (node (lf 401441) (lf 8855419035764380090414) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 1062958374515998790) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 909805195021025294) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 7600896313666168111132) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631403723) (lf 9372062984415078187066) (lf 14631403723) (lf 14631403723)) (node (lf 139104396091565) (lf 945838390622994440) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 801725399423025178) (lf 3359055) (lf 3359055))) (node (node (lf 168229171789875) (lf 8043618172535514284062) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157712302146) (lf 134151224066056) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537855774774) (lf 10066624534) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3187075) (lf 1098989367538040868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10035389090458612408334) (lf 7822122127965194256400) (lf 1071972167417741380) (lf 10035389090458612408334)) (node (lf 1126003273486450842) (lf 9298275998224501112872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139035) (lf 115454224138273) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056889) (lf 130855977467986) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224602) (lf 7896161310237346398232) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 7896107283534492270646) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 1157555960211685458) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 8707908115977032499214) (lf 3326247) (lf 3326247))) (node (node (lf 163830319906826) (lf 7896134290838605381660) (lf 163830319906826) (lf 163830319906826)) (node (lf 61028197556295) (lf 9372026963314640552008) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114734831) (lf 134148203511816) (lf 17114734831) (lf 17114734831)) (node (lf 3539287) (lf 9002812833374113513498) (lf 3539287) (lf 3539287))) (node (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 16443449557) (lf 17248698450) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955257345633878072) (lf 10335322138) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3441023) (lf 7748434242956652068902) (lf 3441023) (lf 3441023)))) (node (node (node (lf 116560313417880) (lf 7895990169053459496976) (lf 9002956972751445442630) (lf 116560313417880)) (node (lf 16980091061) (lf 8855256906177794457646) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1157554857747251238) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 7305586271203111387150) (lf 3326211) (lf 3326211))) (node (node (lf 105014031999119) (lf 9297870667660967264284) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762355195970) (lf 9371909859828724056118) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1908903) (lf 1157562559160598638) (lf 1908903) (lf 1908903)) (node (lf 3424567) (lf 1071939182068531222) (lf 3424567) (lf 3424567))) (node (node (lf 61026049777679) (lf 9298239962830412316700) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 8855401042256591503444) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 127550328700936) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178857) (lf 91264028819492) (lf 3178857) (lf 3178857))) (node (node (lf 105015642841255) (lf 9372080983420424912926) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 1157522970298957838) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 15972810788) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 963857187447791646) (lf 8781559997477323096102) (lf 963857187447791646) (lf 963857187447791646))))) (node (node (node (node (lf 40134926016521) (lf 1116992771199623222) (lf 8781541989675883348018) (lf 40134926016521)) (node (lf 12416639145) (lf 7600896320263237877800) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1044923634303172630) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 130853829984306) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 6862891440528599253016) (lf 9076870052035007725642) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 8855364992568851546158) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 127554154201156) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 1125977980355772430) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 127557846040777) (lf 8043744288718243676218) (lf 127557846040777) (lf 127557846040777)) (node (lf 136905372803273) (lf 693632409685573640) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 8707809041183276679190) (lf 3293511) (lf 3293511))) (node (node (lf 11879702697) (lf 8855220868584682405918) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 2105352) (lf 14027448521) (lf 14027448521)) (node (lf 138555110105300) (lf 91268994875406) (lf 138555110105300) (lf 138555110105300)) (node (lf 3211639) (lf 137447141310500) (lf 3211639) (lf 3211639)))) (node (node (node (lf 9961448981879765196810) (lf 1144046255204073539) (lf 1071965570347876420) (lf 9961448981879765196810)) (node (lf 8254873627) (lf 9371873823335123632168) (lf 8254873627) (lf 8254873627)) (node (lf 52232909905947) (lf 909815645750247450) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889951) (lf 134153707094086) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10404369013426501148682) (lf 7600878297068635340824) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 9298239972726016966702) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1157559257941311558) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 1071934784022282254) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582280) (lf 8855274910680699322396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114947140) (lf 9150512912042392404040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554573168812) (lf 1107967979624251400) (lf 138554573168812) (lf 138554573168812)) (node (lf 3227987) (lf 1098962979258662938) (lf 3227987) (lf 3227987))) (node (node (lf 12483723443) (lf 9371783745845017919518) (lf 12483723443) (lf 12483723443)) (node (lf 14631469267) (lf 10805690382) (lf 14631469267) (lf 14631469267)) (node (lf 16712130775) (lf 108861718052886) (lf 16712130775) (lf 16712130775)) (node (lf 3309947) (lf 1098993765584617508) (lf 3309947) (lf 3309947)))) (node (node (node (lf 936845490254913678) (lf 6198817656675055681552) (lf 1099005860212703300) (lf 936845490254913678)) (node (lf 8389107771) (lf 9297996777246626889772) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 141303216980004) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 130857453863016) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 9298239960631389061144) (lf 52228882915351) (lf 52228882915351)) (node (lf 581699) (lf 9371846809433940754486) (lf 581699) (lf 581699)) (node (lf 2105565) (lf 1157555961688080488) (lf 2105565) (lf 2105565)) (node (lf 3260715) (lf 9224443971639603740686) (lf 3260715) (lf 3260715))) (node (node (lf 7315234853) (lf 7896161312436369653788) (lf 7315234853) (lf 7315234853)) (node (lf 52232104501263) (lf 9372026965513663807564) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735727) (lf 91264028819464) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408225) (lf 909811792090791962) (lf 3408225) (lf 3408225))) (node (node (lf 30239992635415) (lf 8855392005370522796062) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 15973228654) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 127553684439066) (lf 136905641107641) (lf 136905641107641)) (node (lf 711647910458277904) (lf 909818389160558630) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 9224416980828165046342) (lf 47832447000599)) (node (lf 4228341807) (lf 7527109347266800336942) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1125991177113255974) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 9224047654872394416142) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 7379454319987958022172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430052551) (lf 9372062982216054931510) (lf 14430052551) (lf 14430052551)) (node (lf 2023623) (lf 9529573384) (lf 2023623) (lf 2023623)) (node (lf 3408193) (lf 7748380190965030502422) (lf 3408193) (lf 3408193))) (node (node (lf 855780697969049742) (lf 6862945487022662680606) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781587041621250719886) (lf 9372026969911710318676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107210014896) (lf 945864778902454280) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3178861) (lf 1044926379994693668) (lf 3178861) (lf 3178861))) (node (node (lf 7010591510958326464662) (lf 7600842277067709333544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1157536164438687758) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654890217690) (lf 97867675353126) (lf 139654890217690) (lf 139654890217690)) (node (lf 1080958476085649452) (lf 8560235097389424853030) (lf 1080958476085649452) (lf 1080958476085649452))))) (node (node (node (node (lf 1812062219) (lf 954865381221621818) (lf 8560199075189475590194) (lf 1812062219)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1071945232067444758) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 13288128580) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 8855139800492854706200) (lf 9003056058540317540434) (lf 1269787)) (node (lf 516145) (lf 7896161322331974303790) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 141303216980036) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 9076545759876487626766) (lf 3195163) (lf 3195163))) (node (node (lf 161631833489447) (lf 6863008536317934354460) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081278475) (lf 8855419042361449857082) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621220008) (lf 945833992576417800) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162443) (lf 9003056025554968707094) (lf 3162443) (lf 3162443))) (node (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 10805084168) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982617780) (lf 111060204470286) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3342711) (lf 1062958370958917668) (lf 3342711) (lf 3342711)))) (node (node (node (lf 95668115996815) (lf 7600743184681767469072) (lf 1044946171204288580) (lf 95668115996815)) (node (lf 105015911276699) (lf 9371900844932887904296) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694811) (lf 1157554856941944858) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 127556905664586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119857371906203) (lf 8855274908481676066840) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548473) (lf 8043618184630142189620) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 1157540566511796298) (lf 761945) (lf 761945)) (node (lf 3260709) (lf 7453376396575170412558) (lf 3260709) (lf 3260709))) (node (node (lf 127555698237606) (lf 7600959364060951412764) (lf 127555698237606) (lf 127555698237606)) (node (lf 120960239378634) (lf 8855392028460266979400) (lf 120960239378634) (lf 120960239378634)) (node (lf 1957999) (lf 891797393312530440) (lf 1957999) (lf 1957999)) (node (lf 3375445) (lf 7453232287984164061210) (lf 3375445) (lf 3375445))) (node (node (lf 11363716799950966136868) (lf 8043681222930297585694) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 1318948) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 129752439291926) (lf 17114783927) (lf 17114783927)) (node (lf 3416479) (lf 1099005860212703268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 12147990681) (lf 9297870661063897497616) (lf 1108015258624950340) (lf 12147990681)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 91270270189606) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 134156391448686) (lf 3195139) (lf 3195139))) (node (node (lf 86441664234464075638292494) (lf 6715326497336932417564) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1459208065542299714) (lf 9150512902146787754038) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1777825) (lf 1157562558757945448) (lf 1777825) (lf 1777825)) (node (lf 3457327) (lf 9076491721079005593622) (lf 3457327) (lf 3457327))) (node (node (lf 1433647) (lf 8043744272225569259548) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 9150548944137946316878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1062940778772611080) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 1125984577425801242) (lf 3514795) (lf 3514795))) (node (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 16778535034) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 137449289236506) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 783712101566103580) (lf 1071947978161815590) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 1252047979033116695) (lf 8043681215233716191248) (lf 9224471024023693590598) (lf 1252047979033116695)) (node (lf 4228309023) (lf 8855274920576303972398) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 1157540564901183538) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 8781343811501069385742) (lf 3178761) (lf 3178761))) (node (node (lf 270367) (lf 8043537106642709839900) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 8855337977568157040698) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 11140382728) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 7748434234160559046678) (lf 3522881) (lf 3522881))) (node (node (lf 8781505959783715618958) (lf 7895963155152276619294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1044946171204288520) (lf 2007157) (lf 2007157)) (node (lf 3309935) (lf 909824986230177828) (lf 3309935) (lf 3309935))) (node (node (lf 9076653869361651826838) (lf 8855220874082240544808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1157552657113350158) (lf 122609976533143) (lf 122609976533143)) (node (lf 139654822838458) (lf 115459861659686) (lf 139654822838458) (lf 139654822838458)) (node (lf 900815587818102830) (lf 9076870032243798425638) (lf 900815587818102830) (lf 900815587818102830))))) (node (node (node (node (lf 5033385995) (lf 1080976068271767619) (lf 9003074055346641010738) (lf 5033385995)) (node (lf 1531963) (lf 8855337967672552390696) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157560354231730198) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 15972810820) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 9224444021117626990696) (lf 50031738724379)) (node (lf 499761) (lf 8855401021365870575662) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 945864784204152902) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 7748434229762512535566) (lf 3375389) (lf 3375389))) (node (node (lf 12282306727) (lf 8855256896282189807644) (lf 12282306727) (lf 12282306727)) (node (lf 120410416455883) (lf 9150666026733141884986) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 82465788182536) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342667) (lf 9076870023447705403414) (lf 3342667) (lf 3342667))) (node (node (lf 16174686353) (lf 9297978755151535980574) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 127554154201096) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 134149948997646) (lf 66528440148023) (lf 66528440148023)) (node (lf 3449251) (lf 1126008766681628708) (lf 3449251) (lf 3449251)))) (node (node (node (lf 113261375897743) (lf 5829873768000938803216) (lf 1107996566926999620) (lf 113261375897743)) (node (lf 855787295844221082) (lf 9371909852132142661672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139091) (lf 1157562553523453978) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 135253487173706) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10478164998020239958042) (lf 8855337958876459368472) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 7896044233139708969014) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 1157560357721391178) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 9076707889463073259534) (lf 3211559) (lf 3211559))) (node (node (lf 3154485259) (lf 8855337961075482624028) (lf 3154485259) (lf 3154485259)) (node (lf 129757137731789) (lf 9150548940839411433544) (lf 129757137731789) (lf 129757137731789)) (node (lf 69826438094895) (lf 108856349065224) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490133) (lf 801725400631099418) (lf 3490133) (lf 3490133))) (node (node (lf 134702859460787) (lf 8043699237328807100446) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 13288874054) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 137449020801046) (lf 2039929) (lf 2039929)) (node (lf 3539325) (lf 1108016358136594468) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1482909) (lf 8855193839290336739344) (lf 7748542346939895201862) (lf 1482909)) (node (lf 12685107373) (lf 7600869301964008489006) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1157533967026012198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 137455329034356) (lf 3260675) (lf 3260675))) (node (node (lf 87421577519247) (lf 7895918118056491204636) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9371900852629469298742) (lf 47834058006599) (lf 47834058006599)) (node (lf 2900034) (lf 1157562559026380908) (lf 2900034) (lf 2900034)) (node (lf 3309875) (lf 82467935780886) (lf 3309875) (lf 3309875))) (node (node (lf 3154436111) (lf 8855419025868775440412) (lf 3154436111) (lf 3154436111)) (node (lf 122609439695047) (lf 9298239990318203011150) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856946281) (lf 1071954575231434760) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 9003074042152501477402) (lf 3228003) (lf 3228003))) (node (node (lf 93696104730988573316399126) (lf 9298140884738121613342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 88520215789582) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 13288128548) (lf 68727731871803) (lf 68727731871803)) (node (lf 837756396606275614) (lf 8781541983078813581350) (lf 837756396606275614) (lf 837756396606275614)))) (node (node (node (lf 118209782210711) (lf 9298086833846011674640) (lf 8781596046065551425610) (lf 118209782210711)) (node (lf 8523341855) (lf 7600959373956556062766) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1157560356110778418) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 801718802353258510) (lf 3293455) (lf 3293455))) (node (node (lf 1319071) (lf 8043555121041219354652) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 9150503897146556252218) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 13556596744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 1107967979624628246) (lf 3227973) (lf 3227973))) (node (node (lf 3288719377) (lf 9297915704756752678942) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9372026973210245202010) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 1098993765584617480) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441009) (lf 108856349327396) (lf 3441009) (lf 3441009))) (node (node (lf 8120639543) (lf 6863008542915004121128) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 1107974028549603342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019261) (lf 134151559610406) (lf 68727732019261) (lf 68727732019261)) (node (lf 963865983540813870) (lf 909824986230325298) (lf 963865983540813870) (lf 963865983540813870)))))) (node (node (node (node (node (lf 17314627594) (lf 1144009971319988270) (lf 1125997771565334578) (lf 17314627594)) (node (lf 8120639529) (lf 9297978760649094119464) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1157533965952270358) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 111062620389426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117659959279767) (lf 9372026932528314974224) (lf 9076843030437243453514) (lf 117659959279767)) (node (lf 12819292335) (lf 9371846805035894243374) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 115454224400417) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 1044913185855143950) (lf 3211543) (lf 3211543))) (node (node (lf 160531650773029) (lf 7895990175650529263644) (lf 160531650773029) (lf 160531650773029)) (node (lf 127557309112518) (lf 9298086856935755857978) (lf 127557309112518) (lf 127557309112518)) (node (lf 16712016073) (lf 16375513096) (lf 16712016073) (lf 16712016073)) (node (lf 3211591) (lf 9002920917566147346454) (lf 3211591) (lf 3211591))) (node (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 88520216551438) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 82472901722126) (lf 139104933028021) (lf 139104933028021)) (node (lf 3178869) (lf 130849266237476) (lf 3178869) (lf 3178869)))) (node (node (node (lf 43433863553039) (lf 1144031961552699459) (lf 945864778902454340) (lf 43433863553039)) (node (lf 3959840795) (lf 8855364989270316662824) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 1157522971104264218) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 127556637229126) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10404224882845128286218) (lf 9297915701458217795608) (lf 9224471044914414518380) (lf 10404224882845128286218)) (node (lf 1056817) (lf 9298140893534214635566) (lf 1056817) (lf 1056817)) (node (lf 14967038111) (lf 1157554859894734918) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 945833992576860174) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 7822257242551085383708) (lf 57727112241189) (lf 57727112241189)) (node (lf 14631420107) (lf 8855355999663247949896) (lf 14631420107) (lf 14631420107)) (node (lf 132507057627309) (lf 1062931982679457800) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457359) (lf 84666959036442) (lf 3457359) (lf 3457359))) (node (node (lf 168229171806259) (lf 8855274911780210950174) (lf 168229171806259) (lf 168229171806259)) (node (lf 1522266157846519874) (lf 135250735710216) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 17114800375) (lf 91269531746326) (lf 17114800375) (lf 17114800375)) (node (lf 3219847) (lf 1107996566926999588) (lf 3219847) (lf 3219847)))) (node (node (node (lf 82209907429036952849072136) (lf 8043483056850111528976) (lf 1098993765584617540) (lf 82209907429036952849072136)) (node (lf 1126004372998078618) (lf 9372062974519473537064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066955) (lf 115457378631716) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 134154512400466) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 8855392002071987912728) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 8855337975369133785142) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 1157560358258262098) (lf 1826977) (lf 1826977)) (node (lf 3522857) (lf 8781695092272004923406) (lf 3522857) (lf 3522857))) (node (node (lf 163831125213194) (lf 8043708243428550230044) (lf 163831125213194) (lf 163831125213194)) (node (lf 43435743043599) (lf 9298276015816687157320) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 135247849357320) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 9076599809669085937690) (lf 3359067) (lf 3359067))) (node (node (lf 31339772796967) (lf 9371873817837565493278) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 15570575464) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554793) (lf 108861986488346) (lf 136905775554793) (lf 136905775554793)) (node (lf 3473791) (lf 8560090982201348735014) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237015) (lf 9297942718657935556624) (lf 9076743949046417866822) (lf 1237015)) (node (lf 12684992669) (lf 9150404811357684154414) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 1157555957258895398) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7453160223793056235534) (lf 3350935) (lf 3350935))) (node (node (lf 122606218043535) (lf 9371657643955939688476) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468220762757849154) (lf 9150666024534118629430) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2023663) (lf 1157560360539963508) (lf 2023663) (lf 2023663)) (node (lf 3522871) (lf 1107967979624366102) (lf 3522871) (lf 3522871))) (node (node (lf 91277957943850287122137102) (lf 9372026939125384740892) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 9298122900026426048596) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107185) (lf 130849266237448) (lf 132507192107185) (lf 132507192107185)) (node (lf 3211625) (lf 891803990382395428) (lf 3211625) (lf 3211625))) (node (node (lf 100617327796375) (lf 6715398561528040243240) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 88520216051726) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 16375513124) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 783718698635870248) (lf 9002920926362240368678) (lf 783718698635870248) (lf 783718698635870248))))) (node (node (node (node (lf 40134926082057) (lf 1135007169977540662) (lf 9002902918560800620594) (lf 40134926082057)) (node (lf 12416639129) (lf 7896044225443127574568) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1157552657650221078) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 134152364916786) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330573028833030774792) (lf 7822122132363240767512) (lf 9224444004624952574026) (lf 10330573028833030774792)) (node (lf 17114325167) (lf 9150512897748741242926) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 141302814277700) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 747675608032788494) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 9371729701549977747484) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 8855401027962940342330) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 801718802353078280) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 8781596017478249103382) (lf 3342663) (lf 3342663))) (node (node (lf 11879702673) (lf 9297942726354516951070) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 88520215609352) (lf 16174948559) (lf 16174948559)) (node (lf 138555110105268) (lf 97866064740366) (lf 138555110105268) (lf 138555110105268)) (node (lf 3252619) (lf 909835981346619428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9961593105863934074890) (lf 1144052852273938499) (lf 1107994367903711300) (lf 9961593105863934074890)) (node (lf 103916399648923) (lf 7896161319033439420456) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626341195803) (lf 1157536165243994138) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578824415) (lf 135253218738246) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120409073885339) (lf 9297978751853001097240) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 1098956382189158414) (lf 3522847) (lf 3522847))) (node (node (lf 101166882300070) (lf 9150422815860589019164) (lf 101166882300070) (lf 101166882300070)) (node (lf 12249124504285802504266) (lf 9298086864632337252424) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131957301805228) (lf 1125982378402168840) (lf 131957301805228) (lf 131957301805228)) (node (lf 3277139) (lf 1107970178647621658) (lf 3277139) (lf 3277139))) (node (node (lf 12483739827) (lf 7600959365160463040542) (lf 12483739827) (lf 12483739827)) (node (lf 14631485651) (lf 10805755926) (lf 14631485651) (lf 14631485651)) (node (lf 16712130743) (lf 111060741341206) (lf 16712130743) (lf 16712130743)) (node (lf 3342715) (lf 1108000964973576228) (lf 3342715) (lf 3342715)))) (node (node (node (lf 936845490254913678) (lf 6862900443329807499280) (lf 1108013059601662020) (lf 936845490254913678)) (node (lf 4094074925) (lf 8855337969871575646252) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 141303753916452) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 134155988795496) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 9372026936926361485336) (lf 34636696870927) (lf 34636696870927)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 1810593) (lf 1157559260223012968) (lf 1810593) (lf 1810593)) (node (lf 3309867) (lf 9076897040647423164430) (lf 3309867) (lf 3309867))) (node (node (lf 12617908397) (lf 8043735265026314502172) (lf 12617908397) (lf 12617908397)) (node (lf 61028197523471) (lf 9372081008709192351820) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 891803990382395400) (lf 132507191861423) (lf 132507191861423)) (node (lf 3440993) (lf 945840589646626842) (lf 3440993) (lf 3440993))) (node (node (lf 65424633258023) (lf 9298113863140357341214) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 17248927854) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812360920) (lf 129752707727386) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 783705504496336912) (lf 945847186716393510) (lf 783705504496336912) (lf 783705504496336912)))) (node (node (node (lf 47832447049751) (lf 7600959357463881646096) (lf 9003074066341757288518) (lf 47832447049751)) (node (lf 4228341791) (lf 7600896323561772761134) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1157562554328760358) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 693632410356760590) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 7600815248872875294748) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14430101703) (lf 9372080996614564446262) (lf 14430101703) (lf 14430101703)) (node (lf 2023591) (lf 10066509832) (lf 2023591) (lf 2023591)) (node (lf 3440961) (lf 8781397859094644441110) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176731410598) (lf 7379454321087469649950) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297806) (lf 8855419057754612645974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 1044943972181000200) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3211631) (lf 1107976775717404708) (lf 3211631) (lf 3211631))) (node (node (lf 9076653869361651925158) (lf 7822203205952626606120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 945844441963970574) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654890217658) (lf 11140628518) (lf 139654890217658) (lf 139654890217658)) (node (lf 1135001672419401772) (lf 9003056034351061729318) (lf 1135001672419401772) (lf 1135001672419401772))))) (node (node (node (node (lf 122891) (lf 963872580610580538) (lf 9002920932959310135346) (lf 122891)) (node (lf 16711622837) (lf 9371783751342576058408) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157555956185153558) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 13556596804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 9076843034835289964626) (lf 32437673631771)) (node (lf 516129) (lf 8855392014166615818286) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 141303619682372) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 9224119712466432475150) (lf 3244315) (lf 3244315))) (node (node (lf 161631833538599) (lf 7822239228152575868956) (lf 161631833538599) (lf 161631833538599)) (node (lf 12175202411205714526218) (lf 9150566947541339553850) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941613) (lf 1098956382188716040) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 9076843001849941131286) (lf 3195211) (lf 3195211))) (node (node (lf 16174686381) (lf 7600878300367170224158) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 17247535112) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 115458251046926) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 1071965570347876388) (lf 3375481) (lf 3375481)))) (node (node (node (lf 113260302041231) (lf 7822104113566684741648) (lf 1062960569982206020) (lf 113260302041231)) (node (lf 138001528610995) (lf 8855401018067335692328) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072629275) (lf 1157555956453589018) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099734106302) (lf 129755928952906) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983952629915) (lf 7600959361861928157208) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 9372026952319524274228) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 1157552661139882058) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 8781541969884674048014) (lf 3309861) (lf 3309861))) (node (node (lf 1044936280432255142) (lf 7822320292945868685340) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 129756332400842) (lf 9298113886230101524552) (lf 129756332400842) (lf 129756332400842)) (node (lf 69826572574799) (lf 1044919782924828680) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391829) (lf 8781397861293667696666) (lf 3391829) (lf 3391829))) (node (node (lf 12416622771) (lf 8855337962174994251806) (lf 12416622771) (lf 12416622771)) (node (lf 12544200349672429731908) (lf 11141390374) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310192311) (lf 130851950936086) (lf 140204310192311) (lf 140204310192311)) (node (lf 3441021) (lf 1108013059601661988) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1482905) (lf 7379454313390888255504) (lf 1126029657402867780) (lf 1482905)) (node (lf 8389107757) (lf 9298140892434703007788) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 91268122705958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 135255903092846) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550798358) (lf 6862900449926877265948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463588810818) (lf 9298086854736732602422) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105553) (lf 1157555961956515948) (lf 2105553) (lf 2105553)) (node (lf 3522863) (lf 9224065673668950442006) (lf 3522863) (lf 3522863))) (node (node (lf 3288719399) (lf 8855401011470265925660) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300615) (lf 9371909873022863589454) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773255855) (lf 1107976775717404680) (lf 140203773255855) (lf 140203773255855)) (node (lf 3539297) (lf 7748524308352129875994) (lf 3539297) (lf 3539297))) (node (node (lf 93694038668630720082395158) (lf 9371909846634584522782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 17249026170) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 11140382756) (lf 2056315) (lf 2056315)) (node (lf 837755297094647836) (lf 1098969576328691750) (lf 837755297094647836) (lf 837755297094647836)))) (node (node (node (lf 100615985504407) (lf 8855337954478412857360) (lf 9224480031222948347974) (lf 100615985504407)) (node (lf 8523341879) (lf 9150422825756193669166) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1157552659529269298) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 9076491716680959082510) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 9297915703657241051164) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 11945787400) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 909809593067536406) (lf 3547567) (lf 3547567))) (node (node (lf 1071961176664227982) (lf 8043537107742221467678) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 9372026971011221946454) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 1126010965704917000) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342703) (lf 945853783786012708) (lf 3342703) (lf 3342703))) (node (node (lf 9076653868811560468630) (lf 9150368779262130241576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1157554856136638478) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701)) (node (lf 918829986596020270) (lf 9076897053841562697766) (lf 918829986596020270) (lf 918829986596020270))))) (node (node (node (node (lf 614411) (lf 1135019264605519939) (lf 9224434984231558283314) (lf 614411)) (node (lf 4094124059) (lf 9298059825442386935848) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 1125988427595989014) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 16509747268) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 32437673615371) (lf 8043492068447412797464) (lf 9076897090125446414440) (lf 32437673615371)) (node (lf 1056829) (lf 9150548926545760272430) (lf 1056829) (lf 1056829)) (node (lf 17114587355) (lf 1157540566243360838) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 8560090969007209201678) (lf 3391773) (lf 3391773))) (node (node (lf 12282355879) (lf 9297978754052024352796) (lf 12282355879) (lf 12282355879)) (node (lf 119860593524939) (lf 9298239979323086733370) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 747680004065902600) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 9224443976037650251798) (lf 3391821) (lf 3391821))) (node (node (lf 1466419) (lf 7379535385880762466334) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 141302814277640) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 135249460641806) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473785) (lf 945866977925742628) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187857) (lf 6198808649475800924176) (lf 1126010965704917060) (lf 1187857)) (node (lf 1126004373065261234) (lf 9150666016837537234984) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439131) (lf 141299189956644) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 137452510462026) (lf 2105473) (lf 2105473))) (node (node (lf 1279072875734892573) (lf 9298059816646293913624) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1515681) (lf 8043618185729653817398) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 1157562556744679498) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 9224281842053018107918) (lf 3227943) (lf 3227943))) (node (node (lf 3959791627) (lf 9298059818845317169180) (lf 3959791627) (lf 3959791627)) (node (lf 1695823) (lf 9298122893429356281928) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253550) (lf 111055640756232) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3539285) (lf 7305712378589747757082) (lf 3539285) (lf 3539285))) (node (node (lf 16443154611) (lf 7896134291938117009438) (lf 16443154611) (lf 16443154611)) (node (lf 14564368595) (lf 13557309514) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393833) (lf 10335059994) (lf 66528440393833) (lf 66528440393833)) (node (lf 3359103) (lf 1108019656671526948) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1745053) (lf 9150341744470226436112) (lf 8707773038774536716358) (lf 1745053)) (node (lf 12685107357) (lf 6863008546213539004462) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1157536166049300518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 137455463252086) (lf 3285391) (lf 3285391))) (node (node (lf 122606218076311) (lf 8043492070646436053020) (lf 122606218076311) (lf 122606218076311)) (node (lf 12027664488512367419458) (lf 8043744286519220420662) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1958121) (lf 1157559260625666158) (lf 1958121) (lf 1958121)) (node (lf 3326259) (lf 909809593067274262) (lf 3326259) (lf 3326259))) (node (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 131405532717255) (lf 9372026966613175435342) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 1107983372787269640) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260771) (lf 9224434971037418749978) (lf 3260771) (lf 3260771))) (node (node (lf 101717107957927) (lf 9371927861033094037534) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 141296773922830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243499579) (lf 13556596772) (lf 69827243499579) (lf 69827243499579)) (node (lf 918821190502998046) (lf 9224263840848648126502) (lf 918821190502998046) (lf 918821190502998046)))) (node (node (node (lf 100066162573463) (lf 8855391997673941401616) (lf 9002956974950468698186) (lf 100066162573463)) (node (lf 12819325111) (lf 7822320302841473335342) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 1157562555134066738) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 78069889269774) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 9297933718055750565916) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 9298077849736501100602) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551554600) (lf 14093533192) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260741) (lf 1125982378402545686) (lf 3260741) (lf 3260741))) (node (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9298276037806919712880) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768820) (lf 1108000964973576200) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3457393) (lf 111055641018404) (lf 3457393) (lf 3457393))) (node (node (lf 3825639465) (lf 7379517376979811090472) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 1157560353694859278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731888189) (lf 135251071254566) (lf 68727731888189) (lf 68727731888189)) (node (lf 981880382318731310) (lf 945853783786160178) (lf 981880382318731310) (lf 981880382318731310)))))) (node (node (node (node (node (lf 22541666230281) (lf 819754092724666420) (lf 7453376416366379712562) (lf 22541666230281)) (node (lf 8120639513) (lf 9371765736944066543656) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1157536164975558678) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 115460666966066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 9224416983027188301898) (lf 1253401)) (node (lf 12819292319) (lf 7896134300734210031662) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 115457378631748) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 1071934784022020110) (lf 3277079) (lf 3277079))) (node (node (lf 160532187643941) (lf 8043564128240474112028) (lf 160532187643941) (lf 160532187643941)) (node (lf 127557845983430) (lf 9371873833230728282170) (lf 127557845983430) (lf 127557845983430)) (node (lf 16712016041) (lf 16509747208) (lf 16712016041) (lf 16712016041)) (node (lf 3227975) (lf 9224281846451064619030) (lf 3227975) (lf 3227975))) (node (node (lf 7583703057) (lf 7895990176750040891422) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 141303216980001) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 84671925010446) (lf 136905641074869) (lf 136905641074869)) (node (lf 3277173) (lf 134148203773988) (lf 3277173) (lf 3277173)))) (node (node (node (lf 43432789794827) (lf 1117024657037197379) (lf 1044943972181000260) (lf 43432789794827)) (node (lf 8254873651) (lf 9150512894450206359592) (lf 8254873651) (lf 8254873651)) (node (lf 1794139) (lf 891801247240732698) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 129755660517446) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404368998033204142090) (lf 7600842268271616311320) (lf 9224480053213180903534) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 9371927869829187059758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1071965573770756166) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 1044913185855406094) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 7896044218846057807900) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 7822347338732888768584) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1071939182068416520) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162451) (lf 945840589646364698) (lf 3162451) (lf 3162451))) (node (node (lf 102816619602099) (lf 9150422816960100646942) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 141303753916424) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 97866601611286) (lf 140204444672215) (lf 140204444672215)) (node (lf 3244411) (lf 1044950569250865188) (lf 3244411) (lf 3244411)))) (node (node (node (lf 10035389090458612408328) (lf 8855139796094808195088) (lf 1108000964973576260) (lf 10035389090458612408328)) (node (lf 4094124077) (lf 9372080988917983051816) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 141301337702436) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 135254024044626) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 9298113859841822457880) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 9150485880549023481910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 1157562557281550418) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 9224416950041839468558) (lf 3195179) (lf 3195179))) (node (node (lf 163831125229578) (lf 8855364982673246896156) (lf 163831125229578) (lf 163831125229578)) (node (lf 61028197556239) (lf 9372062992111659581512) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194287) (lf 137447141048328) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 9224173762259030786074) (lf 3318163) (lf 3318163))) (node (node (lf 65424767508531) (lf 7896161313535881281566) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269854716114) (lf 17248878696) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554777) (lf 111061009776666) (lf 136905775554777) (lf 136905775554777)) (node (lf 3506559) (lf 9002812839971183280166) (lf 3506559) (lf 3506559)))) (node (node (node (lf 30238650343447) (lf 9297978747454954586128) (lf 9003056051943247773766) (lf 30238650343447)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1157559255793827878) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 8781325797102559870990) (lf 3416479) (lf 3416479))) (node (node (lf 7010483411371519295630) (lf 6715371533333206204444) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118211393167559) (lf 9298239977124063477814) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958087) (lf 1126035157578367094) (lf 1958087) (lf 1958087)) (node (lf 3350935) (lf 747680006079299606) (lf 3350935) (lf 3350935))) (node (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 9371909876321398472788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856689) (lf 135247849619464) (lf 132507057856689) (lf 132507057856689)) (node (lf 3309929) (lf 909818389160312868) (lf 3309929) (lf 3309929))) (node (node (lf 135801968418967) (lf 6862972514117985091624) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976631495) (lf 891801246435426318) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 16509747236) (lf 139105067032763) (lf 139105067032763)) (node (lf 783720897659125804) (lf 9076707902657212792870) (lf 783720897659125804) (lf 783720897659125804))))) (node (node (node (node (lf 1188989886728896521) (lf 1144014369366499382) (lf 9076689894855773044786) (lf 1188989886728896521)) (node (lf 16711622839) (lf 8043618178033072422952) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1062938032812687382) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 135251876560946) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877015) (lf 7895909108658213191704) (lf 9224471026222716846154) (lf 14563877015)) (node (lf 17114325151) (lf 9298086850338686091310) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 129749620391969) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 7453232281387094294542) (lf 3490073) (lf 3490073))) (node (node (lf 1324087980348211239) (lf 6862999529118679597084) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 43435877294091) (lf 9150548933142830039098) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789159081) (lf 78069889089544) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490121) (lf 9076743922658138800150) (lf 3490121) (lf 3490121))) (node (node (lf 16174686383) (lf 8043591150937750011934) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 141297579147272) (lf 14027448465) (lf 14027448465)) (node (lf 136355885252788) (lf 9530015758) (lf 136355885252788) (lf 136355885252788)) (node (lf 3277175) (lf 945864778902454308) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9961593105864873598986) (lf 5756068777307456864272) (lf 1126008766681628740) (lf 9961593105864873598986)) (node (lf 138001394393267) (lf 8855392010868080934952) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 1157540563290570778) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824383) (lf 137452242026566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120409073901723) (lf 9371765728147973521432) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 9372080992216517935150) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1126008769299300422) (lf 778329) (lf 778329)) (node (lf 3178789) (lf 1107963581578117134) (lf 3178789) (lf 3178789))) (node (node (lf 1044936280432255142) (lf 9297996768450533867548) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 130306155323595) (lf 9371873840927309676616) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 84664811470856) (lf 138554371571884) (lf 138554371571884)) (node (lf 3293523) (lf 6567788572444494970906) (lf 3293523) (lf 3293523))) (node (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 10805788698) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 115458787917846) (lf 136905775308983) (lf 136905775308983)) (node (lf 3375485) (lf 1126015363751493668) (lf 3375485) (lf 3375485)))) (node (node (node (lf 114361021759633) (lf 7379409277394614468624) (lf 1126027458379579460) (lf 114361021759633)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 1157522971909570598) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 135255500439656) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 680003) (lf 7896134305132256542774) (lf 680003) (lf 680003)) (node (lf 1777873) (lf 1157560359734657128) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 693636808403271702) (lf 3326251) (lf 3326251))) (node (node (lf 129754989985965) (lf 8855392004271011168284) (lf 129754989985965) (lf 129754989985965)) (node (lf 61029271330831) (lf 8855392031758801862734) (lf 61029271330831) (lf 61029271330831)) (node (lf 17114718415) (lf 909818389160312840) (lf 17114718415) (lf 17114718415)) (node (lf 3473761) (lf 1062934181703090202) (lf 3473761) (lf 3473761))) (node (node (lf 65424633258007) (lf 8043744273325080887326) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 16375881844) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812229816) (lf 130852219371546) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 783709902542848024) (lf 1044926379994939430) (lf 783709902542848024) (lf 783709902542848024)))) (node (node (node (lf 1252030385236410391) (lf 7822320286348798918672) (lf 9076870049835984470086) (lf 1252030385236410391)) (node (lf 8523341883) (lf 7896044228741662457902) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 1157533967831318578) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 6125012664882062114830) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 7822176177757792567324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570236615) (lf 7896107285733515526202) (lf 117661570236615) (lf 117661570236615)) (node (lf 1630375) (lf 10334978056) (lf 1630375) (lf 1630375)) (node (lf 3473729) (lf 9076545764274534137878) (lf 3473729) (lf 3473729))) (node (node (lf 1071953480082833550) (lf 7600815249972386922526) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 9150566962934502342742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 1107994367903711240) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3244399) (lf 97861098684452) (lf 3244399) (lf 3244399))) (node (node (lf 9076653869361651925142) (lf 7895990182247599030312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1157540562485264398) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663316666) (lf 108862791794726) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 819750794189783086) (lf 9076843010646034153510) (lf 819750794189783086) (lf 819750794189783086))))) (node (node (node (node (lf 5033287691) (lf 981886979388497978) (lf 9076843017243103920178) (lf 5033287691)) (node (lf 16711622825) (lf 7600959370658021179432) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1098966829831716886) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 14093533252) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 9003083080138081812562) (lf 50029859676187)) (node (lf 1056831) (lf 9298113871936450363438) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 141303753916484) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 801718803561332750) (lf 3277083) (lf 3277083))) (node (node (lf 100617059377319) (lf 7896026204447548293148) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256454401242972170) (lf 9298140900131284402234) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 68727060930637) (lf 1107963581577674760) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 9003074039953478221846) (lf 3244363) (lf 3244363))) (node (node (lf 11879653521) (lf 7896026205547059920926) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 108862456250376) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 127552879132686) (lf 69827109511255) (lf 69827109511255)) (node (lf 3408249) (lf 1098987168514752548) (lf 3408249) (lf 3408249)))) (node (node (node (lf 113261375783055) (lf 7895891089861657165840) (lf 1071967769371164740) (lf 113261375783055)) (node (lf 138001528610971) (lf 9150548923247225389096) (lf 138001528610971) (lf 138001528610971)) (node (lf 104575551798932480008470554) (lf 1157559254988521498) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445881521099733975230) (lf 130855440597066) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119859250954395) (lf 7822320290746845429784) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548449) (lf 7379535399074901999670) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 1157554860163170378) (lf 1056857) (lf 1056857)) (node (lf 3326245) (lf 8560199055398266290190) (lf 3326245) (lf 3326245))) (node (node (lf 127555698294953) (lf 7896107269240841109532) (lf 127555698294953) (lf 127555698294953)) (node (lf 1062970472298815690) (lf 8043744296414825070664) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574767) (lf 91262015537160) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424597) (lf 9076545766473557393434) (lf 3424597) (lf 3424597))) (node (node (lf 134702591025331) (lf 9150485867354883948574) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262711230546) (lf 11946696754) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577650871) (lf 134150485868566) (lf 16577650871) (lf 16577650871)) (node (lf 3473789) (lf 1126027458379579428) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1745049) (lf 7600815242275805528080) (lf 1126030756914511940) (lf 1745049)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 141298384797734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 137454926381166) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798350) (lf 7600770212876601507868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857246274) (lf 8855392018564662329398) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1712289) (lf 1157560360003092588) (lf 1712289) (lf 1712289)) (node (lf 3195187) (lf 747680004066017302) (lf 3195187) (lf 3195187))) (node (node (lf 61026184060967) (lf 9298122869240100470812) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 8855419053356566134862) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 97861098684424) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3162467) (lf 8560181047596826542106) (lf 3162467) (lf 3162467))) (node (node (lf 93696104730989123407855638) (lf 8855419026968287068190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1157507577135939598) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 11945787428) (lf 69827377979483) (lf 69827377979483)) (node (lf 981870486714081308) (lf 1107976775717650470) (lf 981870486714081308) (lf 981870486714081308)))) (node (node (node (lf 118208171548823) (lf 9150485859658302554128) (lf 8560235117180634153034) (lf 118208171548823)) (node (lf 4228243487) (lf 9297996778346138517550) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1157554858552557618) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 9224065669270903930894) (lf 3211535) (lf 3211535))) (node (node (lf 270361) (lf 9371702679952213475356) (lf 270361) (lf 270361)) (node (lf 57729796874311) (lf 9371846811632964010042) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 557064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 945838390623371286) (lf 3178821) (lf 3178821))) (node (node (lf 1450033) (lf 8855193846986918133790) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 9372062999808240975958) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 1044950569250865160) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375473) (lf 1044932977064558628) (lf 3375473) (lf 3375473))) (node (node (lf 3825655849) (lf 9297942731852075089960) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 1071945231530573838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 129753513033766) (lf 68727732084845) (lf 68727732084845)) (node (lf 927837185984978990) (lf 9224480013630762303526) (lf 927837185984978990) (lf 927837185984978990))))) (node (node (node (node (lf 1171471) (lf 1144026463994478659) (lf 9076870038840868192306) (lf 1171471)) (node (lf 67624059232283) (lf 9371846801737359360040) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 1157562553255018518) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227999) (lf 16778215492) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029859659787) (lf 9297870665461944008728) (lf 9224480049914646020200) (lf 50029859659787)) (node (lf 466993) (lf 9298122879135705120814) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1044943976006484038) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 9076599803072016171022) (lf 3440925) (lf 3440925))) (node (node (lf 100067236446375) (lf 9371765730346996776988) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 9372026955618059157562) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639371844329504812) (lf 82467935666184) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3457357) (lf 9224470997635414523926) (lf 3457357) (lf 3457357))) (node (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078758056002) (lf 141303082745864) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684415537923153974) (lf 137448483930126) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3506553) (lf 1044946171204288548) (lf 3506553) (lf 3506553)))) (node (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 1044950569250865220) (lf 44531361898505)) (node (lf 9224227824150620029082) (lf 9298239969427482083368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 141300532297764) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 127557442535506) (lf 1056895) (lf 1056895))) (node (node (lf 12684861595) (lf 7822347312344609701912) (lf 12684861595) (lf 12684861595)) (node (lf 2105529) (lf 8855274924974350483510) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 1157552661676752978) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 9002956941965119864846) (lf 3260711) (lf 3260711))) (node (node (lf 3959808011) (lf 8043699236229295472668) (lf 3959808011) (lf 3959808011)) (node (lf 44535523139655) (lf 9150566955237920948296) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 115454224138248) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3359063) (lf 8707664928194223816730) (lf 3359063) (lf 3359063))) (node (node (lf 16443220149) (lf 8043708244528061857822) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 17248632906) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 91269800181786) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3383707) (lf 801731997700866086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 14295670941) (lf 9297915697060171284496) (lf 9224281872839343685702) (lf 14295670941)) (node (lf 16980091067) (lf 7600878309163263246382) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1157540564095877158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 5682272792713718054926) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031887) (lf 8855148809891132719132) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027664488512367419458) (lf 8855401025763917086774) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2023657) (lf 1157560360137310318) (lf 2023657) (lf 2023657)) (node (lf 3424565) (lf 945838390623109142) (lf 3424565) (lf 3424565))) (node (node (lf 7449600047) (lf 9298140883638609985564) (lf 7449600047) (lf 7449600047)) (node (lf 113813078204559) (lf 9372062995410194464846) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 1125997771565187080) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309923) (lf 9224470999834437779482) (lf 3309923) (lf 3309923))) (node (node (lf 101717107957911) (lf 9298239963929923944478) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 747686058359308302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936701104218) (lf 14093533220) (lf 1702429936701104218) (lf 1702429936701104218)) (node (lf 927828389891956766) (lf 7748542329347709157414) (lf 927828389891956766) (lf 927828389891956766)))) (node (node (node (lf 117658348617879) (lf 9298113855443775946768) (lf 9076743951245441122378) (lf 117658348617879)) (node (lf 12819325103) (lf 8855337970971087274030) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 108862456250436) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 891790796242845710) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 6862972507520915324956) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 8043708259921224646714) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 15570108424) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293509) (lf 7453376400973216923670) (lf 3293509) (lf 3293509))) (node (node (lf 3288703017) (lf 8043555122140730982430) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 1675405039931916340) (lf 1099005860212703240) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3482023) (lf 115454224400420) (lf 3482023) (lf 3482023))) (node (node (lf 3825639449) (lf 7822239234749645635624) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1157562552718147598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 137450094542886) (lf 68727329366109) (lf 68727329366109)) (node (lf 1080959575597277230) (lf 1044932977064706098) (lf 1080959575597277230) (lf 1080959575597277230)))))) (node (node (node (node (node (lf 40133852274697) (lf 954863182198366262) (lf 7748524321546269409330) (lf 40133852274697)) (node (lf 12416639157) (lf 7379535391378320605224) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157540563022135318) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 129754318340146) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330573028833030774806) (lf 6715317487938654404632) (lf 9003074068540780544074) (lf 10330573028833030774806)) (node (lf 17114325175) (lf 8043708253324154880046) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 141301337702468) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 1107963581577854990) (lf 3326231) (lf 3326231))) (node (node (lf 160532187676709) (lf 8855220867485170778140) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044953874766045382) (lf 8043735281518988918842) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638012073) (lf 16778215432) (lf 15638012073) (lf 15638012073)) (node (lf 3260743) (lf 8560235088593331830806) (lf 3260743) (lf 3260743))) (node (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 134151224172660) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 9529753614) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309941) (lf 135247849619492) (lf 3309941) (lf 3309941)))) (node (node (node (lf 43433863667727) (lf 1135039055815114819) (lf 1062958370958917700) (lf 43433863667727)) (node (lf 67623924949019) (lf 9298086847040151207976) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 1157533966220705818) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889967) (lf 130855172161606) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10404369013426366930954) (lf 7379517368183718068248) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564861) (lf 9150666020136072118318) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1157555959406379078) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 1062927584633323534) (lf 3440927) (lf 3440927))) (node (node (lf 57727112224777) (lf 8043618171436002656284) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 8855365006862502707272) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168844) (lf 1098960780235292680) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195219) (lf 1044919782924910618) (lf 3195219) (lf 3195219))) (node (node (lf 12215287987) (lf 9297996769550045495326) (lf 12215287987) (lf 12215287987)) (node (lf 14363033811) (lf 137449758998536) (lf 14363033811) (lf 14363033811)) (node (lf 140204444672183) (lf 10066886678) (lf 140204444672183) (lf 140204444672183)) (node (lf 3277179) (lf 1071972167417741348) (lf 3277179) (lf 3277179)))) (node (node (node (lf 114910844559503) (lf 9297861653864642740240) (lf 1126015363751493700) (lf 114910844559503)) (node (lf 4094124061) (lf 8043618180232095678508) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 127554154201124) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 137453047332946) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 8855401009271242670104) (lf 34636696870935) (lf 34636696870935)) (node (lf 565315) (lf 9298059833138968330294) (lf 565315) (lf 565315)) (node (lf 1810641) (lf 1157554862176436328) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 9076870019049658892302) (lf 3244331) (lf 3244331))) (node (node (lf 1417261) (lf 9298086840443081441308) (lf 1417261) (lf 1417261)) (node (lf 61029271330887) (lf 9372081006510169096264) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735759) (lf 801731996492808200) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375457) (lf 891797393312874522) (lf 3375457) (lf 3375457))) (node (node (lf 34638307680295) (lf 8043735266125826129950) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 17248911468) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 115459056353306) (lf 136905641238745) (lf 136905641238745)) (node (lf 3539327) (lf 891803990382641190) (lf 3539327) (lf 3539327)))) (node (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 9076843028238220197958) (lf 47830836387863)) (node (lf 4228341815) (lf 9371765740242601426990) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1157560355305472038) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 9076473702282449567758) (lf 3449251) (lf 3449251))) (node (node (lf 8191075032088930599054) (lf 6862945485923151052828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 9372026953419035902006) (lf 13893181639) (lf 13893181639)) (node (lf 1958055) (lf 1157562559697469558) (lf 1958055) (lf 1958055)) (node (lf 3375425) (lf 7305658333195195957270) (lf 3375425) (lf 3375425))) (node (node (lf 105015105872015) (lf 6420223629252828135454) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 9298239993616737894484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 137447141310472) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3342697) (lf 945847186716147748) (lf 3342697) (lf 3342697))) (node (node (lf 105015642742935) (lf 7379481348182792060968) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 1157533965415399438) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578660539) (lf 16778215460) (lf 140204578660539) (lf 140204578660539)) (node (lf 918828887084392492) (lf 9224281855247157641254) (lf 918828887084392492) (lf 918828887084392492))))) (node (node (node (node (lf 1188989886728962057) (lf 918836583665786938) (lf 9224263847445717893170) (lf 1188989886728962057)) (node (lf 12416622761) (lf 8855274917277769089064) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157554856673509398) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 137450899849266) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878685320454294) (lf 8043483061248158040088) (lf 9224480033421971603530) (lf 972878685320454294)) (node (lf 516153) (lf 9371873826633658515502) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 141303082745924) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 8781397854696597929998) (lf 3522841) (lf 3522841))) (node (node (lf 161631296618535) (lf 8043591149838238384156) (lf 161631296618535) (lf 161631296618535)) (node (lf 50032947060747) (lf 9371909862027747311674) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835670185) (lf 909805195020582920) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539273) (lf 8781695096670051434518) (lf 3539273) (lf 3539273))) (node (node (lf 11879686313) (lf 6863008537417445982238) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 91270269943816) (lf 14027432137) (lf 14027432137)) (node (lf 138554908508340) (lf 108861181181966) (lf 138554908508340) (lf 138554908508340)) (node (lf 3309943) (lf 1044943972181000228) (lf 3309943) (lf 3309943)))) (node (node (node (lf 113811198828687) (lf 7379382255796850196496) (lf 945866977925742660) (lf 113811198828687)) (node (lf 138001394393243) (lf 9298113868637915480104) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 1157552657918656538) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578693311) (lf 115462277578826) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 102265185861787) (lf 8043618169236979400728) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105535) (lf 9371765743541136310324) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 1157562556476244038) (lf 778273) (lf 778273)) (node (lf 3195173) (lf 1125977980356034574) (lf 3195173) (lf 3195173))) (node (node (lf 127555161366694) (lf 9371783744745506291740) (lf 127555161366694) (lf 127555161366694)) (node (lf 130306960629963) (lf 7896161336625625464904) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399170220) (lf 747682203089190920) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342675) (lf 747682205102555162) (lf 3342675) (lf 3342675))) (node (node (lf 64324987412517) (lf 7896107270340352737310) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 17248239642) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783959) (lf 127553416003606) (lf 17114783959) (lf 17114783959)) (node (lf 3391869) (lf 1071984262045827108) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1286297) (lf 8043492064049366286352) (lf 1071986461069115460) (lf 1286297)) (node (lf 8389107765) (lf 8855364991469339918380) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 91264028819489) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 137454523727976) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 6420178592157042720796) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918762827842) (lf 8855364996966898057270) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105561) (lf 1126027460996972648) (lf 2105561) (lf 2105561)) (node (lf 3359023) (lf 8781343815899115896854) (lf 3359023) (lf 3359023))) (node (node (lf 129754989985965) (lf 9371900838335818137628) (lf 129754989985965) (lf 129754989985965)) (node (lf 100949364644900102929465358) (lf 8855401038958056620110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 945847186716147720) (lf 17114718383) (lf 17114718383)) (node (lf 3490145) (lf 1071941381092048922) (lf 3490145) (lf 3490145))) (node (node (lf 65425170161703) (lf 8855401012569777553438) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 17248977012) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302006923448) (lf 135250265948186) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 711654507528044572) (lf 1062940778772856870) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 1252047979033067543) (lf 7896107262643771342864) (lf 9224444002425929318470) (lf 1252047979033067543)) (node (lf 4228309039) (lf 8043618181331607306286) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1157536166854606898) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 6567734522651896659982) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 7895963154052764991516) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 1108016365787725990) (lf 294920) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3506497) (lf 801723201607843862) (lf 3506497) (lf 3506497))) (node (node (lf 1071961176731410574) (lf 7822176178857304195102) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092016033906830) (lf 9150666042126304673878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818463007429755056) (lf 1126008766681628680) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3285391) (lf 891810587452260388) (lf 3285391) (lf 3285391))) (node (node (lf 9076626847213796245654) (lf 8043564134837543878696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1044923633766301710) (lf 135804653068487) (lf 135804653068487)) (node (lf 138555311210682) (lf 111061815083046) (lf 138555311210682) (lf 138555311210682)) (node (lf 837765192699297838) (lf 9076861025044543668262) (lf 837765192699297838) (lf 837765192699297838))))) (node (node (node (node (lf 221195) (lf 1144016568389754938) (lf 9224416969833048768562) (lf 221195)) (node (lf 16711622809) (lf 7896107275837910876200) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1157559254720086038) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 15838576708) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50029725442059) (lf 7600770210677578252312) (lf 9076870068527682142312) (lf 50029725442059)) (node (lf 499769) (lf 9371900848231422787630) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1157536168196784198) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 7453286324582622838798) (lf 3293467) (lf 3293467))) (node (node (lf 11745435815) (lf 8043600157037493141532) (lf 11745435815) (lf 11745435815)) (node (lf 12175256455500754599946) (lf 9371927876426256826426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 1125977980355592200) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 9003083047152732979222) (lf 3293515) (lf 3293515))) (node (node (lf 16174686377) (lf 8043600158137004769310) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 141300532297736) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 130851414065166) (lf 69827109511223) (lf 69827109511223)) (node (lf 3424633) (lf 1107994367903711268) (lf 3424633) (lf 3424633)))) (node (node (node (lf 927837191354318991) (lf 9297843639466133225488) (lf 1098989367538040900) (lf 927837191354318991)) (node (lf 138001260109979) (lf 9298122875837170237480) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 1157560354500165658) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 134153975529546) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119859250970779) (lf 7896107267041817853976) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105533) (lf 7600896327959819272246) (lf 2105533) (lf 2105533)) (node (lf 663585) (lf 1157555959674814538) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 8781559984283183562766) (lf 3162407) (lf 3162407))) (node (node (lf 3959808045) (lf 8043681221830785957916) (lf 3959808045) (lf 3959808045)) (node (lf 129757137707210) (lf 8855401035659521736776) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129856700463) (lf 4563697672) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473749) (lf 9224119719063502241818) (lf 3473749) (lf 3473749))) (node (node (lf 12685058227) (lf 9298059819944828796958) (lf 12685058227) (lf 12685058227)) (node (lf 12544308438262711230532) (lf 1318980) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371592886) (lf 135249997512726) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3506557) (lf 1099009158747635748) (lf 3506557) (lf 3506557)))) (node (node (node (lf 14295670937) (lf 7895963147455695224848) (lf 1126035154961088580) (lf 14295670937)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 891803996489564198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 135256305746036) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 7822131141761518780444) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9298113876334496874550) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1126029660020228204) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277107) (lf 801723200399769622) (lf 3277107) (lf 3277107))) (node (node (lf 4228243495) (lf 9371909845535072895004) (lf 4228243495) (lf 4228243495)) (node (lf 114912858267791) (lf 9150666037728258162766) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 945853783786012680) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 9224263834251578359834) (lf 3195235) (lf 3195235))) (node (node (lf 93696104730989123407757334) (lf 9150566932148176764958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 1157509776159227918) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 557092) (lf 69827377979451) (lf 69827377979451)) (node (lf 783713201077731358) (lf 1125991174495567910) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 118209782161559) (lf 9298059812248247402512) (lf 8707809069770579001418) (lf 118209782161559)) (node (lf 8523341871) (lf 9371783754641110941742) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 1157555958064201778) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 747675606019506190) (lf 3244303) (lf 3244303))) (node (node (lf 270353) (lf 6862963500321660567580) (lf 270353) (lf 270353)) (node (lf 57730333745223) (lf 8043699252721969889338) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 13288128520) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 1071939182068793366) (lf 3195205) (lf 3195205))) (node (node (lf 3288719401) (lf 9150341752166807830558) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9372081014206750490710) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 1062964968028782600) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408241) (lf 1071954575231434788) (lf 3408241) (lf 3408241))) (node (node (lf 3825655833) (lf 9371729708147047514152) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 1157555955648282638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084797) (lf 130853024677926) (lf 68727732084797) (lf 68727732084797)) (node (lf 954858784151855150) (lf 891810587452407858) (lf 954858784151855150) (lf 954858784151855150))))) (node (node (node (node (lf 25840603766799) (lf 1080977167783411779) (lf 9224471013028577312818) (lf 25840603766799)) (node (lf 4228341787) (lf 7822347321140702724136) (lf 4228341787) (lf 4228341787)) (node (lf 14564368537) (lf 747686059164614682) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747966) (lf 111063962566726) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50031738740763) (lf 9371657641756916432920) (lf 9003083094431732973676) (lf 50031738740763)) (node (lf 1056825) (lf 9371909855430677545006) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 1157552660871446598) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 891790796243107854) (lf 3473693) (lf 3473693))) (node (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 13826097355) (lf 9298276008120105762874) (lf 13826097355) (lf 13826097355)) (node (lf 139104396091597) (lf 909809593067159560) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539277) (lf 747682203089272858) (lf 3539277) (lf 3539277))) (node (node (lf 168228903354419) (lf 7896044219945569435678) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522263958689046594) (lf 130852689133576) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684412239320891446) (lf 84672461881366) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3539321) (lf 1071967769371164708) (lf 3539321) (lf 3539321)))) (node (node (node (lf 44533509398537) (lf 7379400270195359711248) (lf 1062964968028782660) (lf 44533509398537)) (node (lf 1126004373065261210) (lf 9372026945722454507560) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733373595) (lf 141300800765988) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 129756465823826) (lf 1056893) (lf 1056893))) (node (node (lf 14832345243) (lf 8855364980474223640600) (lf 14832345243) (lf 14832345243)) (node (lf 1450145) (lf 9150422830154240180278) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 1157554860700041298) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 9224317870850037137422) (lf 3309863) (lf 3309863))) (node (node (lf 163831125229612) (lf 7822347314543632957468) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028331806791) (lf 9298239987019668127816) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648386740299874350) (lf 127550328438792) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424599) (lf 8781451904489196240922) (lf 3424599) (lf 3424599))) (node (node (lf 1098981675520925874) (lf 8855364983772758523934) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416787) (lf 14094180434) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445145505848) (lf 97866870046746) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3408255) (lf 7305712385186817523750) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1745077) (lf 7379481334988652527632) (lf 8707809067571555745862) (lf 1745077)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1157552658723962918) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 675618013994729486) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 9150296715071022415900) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468216364308684866) (lf 9298122883533751631926) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1908935) (lf 1126030759531855982) (lf 1908935) (lf 1908935)) (node (lf 3359031) (lf 1044917583901655062) (lf 3359031) (lf 3359031))) (node (node (lf 7449468943) (lf 9371927859933582409756) (lf 7449468943) (lf 7449468943)) (node (lf 122609439694991) (lf 9372081009808703979598) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 115454224400392) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342691) (lf 9224480007033692536858) (lf 3342691) (lf 3342691))) (node (node (lf 101717107859607) (lf 9372026940224896368670) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1157516373229092878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702429936701104186) (lf 15570108452) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 954849988058832926) (lf 8560199068592405823526) (lf 954849988058832926) (lf 954849988058832926)))) (node (node (node (lf 117659959230615) (lf 9298122862643030704144) (lf 8707908148962381332554) (lf 117659959230615)) (node (lf 12819325087) (lf 9150485876150976970798) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 108860308766788) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 909805195020763150) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 8855364999165921312826) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16712081641) (lf 15838576648) (lf 16712081641) (lf 16712081641)) (node (lf 3342661) (lf 8781541974282720559126) (lf 3342661) (lf 3342661))) (node (node (lf 3288702993) (lf 6862972508620426952734) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 9372081028500401651824) (lf 5436448785) (lf 5436448785)) (node (lf 1675407238955171892) (lf 1108013059601661960) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3506545) (lf 127550328700964) (lf 3506545) (lf 3506545))) (node (node (lf 8120639541) (lf 8855256902879259574312) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1157516373765963798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 11945934898) (lf 68727329366077) (lf 68727329366077)) (node (lf 1116988373153112110) (lf 1071954575231582258) (lf 1116988373153112110) (lf 1116988373153112110)))))))
set_option maxRecDepth 524288 in
private def p27991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aa22fc45f0972461c1db518d897218843dd8746818303ec060436789ca0d9a2b7c64b0add42f637482a49357136485e8140930326ac0118021130126ae4d5801f14f1460e8c182a483d307b427581e88ea719b43a9518b8cce1e5a8c4c4b90d361ec43a44277940a09dc4f1518581f646121d9c4b90766461e3a487338f621cca3a7c66b0e9e12e28c2c47f0181460e37387bb8f7a1eea348c6910d071e8c34151818a0e04d28bfc50706111a4e3c58692a2fb08cc8bdc1e1035545e628785d0a2ef063c8bac25f029545ce26f83088dbb03f404784cf058906c605d81b10d3a1e6436e41bf84be06fa8b8c13522df1384095516d88360e3c184516b8ede1b22878c31321e2050a047c0fd011d039607c827f01c945a63a287a88cef1e2c33b46258c7a18928b3c7b10d354596152877b0efa1bb2394c72922c71e2c3d251618376378a39ec7bd0e79457e3ba87218f7a1c823b4c7a10ed14576893810e8ca7194c8a5c75709b12d7e35e86858ede1a12508c64b0c8e19145af853516b1283e2189134940f192c3248a11140e13cc5074c2da2760b7a5c6c7450e111fb68a890d48cab19540014715862e43c40a2465f8fda136c38a8c2f0cbe04945c6465f8fda138c38a8c3722960b2432386450bd2192c32f8c2b089630b41e9915d0d8a194c35c8703021e4564171515d8fda138c38a8c370c8e19142f4865f1856112c616914b07a617ac1648219084a192c8aa8bd706c215540a8810f0cc71b041d186630e5d455600981590289197e3f686470c8a17ac8a582c9043217a4212864b0036197c8aa81448cbf192c32286c50d96194c32f86b90e2e043c18b915982a20cec2aa4657a1aa1b1c32b91588e2b452c3f686470c8a17ac10c82c90c961c542aa815122b742fc86a50fda2121ada5d2d0fd0d251c565d2833b0c8e19142f4842522960b2400b91590cae1c5418b8bbca2b30b24861515582a215548a9c33b21e92e968a582c90fda136c27284e30c8e19142f582190bd2109426784c108960fd48a99155174a0f4c1d187270e52194c32b86b90e061a4c089810f05c207040e891371816020c00b80c3015144de3258649226d2e9621291550592333400b80030ca2194c35c8ba5021d455e33186cca2ab192c32281510aaa0cec1b0913502b22fea8a9c7ed0c8e19142f4844b229617ac10c864b002e454c0a881590aaa0d845f651538592432a8a5c7ed09ca191c32285e9184e452c16690ad0896326a8a5c6470c8a17ac00b82190bd210948a590caa2a31b2c8a7c003229b197c32e514b89ca192c322815102b215545f3833b06c243d464b5149862e43c486a51478cc61b028a2c6c105c6450e331870aa2830b3489946758f4619d289fc3eb01052e960928ba4a22f445c089511183964444886513d821e44ee38487450d7d32561788c9495c7192c32484f709f22b8a89ac2cd226944e689882e2a26f13dc27c8b6ea26b0f4c899c2e3074644c638187a30e4d44563c587148fdb191c32287ed0bd1435e16a8ce38dea193c326c64d0005321e16683b122491ad633186b48fdb1fb432386450bd608646718c2d198242bc36386570eb244546434ce38c8e191467185ea87430b341d04ce397960b3410c84d90eb2195c36390af175d32a686f87249927000c86b8106959f14e429a8ace8cb7192432382cd19260e8c1d083c7075a162465481a30cb61b5a654c6490c8a07040e585b719c5324e16686490c8e1914393872d0ca6197c38186d9034606840e081cb035a162c67184e909ba16dc6548ccb078e0b841788c92a25f072c896c3d32241447e16685750ae6068488f83a0a2571d143964ad18ede1caa3adc64b0c9219145748ae30a662b4232dc65b0eb644a616684d8a24f136435c87a30ead44961d091238e56196c8855121859a0e8c0d1911f8e5a1d1436c511d82c2044a3f6c6470c8a112c3f685eaa23733741a08caaa233072c880c4d92202068a88bc6b90ca61b540d15115858e1362889c64b0c92134c26784df06021442888c11321621b52887c1c9183144360e581a2a2171d6c26c51098f421ab2883d10522021362882c1af0341440e3248647077e1622880c75b21ff1dbc36b50fd8f1619523f6c7ed179543ee85f8142a1f3137466e47ed84321fb287bc59b1555439e165801b06291fb63f687590cae1b1c87347ed8fda13a485684d8a1db156487647ed82120abc160816b09b20b2c0ad87eca1eb439418b50f389b20d043ae90ef062d43c636590ef8e8a1c5a61fcc3f024632ca876c64b0ffa1362875c2cb064e439418a50e98d8a194c35c810ea1cf056c8578145003630aa51dc64b0c9219145218a3b0a6a27ca872d0c50e29438e0e08112a1c3433c38950df8f421bd23f6c1090c92191415e82af1972136485688030ffe1fb42ca81f107d61fe23f6c6490c8a1fb440185970ffd43760dd858aa1b7041486cc00321af1ab43d0864ca1ab005c0a250d389b20b8c868c757219f1e8c38150cd8036432e26c90bd028943263c586c6a16b005c85a8144a18f044c32b86baa18b195c861c75909b12966324864714b22a2c2ba8a8ca1830fac1d550bf89b242f636390bb8f161d6285cc15b216f42bc85ac11321671b14858c7a30d7142be00b815b028942b616482cb192d42ae0ad8cc8a15333040ad8c5ca14f0e040c184f70ab9) (q (ReplayFast.packedGroup 6 0x192c5bf825508de03cc3248b7d0c7615cc30187b70cd61a845cd44058c96191c526852f14aa2f1a0d8c3ed03ca16da01ec03d0cca0346322864b0d36191c5bf825508de01ce07980ba807b191432580f30c922df4344803d1196104c1028086807b191432581b115661924323803d238e015c2c48c16807b191432584d305860b0401e804d110500f632286490c962df48e68b73080a1d24352864716fe11bc079863b01a20a3c0fc815500e6277c24784b9007a035a068c7950c8a192c0d88ab30c922df48e68b73080a46d43a486e90d4a191c5bf825508de03cc31d82b7055e0a948e385bd0b32055403989df091e09ac25c8b1d034a08e404880d1007b00f45c451b58c96191414e8181147e1914324864b16fa18ec8e391b50b814736322864b03622acc3ca86e90c8e2dfc12a80f30c922df431d84d305860b0403a807713be05540fc8271054a471c02b804d16d2220c20581810b8228fc8dac4f1236906c634486450c9619245be91cd119606c4205805516d106c632286490c962df40ff864716fe15d431d87950b8213c432286490c962df40ff864716fe15d412a846f05820af40d88b89026a049c51f51cd83fe03cc2098086998f03d4663468b8f321a2a375c6eb0549219e07a8866a3971a2c3cc867aa3932da402e8ab2972f134c26782c1057a04cc1838b968e7319ac39c51c78c8e19143258b7f0c922df42b9857516d2015c55951c58f3e075c33686e2a387057c63146df8f7a1b7a8e0c513067146fe3ce868d8ea21a328dec17b0abd46ee62a8c9105e242ae8558c5e992331640ad8ca698ab32440ad8c54a373327c6598341199146de5418a8f05b22a7a645c64b0c9219145be8b4516ba2dd455582d90a6e329a640c077011d2e6e12a80ba955f2e6c5578c8105f2322a8b7c66b01ea1a340454c8f8c9619148b784f3191d45be325864522de2d028dac2c1057a04d28d9c64b0c8e14a28d0d1030e8d19f634587990e9519a6334867c8d4719bc35180d4a2271dd4881c7bd0d45193e32786ac998f440c0454c0f8b421b545cec7a30f112d268d482d28c9f193c3aa46598cb2000a5a3cc0f18ea0af415781ed19aa295e0e681548a232934325864714ae14445a48b9b0a4e133c2698301168e144416082bd026a2e725cdcaaf05f62e6a5c9cca3197e0f4c66a4b4994ae144426784d30602192c324864505820af45c98c8119160be45a08b4509ea04d450e4511899e134c180864b0c922d242884b478c96191c3228b470a2a2d0252bc4df198d295632586470c8a295452b8b7e998f29348d091b1173a331c28a9112998f192c323864516fe1ebc52a4b9d89a6133c184864b0c9219145ce8cc716fa2d04647c4f9147d2e7626984cf061219243228cc7191e2e7417d8b4522df13d450e4a578a32295a889c6470c8a192c5bf82c1056e053c52b910f8a322f1a52ac64b0c8a29525cdc2f3193d2e5e32586490a2219145be88cb147e2d0427c800b17352d2e63c910f18cd295628a851b14a92d2616082bd22dd2ba637e810495cf19b43404a4d949a46843d74a4da34219143238b4b0c9629345a442db85b62b2686884d8836303cc0d84a4d95922932570c1cb02a91d563aa84d895b317ac668477b8cd21dea565c2c1056e052a564c517178d2abe5cb8b9305e22e6a48ec2c1057a04b2361c66d0d850556322891d159619143258ae70c8e2bac28a8155178d24760aa84d309920ce2433c0450cf6199c345808a8f5f0b0415b814e8ef3437c38047338ba608fa0aac6450c922ba432384cf09920554399840b08262b6445683c500ae162a399c1550c8e19143248ae915d6133c26487330ae215cc1e28ad88e6746d428986450c922ba43258ae70c8e2bac31d84d305860b04399891d08de09542078607053a1ebc332877723651cce32591b50a2619143248ae915ce18ec39985c10f2e199c3bc8ae110ce28160c283850abd1cce10281ff115a0144557440f84aa11bc2e086070f2a080e3d887ae82ab19143248ae902aa2814101839b0c8e46d4575863b0e662b648db840f0b8215d45578ac915c2219c002805711592b8626982c305820132564d1131735103e322864915d2134c2678405081e2b8456482e9060146de322864b15ce060c8da85130c76134c16182c10f2e199c3bc91b38abe0e1402688668e6715cc20584670b820ed43998794a2071a24332869b0175332e37f86b5020d0556881815498cb43f408846fd8d66141e3a286fc82ab191428381552365299e21283c707550556322864915d22b24207864b15ce0e0432391b50a262bac31d82c1055e15d40ff8ccb0b82138426d879718ca336c33387790abe05540b58a66a36746dc557450789a6133c28391b2a36f192c32391770a511a3e336868ea36b19143258ae70c922ba42798ac909ea281427884d3099e46ce17f91b185820af4276812ca35f302c1ec8c9ea35b02642ec8c38a3570b448d4c4d90dea1e843aa51a7846e06aa8d2ccd302b631828d1ccaf068233828d0c64b0c8e149a8cfc3a300061cac3b78658a33b08dc057519b81b202c2338c7a10ce146668938112a32f016c05851958c8e19142f4844f0cbd450e360914305c1464e0e49116a323191425284d691f7142c2e848f791ee092412288fa91ef23dc129892ca31f0e3c1805189a31202ea8c3c2af0982) (ReplayFast.packedGroup 6 0x30c461383410dd21b7426e8c371313185c28847af80360b2c20282b7055e08fc325864705821ebc66c85270a520c948c2814702821b2c3a287170626164455991a28f5f1014670801b056e0abc11f864b05821ebc0a286cb0e8a1c5c4c484df09da33440b5855914e12626165864b0c8e134c260836523462c0c57f851506251ebe2028ce11872132426084590c96192416182c1055e1ebc26f84ed09d233440b58ce70ab22a8401e8aa7013e16542cb89891532298403c80e88f5f3384324864509a6133c26082c1055e0d948d186e90ab2334427084dd02d6339c5458a8f150e16542cb809f150a29744c1807907f91ba600d82cb0c96191c29e8ba516b21dac28d87a30d8a0502202c4e5215a101465d8c2b0452456a202c4e5215a2f4c00d90cb04522eba19ac151056e0abc11f864b0c8e0cd437482cb003610142938325230a43942c846e98992130422c8cbb185632dc114815b0cca316c8df8a4e880b0cd426484c108b20adc157823f0c96134c3d78bd3080a2bec0ad8665149e0d948df86e918422ef62198b1095f7192c3238cd322ca291c58885171629293e323864515fa2c142ea8b02880b192c8a481370452056c6188c2109c213b48df86dd184e0d04527433582a2192c3228555067613948568647066a149c2948325028e10145de8a49803643c2202c64b0c8e05443228555066a149c192833b09ca42b409e84d90eba1d1438b8313197608a4615433589920adc2608459055e08fc325864709a60b040a68335080a292409b8bd3221e17548da8b1b15f6146465a510f8c962c448878af69493132426084590c8e46cc5238a49236a175465d51c7900613628e0c64719c245248d051bf89a6130427384ed06c946d65d7843317a546ce5d7822917a546b626984c106ce0daa8d0ca6f0baa29d2529c7a303561ae48714907948e175c52945918616132426084590596439c18991650b22199629c85370079164632586650a6629c448385db0b214596619843319c14526619822919c1450e30b8cb8938700840118986937f192c32289c3137e14d44c150d189b2434416f436789a613041b38c22a1ef26044354c3585964522611c64b0c8a0b04157855509ce05a260bc0f30402022a5e7c00702fe219a5e3c643030613dc2af4ba58a7a0c4c87787709737126c31c478989420fd22ceca6321ee2a6a086c6b90ed61e24086853b09ea1672182c3990332012a181c303099a0c125cbc38f08e6135a5c4c6430ab92df60bd855a8b0f161c23d860e96f3191c10985830b992dce12a860496d312a414684dd0c712d6e25c91a101ad02ee07b846d01752d0607982510175028e0018ba501452c761df83a8962f0814209867d897219f40434ab389da05aa202c4d309920b0415b814d066a1012556d14302212a9627a8bc494ab449c088470f8ebe1362340c6810de61c3a526c38510cd284e2348cc693bf11341fa495f89a60b041618048925f1dfc33fc7510cfd232e0c283850081144656588cb0a211d0e2378b9b0e86181a485c3eb00f9232e26984c923660ce2441c0f5040a104c04391bf0b811e5623782550c0e02e43a1c7b70d431d443504733858e46aa374c64b0c8e13b426f84e50a52318c62f855918c119ae335895f125e027c471466b8cd626a404a8b168dbb30cc2ac8c2e8d5706ec0d446a586ba0c8a34dc69b0452088c63d466d8cda1aaa34dcc39044a308a344d1650abd19be01e86490c8a2c8427a8a128cd7026404989da8ccb1914332890a8ccf08a40a146658c8e19145568aa5235a29da2c8c099187114be1148a76886b042c62f40d198be33340e58c72807b03445e786450c9600f44b186490c8e016402d859081a31914325803d12c6191c5bf864916fa15cc2ba91c8807b1444269803d09920cc201ec64b0c8a00f421a8b68807b1914324864b16fa0b0415782b7057a00f403186dd1196081420984d305860134441864716fe03cc31d84cf0ae6034433286890f2a022c2e0800709e20c245a044358c8a192c297843516f211343248647099e13241e2805f0b1510d601e80630c8a192c26784c105860b0415e82b7055e10d4242848909062d6c4ef8b7301da0d741fe84eb0dba13745cb44358a5e024418586470c8a192c5bf825508de03cc26984c901721a64350866f0cd61d0c3db84350736199c19c85108ccf191c322864b16fe0954237864916fa18ec26784c90a26181c2b88573078a2da20f4c2bd055e07a2297c03d00c6192c32284c105860abc07489df0a5e2de404a8bae8a5f191c322864b16fe095423780f30c76134c264852f0cce232c8e380b90d42144433587b72382181a333c52f0c8a192c15784c1007a018c16180e913be191c5bf864916fa1324033806516e60554333869b16d20e942f584568d370814209825508de03cc32486470c760af415783ad0ae630d405c859103761a6c35281ec8ccf00f4322864b055e130403182c301d2277c03280670c922df4209852f084a191c5bf825508de03cc10c86e916d215cc61a80b90b2206ec34e8c230cce448439a83b48a5f191432582af098200f403182c301d2277c15b8093163a29345b487330a5d2936322864b0dd2015446546e98c8a192c15784c1007a018c16180e913be133c033806516e605541d285b507f11a9633285930f2a16f2297c6470c8a))) (q (q (ReplayFast.packedGroup 6 0x2f2c274864b056e08ec48e8b0314f2056c3328c4d14be089429a8afe94f3318c6098c77044a07248804a4999c2056c635498385820abc0b582cb0c96191c3228bfd17ee2fc45ef8be702b60d045478a8d1512175c374c55914922fca19ec01b05960cd42c88cbf067a138427691bf13061ba453c811b022e2bec65881aa96bb185c29f4afb8c8a133c26082b7055e08ec59a83fd15f6295c54386170cde08946368c0106821a8a57dd1a315f631ea59ac0d9015e2cb6027807a95f732bc26784c107fa30741ec81cd159929e68df84ed09c2191426784c1057a0abc5e5803907fa16740f681191606278c59a8617151e2d548dc49e399a2468c508459d8c9219142ce46e9930613b427082cb19ce333488d8cdd13c62c0c508811b035608645248cd50ab21ba2508c64b0c922a2c54484f314f1260e27684e10c92191426784c102a22f2c01c83fd1306284457d8b03166a199430b8b5d007a2d4c59684f3235d2cd627684e10c9619246648ca718260f6466980ad075633042168b3516d613cc5b64cd389da192c32481ab02322d5464585d716162c3427a8a069917191c51b913716752d566478c8a95f7192432282b7055e08ec0f48a870cca185c0aa8b5d0b322d4a543cca7182631dc1ec8225039a2ae252bccc9181631cc30b8a56942313b40a88bcb1306130426783fd00721384165864b199a446c66e89e31606284410c80ad14920eac66a8cc30ab210b45aa4a119422192c0d5811914be14d42eb8afe94bf19243228c8f16b9278e16582b7055e08ec63c822514922bec66a49838982133c1fe864b0c8a33846738caf234630741ec86dd96a614d45a7433d866a164465f86490c8a134c26784c105820af4157816b13c61b7427884df06ca2f2c1fe81f1067a260c2cec59d150e165c2ca8a5e950f1914324859d02aa166454f4983857a0abc5e581f10982133c1fe86470c8a446c60c8a5d151e2a345428b4b0baa01ac5de8a87015a260a19ec2bd055e0b040b58bcb03e2130426783fd0c8a31846488cd3177a0cf40ad86650c2e2ffc351c3d916a50cf6048864b0c8e18ec5c28c631826054c0ab81d107b2055456e8adf159a18642ea833d15b6157405687750d462652669c645056e0abc11d8cd302b6199430b8c4d044a2c12669cc6318ee304c0e5822507b22ae25e5c0d900711b762c882c1055e05ac4f1801b05962f2c66986dd05820abc2c8816b057a0adc11d81eb13124392887c4f5123a27da872cc6318ee072c1128a5a99a7164416082af02d6278c5e58bc500360b2c66e910f0dbb1b7400d82cb21ca334a887c2cb0c96191415e82b7055e08ec0f58c79044a29dc5388a5b0a6615645248ab28ed71e8c3b54bcb8b220b04157816b13c6006c165864b0c8e42ac6308bcb0cca185c01e855909b246943ae85270e8a0c9438b831299a70b2c2128a6106760c5a630ccdd02b6319a4f1c2cb0c92191426984c119c231ac673815b13c6137c1b28caf23462a2c54785970b2a298e8a2811293c73384635815b00360b2c4f186dd19ce31ac1658c6118f5278e6688c6b02b6006c165864b0c8e109448e89e314c20cec18b87130e2e1e8c3a2876b0d9614f40a0855919a5298601c80ad1779278e6738c6b0c96192415e82af18f607ac0e58a6314c213d44f14cbf8c92191426984cf05820abc5fe91ad17ee2fec0b78617007a2e940ad866517be2d7427084ed17e213cc17f8b2c974b00f4324864515562a3c1a08be709be2fc427a91b113ed164626d84e709ca42b42c88151174a32fc62d50f189e628d265fcc3f22b92e962c8815109ca42b41b384e309ce136c00d8cbf174a432a873c4cf09820eac05b80d907f92e963d78b03123a006c3258647043208945de8c4d18e613643ab875d0eb21e8c3a2878b0d721c5c363811321ce05041928ba50a4e2aca36eccb10db9334e0a3852919b132fe27284e718d6138c673801b215a318463d8bbd196308648654bbd857a0abc5de4c61839646622c8c4e5215a0d9c27184e709b6192c32285550676164465c8c9718c2434c1e383d3075632c2630ccbb1972316c2128c61187e328e26c87570eb21e8c3c587030d721e9417181110b36178a630c2bd055e08641128c6f177b06a40d581f101b22a8602c80ae8b23192c32285550676139485684e709b6006c5e985911542292448e8bc509b21d5c3ae87590f461d143c587030e2e1b1c18b8313028610b45818ba5194632fc1d58baf878e0b8a5d2c64b0c92191c28d851916f72dec51e84f9167d2c0e26984cf05fd292632586470a4e14a4192814714912bee00d864b0c8e13643ae87590e8a1e2c38b86c70626050c28d851916352ace6308cd5039631d2550c01b0f5e43d2527c3d318e11ebe2ed85108dbb0af415781ab016e03640f8459180361394856842521e90cd619a84058992130422c82b7055e08fc32384050b2232ec61582290dba32cc3d791a10a211ebe65b82c1055e05ac08b84eb228619ba36eccb709ba262465c4591880a0adc157823f0c96191c16082cb00361ebc36e85270a520c948c2814702821b2c3a287170626439c2c89165086605ac1a084ed184d1b763d784050992130422c82b7055e08fc32582c10dba137c27684e902d614448e0861719aa333461b855904522ef236ec7af00360b2c20284c109a60d9486591490452) (ReplayFast.packedGroup 6 0x33846358a49002e283c34d81ab0382044c36086b90dca1e8c3af86c50282051c29490ed19b1283e325864914e629c485784f521d127e616082af13c605ac0a984f1056e08fc19a864509de283c5fe8bf713f22f5a507c2c309a60b04297c35d1541054e15b82af047e278c19a8645099e13040a984e109da13ac6688cc9185e333464f86170452283c29781ab03c60ff460583d9161d14be64f82c9185e005c1148c730a5e29060e09100941f08a419d86650646435421286a38d9a178c37287aa8a5f19143248ccd1992185c5908c3f193d054e15b82af047e278c32586490c8a0b040b5815309ba13a46688cc9185e42ac62f8c9f0452435452082c914ee29c436281c10a661e8c2db8703175d054e16082af13c605ac5de82b7047e0cd432281530d46301426f8ab7141e2be46318c210a5e319a57cc33b0c92191457c81ab0382312c53b8a730c2e16546538c4914d9312e8a486170a7e431c3b64af9986e08a486a8a530d89283e6308c91141e26246314a0f98c20cec15b82af047e056c6199149002e283c6608af907560f1c5594af98676192c32486470632149c28891a51566165458f8af90a2a2c62624c2c9078e434a602c645199230bc8558ccd0a5f185c29746a398d6334452484df195e0b2435181aa956f0b0c26982c11543013401a415385820abc4f1816b056e08fc19a830b0c92191415e81eb0d36301426f8aa102a60cec52d8c6119222adc6318c210c2e005c5908c3f82aa1664559c2c905c629a600187030f46194252dc2af057a07ac32586470c8a29dc53a8a7114b6175453783190a4e29a428a8ab2956f3184648815b0592446463b4153855e0af40f586450aba31840a98c630c2e1994582455d8c9619243228a6b14ee29cc5388a5b0b2e14cc66e4153855e0af40f5864b0c7631840ad815318ee072c0aa8abd156e18641bb855d22be0d3a550cc6b14922a82602c2af057a07ac85580d114b52ef615b82af047e278c32282c117fa2fdc0b78bf117ae138426e89f984522f7c5fd815b0c2e29da4f1c4e709c60cd44f18361064627e46028bbd015a2b0a571c3d3158b448c1d14ac38586134c160804d00652806325864914022b8c56184f5158930ee3a2872d0745301626d84e506c227e458184e7123a192c322855502a20adc157823f035607046028c6b184231641148656980b0adc157823f09ca136c5208c01195e309c1148cbf140d30061649198948333446178229216927e61b08323084a139c27284e309b60af415b82af047607ac520844d18022cd44fc8bff18d6319c62c8c4d039a30ea4fcc4db09ce138c272842518020abc15e81eb17b627e46028caf044a31b2602c4db09ce138c27284251802192c322855502a2301461dc4e309ca133c26083f509ce0abc15e81eb0c8e05544fc82250bae31e463883d315bd30161648ce718f633140e583d30cc6044a600ccd1199a327c0688c73197a08948964a4189ce0abc27182bd03d60adc11d864b0c8a15540a884e509b61a6c52089f91802308432b8c5893f3139c26d864b0c922af455f84f5123a27e2600c4e509c6139c26d891d1606281c0918c4b039630ea5edcb4b039607446004aa199ce444463d4a4198be034488b8c7293c7139c27284e309b62ff45f88bdf17ce308c164833b1542278c2728be70592138c5fd84e717be136c5f886490c8e06ac10c898316aa2db45218a010b2e29042ea8ca29403192c32489ff140213cc4fd4b6d89ca136c5814b5589ce136c48e4aa185922f7c5fd8bfd0c96192415e82b7055e08ec5f081eb0396089455e8abf02aa13d427985951559278e0e08a551307048c5ed46a3838246622c8caa103510cf60d3805380a601ea19ac3350c96191c2c8833d17d232ec65b898309c213b427591bf196642b465c8617007a156465a8529028e1a8c4f1811b09b21d643c586c7027e086411281ab18dd278e65c8c970c8a133c2608bcb180a0ff41ec8a9e8d4732e464b8645099e13040a88665179630141fe86a29307164465b864b0c920b04157816b18b6056c4c184dd09d232cc48e8b03187e279c4f884f313e5260e2c88cb718b6056c16082af02d632ec32486451972185c01e8aab0eae137c8878cb28eaf134c26784c1057a0abc1b28bcb07fa07c42ce433d866a164426984c105820abc00d833d09ba13ac274816b06ca260c3ab8c49123a2c0c4f1871523722db41a08c5916aa08640a286c50f461ae4669c10f197f048c61e4b5589d2192c32381ab0b6a2d542998a710bae2aa25b6c4e909d6329c6318b6d0432051436287a30d7232c65b5810e8e2b006c16586470c8a2a3c54685d70baa1c52624c2c1055e1644275816b09a6130427483651796137416582b704762c0c4f18a7915f628441a08c59180631b4112919295f7134c26083652372297e639822514d51d5e26e84eb09d2260c16082af02d60b2c3258649215632445248afb123a2c0c3ab866514be2fce29a8a2316ae13e4593475789ba13ac85582cb18c62fcc0e084d90eae1e8c35c8b6b02212fce5e58b6d09d2192432284cf098216dc0d38bf307ed28965118a2509e628525f9c039015a017c1d44a438c9219146478a4296db13ac63184dd09d22c0c48e8647035616d45aa8b6b140e175c5138c8b05b2286a5b5c12318912bee2758a4909ba42ac16082af02d6)) (q (ReplayFast.packedGroup 6 0xc8c1908bd30da61bd45e287af0c362a9a3d7c4f509ee29fa37ac6470c8a27dc4fa85d513dd1b4e19d8c9105920b8c38087a10dea3244164832518aa46ec16846d1954e27c430dc4f914f9055e26984c117ee2f7c1b68be702b60c8c1648425089a2fb40ab81c103ca044c5ea86bf07aa30ea0abcbed17ce0b2426e8bf10c9219142db83c70cc6260c08740d585820abc4f1816b02a60cd416184d3057a03540f8815701b2013401841578c8a134c26784c117fa2fdc5ef8bfb06da2f9c0ad8617064611345f683f507a62a7a06ac2c1055e278c0b58153038a0cd432586470c8a133c26081ab0c361b4419e83fd01aa055c2ce8cab18320b2430c8cc307aa2a7c54c8a9d0a6617548994619889a0eaa0abcc61192219940ad82c917fe0f6486940d58982133c1fe80910c96191c31d8b85194e318c66e82c9182616741ec81d102ae055456e8adf0c32175456d844d015a33044ca83a301aa1c9c35487a30ea21c0c35c877f05c2429c08846d189a6133c2608bf717be2fec1b6815b0b3a277c191461b899e13045fe8a4919ce16741fe833d81b20cf20e2c15313c60cd416184d305820af415781c509da13a40b581eb0c3614bc15782bd03d62fdc5ef8bfb17c2185c570461b89d213b426784c117fa2924673835d0b3a0c8c5e5844d07f1071615b82af0476054c4f183350c8a0af40e284eb17a61b4408d81ed0c362fdc5fd8be1141e185c1128a768c37133c260861b07ea1b4a368c33513c6054c15b82af047607145e984eb09c2133c26089e50da2262430d83f5116229043d781171416185c3378511044a293c6364a0b899e13041fa864b0c9232ac63c8cc3183208941ea8b0d141613d458547af899e13041fa859d0f5e32ac6618c1907aa29b24c4c98917f51b4619a89e302a60adc157823b038a2f4c4f284eb09c2192c26784c1141e186c1fa88b114821b4430b8535195631e46618c19044a0f5458546d189d6192c32382c1056e00f42ac86d1168d290652b8ccc941f134c260836d17c2089455b49e589d6133c2608bf7150e186c1fa88b181b2020a288c6490c8a00f45ba84f51471071615b82af0476054c4f1864b0c8a134c26082c102d607145e98a0f0a2216d40f486d317be0db45f0815b044a29dc538853314d5144619a89e302a60adc157823b058205ac0e28bd3141e137432d864b0c9214443d78a7314e213d448e89e48f5f192c32387af044a22c42eb8aa9154614cc2ac8a8d18ea0c6429348b18c92191426984cf007a2aac27988b08a2319143248a0f0b6e0cd44f18153056e0abc11d81c517a6192c32384cf0982056c5ef8c4d044a144429a8b1b0baa2c442268b3507ed196e32486470c8a31cc62f90ab044a29dc53a8a730baa29bc2268cbd223e196a507c33513c6054c15b82af04760b040b58bd3038a0af40f58a0f131231e41128a5b0ab9283e4f1898918c127e606c80b691630bfc541461b889a439a0e2cbf719c2329c16481c50c3616d40f486d381b202bc32bc04f00f9186e59a8a78838b0af415781eb166a2a1a0a9c9e3056e0abc11f8153116213ac57a81c50cae1b4c114864b0c92186c0d5811b023229cc53884f513c9186e27584ed0c351b4e325864705820adc61b8617007a156461886d1829614a232bc4eb09da13c432484cf0982329c66e9149160606ac0f1811907fa304c3378a0707b22af427a8b0c838b2bd445884eb09da054c15b82af047e278c322869b038a195c36882c90da6185c53b81170cdd1b4e8ad8c368caf30cc32b8ca6838b22c42758af50d3613b40a982b7055e08fc0e2861b8c361b4627886490c8a134c2678cab0c2e27e230dc4f10c96134c2678a0f0c2e14d464a82ff15e10716458869b09da278c6538c77059229044f18c77116213b465382c909d633745c2869b15ea04240a984f1056e0abc11f8a0f0c362a840bd81630da61b44379877d0f021bb4581817b0c361924323863b156a07142cb82a5163e2bcc2fc82f516f92ad655f84f315692a1e66e84cf09820ff45434af59162054c15b82af047e278c6708af915e92af63258649099e130458c85970b2a2af458581e307f92be661c801709da32bc2758ce70c96192426784c115f206ac08d81e302320ff460e83d913db2a6c4f684f515312be62768caf09d6339c33281ab03c630741ec8ab295eb13b465782c909d6339c61c82b7055e08fc34d8c7b141e2a8429a915a9543192c3248b190b2e4402507c4f10c92191426984cf13f300f457a8b209163054c27882b7055e08fc4f1864b0c920b0415e816b13f213a45078aa10356070457f8af913c6054c4fc84e9141e2a8415b82af047e06ac0e08aff09820b0c0f280e90b6a192c6488b0502b614445ff85351616268c1ea806718ba22c41d3805703512c1663184f1123a2c0c5b58a0695ff45241148c21184e056c6004aa193c6054c16082af02d613c415b823f0c96192415e869b15422be65398a7109ea04b44f24aa18d36278c4fc84e919220b2455081c115f2056c8808c4c95f3440463b4aa193f213a44f18c910d36054c50784f1056e0abc11f83350c962a842888535160646ec5784af589e60bfc57a4ab78cca192c3228aff0a6a2c12550c6450c9216dc1e382c9099213046198a7907da115c854832308620e8c19d9138941f0b04157816b056e08fc32586471872) (ReplayFast.packedGroup 6 0x13a40ab86450c8e17ac11b865f18c6316462f8c21033607140e081e50b6a26240a941c589ba13a458184eb18be24744ef801718b2164c32285d30c9218ec26784c10b6e28041e383f704e6018c0ec86e30de61f1c31084911565055e32286470bd608dc32f8c21002e318c62c8c5f0bd2109410c864b0c92134c260844b06ca316c48e8b030682277c5f98c34829b0b04157811709d6138c0b584e909ba191432380530bd608642f4864909a6133c26082b7047211442278365029a2f2c0f483f70b6d053626984c106ca42b43258bdf17e22fdc5f38be902b60d043748a88822f014c0e284e709da0cd436984ed099e130439583f50c8a191c2f5823709ce13842f484250c922c0c3ac814d02ae0cec30d86c70236045c4ef8a010b36194a384d13714691b1e276833d03c6046438486c719360f5c601470993be260c29a810c8d8f0f4c1ec8c06821b192c086461b8c8a191c27684e10bd2109464f91351979055e27084ed1606191432385eb046e17a421282190c9619240ab81510236045c30d8c9f197a30bc16483d30d8d053632286470bd617a421284e709da08dc395875909c22c0c26084c908aa192c16082b7199a32ac38483190a4e325466a8559167e2c8c28d814d14951c2632286470bd608dc61b84ed19560b2400b82190e12055a3acccdd194e330461982c907a6005c8cf475783c6020a395c6450c8e17ac11b84ed09ce17a410c84d30982112c856836502ae0544866915b18551ca665991b9185e006c61a41578586130416082bd055e00e407481e302ad1c260a887ec8da7191432385eb046e17a42128bfb17ee2f9c5eb82c9002e1b4c5f4844b15c62fb2369c2c90c8a191c2f4842521e50cd60e284ed09ce191432380530bd210942f5821909a6130415b82af04721144056844f06ca2b0c19a461b9402277c2cd859716de14cc5a8452f87aa2aca19ac4cf09820fd426983650c9219145fd8bf717ce2f845f48bed06820f4c5a88b530b2e44820e2c6450c8e014c2f485eb0586134c26484c105820abc0e2833502d6186c36982370e1214bc22a47098c8a191c2f582370cbe308400b85e9084a112c62d82cb22a6137c16184d3099e1304157803901d20fac18482ec8da7137c16082af02d60af415b81eb047202b401c891d05ce0bac4588511140242ac364c59d1999186e32286470bd617a421283350c36086436982370cbe30846338c5905921c2462d844b18ba0f4c1d1872b0ede1b2486a866522691c26164801721e51b4e16082af02d6192c26984c1057a0adc0f5823908a20d945e5851102aa2b3c3ab8a5d223632e230dc219057a0abc6318cdd0cbe465411b8cc103d631dc0e59121078e0f5c4588c12866b191432385e9084a17ac10c864b09ca0cd411b865f1842319c62c861b0592112c1b08c5d0aaa0f4c0a886c787461cac3b786c921a9186e32286470bd608dc32f8c2109ca17a42128219215a316c26c801b0c9619143ae87590e8a1e2c38b86c7062e456486a433589ca136c32286470bd210942f58219099e130415e82b7055e07ac11c80ad089e2c0c48e83f5066a2804041851197b62ffc5a581cd18990cd66398c9f199a03448968cbc838b191432380530bd210942f5821905820af4157816917be2fec32f919508a208dc5f68be9235a0d9c0f58be117ee072c890815b174a16543ad41538c962c0c48e870913be14d408640d593be192c32480d50bae281c58c84f915e1035632586490c8e2dea029c9e3066a133c2608153038a035427084ed09d6014c0e0811b03c604641fe861916062f4c30d86d30a22277c2ea861713ca322a369c4c1099e0ff43228c9f199a302c164861707b200f454f85a10a6e1e3c5c682e28c37130426783fd194e332466e8cc10592277c1e9861a821b28cc89b8b3680a7035427584ed09c2054c0e289e3066a06ac0d38219021a2c0c19e811700a618644588bd30da61ca421289950a2314444ef861713cb330c60c83d51955277e3248645007a323c52184f71689144632585110c2e32ac66182c907461c9c3d1870305c60b8429991371465265664f8ccd181632f4164861707b21bd2394c323005e016405846f58bc61ca41d146d38c92329c6648cdd198228041e985110ca7165c51a91371671014e26784c107fa0364029433d85820af40abd1710239043606a84eb09da054c4f183350c8a134c26784c105820abc5fe8bf702de2fec1b68be70c2e0c8c2268bed07ea0f4c2ce866516a503560e2815313c60cd432282c1055e05ac06a84df09d20cf45fe8bf717e22f7c5fd815702b6185c0e088030ca6043219ec4e906ba2984191415789d2137c324864517ee2fc45ef8bfb02b6185c2ce803d15560ba42798a8281ab0b0415789e302d6054c0e2833501aa13740ab891d16060cf40e081e50b6a186437a8bd30da62f143848c5919360b348cc47099306192c32289890e120cec16c91b70a6629f24c4cbff07aa3172384c2c902261afc36087450dca1c243b982df0a7a13cc27b8a3a9307192c32489ec8da713746538cc90da6330237ac4dd160624748558c91149242a416486d302b619945ff83d505c6144464587030baa1e8c39383a28da70b2426e8b03123a304c1ea85110c37322c2ea8ac4867b1374581891d05820abc0b5864b0c92191426784c10b6e0cf41e383f7089a)))) (q (q (q (ReplayFast.packedGroup 6 0x19243228c5f18ce196c264803c873b0464029804b09da1394327801d055e0b040b884e909be134c267839d0b22333432fc30903d1196e325864913d22a2c27a8a888b23070c08c8053009613b4272864f021a0f1c00e82af058205c4322859d0382447436086e50ebe10d48e384c98c9619242ca8533154d10d63248645151e1654545439d8c92191462f8c6718d6185c01ec03d155613d44fb41c38232014c02584ed09ca193c08683c7003a0abc160817109d2137c323864506760b9c0f48c5f199a16740e081130d821ae437287a30ee61b1429f91550c2e086456c411980a6012c27684e50c9e04341e3801d055e0b040b884e919ba318c660859d059a004c0e081d8821b012c27682c109be0af4096810c822f114432f410d80a6012c27684e50c9e007415782c102e213a426f86470c8a133c26484c1022e0bac17483f903d2317c6648ccd021a0d146598323023217ac66884570cb606ac03c85908233109410c875b22aa11443668cd10dca185c3d585e2821b13a426f8ccd09ca33242768c5f00a6007415782c102e219243238645057a2a3c54586170b2e33440868a5c822f014c00e84ed055e0b04272817109d2137c3238645057a2a7c4c18c5f1992333430b859d19a2043643a81ea8097014c00e84cf09820b04157804b09c2139c27583f502de04341ce81c302be045c1a58cab0b3a046419ecb0303d1045e029804b09ce13ac08681c302be13841ce82c1055e00740b784c109a60db4267830714210436029804b09ce130400e84cf09d60fd416082af02de043408c833c821b13042698053003a139c1b6811709c204341e7411789d6139c270864b0c9219145a78b5316a2045c66e8cc90b2e13d4566811914410f3e64f834b1991070e3958cdc8097014c32386450096070c27184dd079e17ac43086e9123a1b421e7c0530386138c327801d055e0b040b8804b09ba0adc11d83cf160624740f48cd10cb62bea1e7c2b7055e012c11d80530386138c327801d058205c426084d306da132434d845714d60c8c37441e98c9207a20e3c64b0c9228920e1c04b00a6007432486450c76134c26784c105820af415783f503d610d4277836d02e213c4327859d1956319c63c8cc319ba0b241a58a8514ba2a3c54583c9079e070c0e387ed0b7e174c3cb86210f321f0221ac04b055e0af40f584cf09820fd4029801d0c8e1914160816906ce308c43085eb086a1cb437181590b3a296c1128c78886b012c029801d05820abc0b484db057a07ac26784c107ea10d43c58133021b2c0c08648618c8e191415b82af047608e422885e882af19240ab8a068eb3282427a8b008e5b32bc3ac8ce68dc71b8c633443589b6192c322859d0aaa32ac6338ccd067610d21cecc9f199a0f4c65e404b80a60e7427184dd0c9e012c1e3891d0da21cb43c7cc590696318a396c4c109a6014c00e836d0dd20c8c212872d193e326c166866319a51cb602982c906963304664866319611b46029864f003a0abc16081710982134c1b6864b0c922a245458aa513d1012e029839d09c6193c00e82af058205c426084d306da137432486470c8a0b0c2db81c103ca03b4025872d02261b0435c86e50f461d7c36288610bd62614368878e930b192c32486470c8a2a245478a8b151a29ac2eb8caf19a213cc369486180a608648aa46d186961b423adc2b7055e197c11f472d93123162025c01d0586134c1608a85130a008402588608dd31d6c3748ca6873b014c00e86470c8a134c26082c1055e0e746558c67059205a4396836d19ba0d2c3f688758bd608dc32f47ed8c8e014c0ac8a8d0c8a2a3c67385d70f5f42fc8aa472d80a6319c0ac82c1055e00740b4864909b633345b6891d03d307a43d789f309e6279a21ac2c90c96192454c8a9b05c613d489e439d899e13041fa8053003a192c32384d305820abc0b4843506da193c2ce81c1073a1cac3718013223a1b0435c86e50f461d7c3628141028e14a45c9872d06961e3e8948c9a8e5b192c3238a890a2e2a321cec59d038213042698053003a0db432586490c8e191454287f915322a7c54e8a9b0a66318c6538cc102260d0c35f8cb70e8a0c8c3968425073a0eb42b9858919b5193e0ac91c2886b014c00e84cf09820fd426d8c2306762db421a81c1123a193c371815902261ae43d186c50f1d1e9609289e68f1f014c009864b0c8e2b2c2948b930282052462283d318791b8e62c83d318b9193e0868053193e317c3c586dc821b1924086864e886b2db426d82c1055e014c00e81690b3a2d543c58a010dc610d23c5c15918bd1d6e1a2834b192d1d661e98cc48e57329c1e98cc0821b1924086913721e11c264da8a7f003e21d2374c343196d1b8e32489df0b2e166c38444358c92191437189df086a2872371c5970b362ce216fc2c905bd193e0868b3909ea285a288c64f020d054e27482af057a07ac26f84e505d20fac2888153140229020aac61702aa277c62f81d118151b761648a628da70b2461681128da333041ea8c128d8f1e2c3b646ad8f421ab40814653a1621bda30dc6170bc50cd62f190c50f4907a632586490da1054e6358cd102a628020ecc113038b000c8a686be82af13d4579415398f6072460e414d89b2000c8a6875c822f192c32286dd1509014e02982c1055e045c27184eb02d6053427184dd09d6) (ReplayFast.packedGroup 6 0x184e3228b9a8b0f191c2c3461181ee232a307c6431409183620d918e837f083c0df404d81fe0132024c0ff009103b607c80ec81d303e4074456d8c9615b22b5c64b0ad515a632585688acf192c2b345d18c8e184a2e7c6490ba1173632286388b9719242e7459d8c9217322aec6490b95039e07c80e681d703e407544d38c8a18da267c6450c69132632286328983191431844358c8e1842202c6470c1d0f3e323860c860b03fc182439d84c646121b7c2a509721d4c37843698d5a1ada1b3c615084a17c219ec6e705490ba615286f30de10b0e0d1814522d61b5a160c5a10c2a17c215ec0d900650ade2f985ee855f13643ae87450cba006c00141e980360b2c0a6415785920f4c0ab41c789b242ec3b6417386de12fc1b4416d82da0aac0b941c385922ab20d8c7bd0d9d055e216913282ab0c8c056803882a7178c8b4871681a30b2456440538c2e0cd2025c7450cf100f61ec82e2804b009416082bd22e10096029801d09a6130416082b7055e009427084e709da0db40b7804b01a208ec01e86e303d20f3c52f8cd0807b009427384e100a6054c01284ed0982134c029801d09ce0db401e81550b221b8c37481c682ab0adc157804b01a208ec01284ed0982134c029801d09ce0db427586490586461c34d8ab70cde33746538c7705922a843ac8027134a13d44b4404b804a13b426084d300a60074273836d09c2191c32286e3009617ac2f481c3043208dc21286e9038e33240af87288097009437182c1055e014c00e84e702de13b426084d306da13ac2708645009607a466483cf199a334430b8a8e8097009427384e100a6012c0a9c15f1991012e012803d0dc613b426084d300a60074273836d09d60b0c15b82af13be071c37480270cca16448a48cdd230e08fc55e8a0709ee266a012c03d00a6007416082bd055e05a4025815501a2009427284df09d2054c32781eb0d91034601e86470c8a0adc15785eb0bd2113c11c402580a6034432784c109a600741b682c1055e05a401e86470c8a0af415b823b004a16443748a8f151a29ac20285d709ba339c0f584c8804b0adc157823b00a6034432784c109a600741b682c102d2192c32486450d3629ac5388a7314ee0f3c01285330b2e0ba2068c2c1055e014c00e81690c96191415e84db09c615540ab8c5f0f16327c06881eb06761b741e3859c82ab012c16082af00a600740b4803d0c8a06c427284df09d2193c62f8cc9199a46540aa8cd10382185c0898803224d06c6025803d00a60074323864509a6130419e836d036216441b3844f0bd10d9e26084d300a600741b6864505820abc0b4864f0dd22a3c3238a8d080a13741b3839c880b1b3462f439d99721c5467343678982134c029801d06da1924545863b057a0abc2c984c9073a10d40f88405150a018c0d2807714b2220c45241b180a60cf432784c109a600741b682c1055e05a43238645056e0d9c0e181b1047e13740d581c1004a2a3c5468a6b080a175c673402580a6193c3c781130d721e8c3628025195e0d2c6704025856e0abc11f82c3003a461c012914904520d2c61340258c9e0b04157801d02d225fc0128144880b191c3228a8f151a29ac21a85d718d61b74657436780a60cf4327803d0c8e191437483670bd617a48ca8219084a308462d801318690d9e029833d0c9e101219ec04b09b62f1206ac1c1043206aa025c2c1055e014c00e8169007a0af415b80d50096055c32781e9067a0b9c2748c6703d631e48ca823b0aba339a19ec2c1055e014c00e816901aa012c0ab864f03d213c4581415785820abc029801d02d2192c32284e30aaa0d9c6338c7910c2070c0ac8ce7044a296a025c4f105820abc029801d02d2134c267804b09ca055a025c03d05820abc029801d02d2134c260804b067a0db432786c10cb50cf606a84f105820abc029801d02d2138c63381590679012e27882c1055e014c00e81690096193c0d8404b80a600741b381c30095035627882c1055e014c00e816909a6133c06a8c2302af193c32f40d585820abc029801d02d246b406a84e505ce193c0f440d5838600f42c984f105820abc029801d02d2133c260804b0c3211341fe83a9160607a406a815700f2465a0abc03d09e22c0c4ef844d1402165c55786490c8e2d0c2ea8b3c809713c416082af00a600740b482c3056e461c11f8b0303d203544af804a81ab0564635404b83d2192406a815709e613dc025415781aa277c324864702ae1c22371c4ed09c22c0a0abc15709ea175c50d46d18b76167a0e3c64b038e1b4427c84f5164d1b46325864916ae13dc59446cd80a61ba4856803d232a192432284ef193e33246688cb30baa005418b87130f461c0c35c82e3223a0f1c0e085b6836313042698053003a0db41619187007a192432284ef160607a466483cf185e26fc06281b118150ba626d90f882ab137c272803d0b3a0ba41f581e91992055466846c18dd216462268322899329741cec6490c8a2a3c2cb8a8a838700f43238645089617a208cc76f0f19045e3b787a6821b015403e404b92ee007c42d403d807a012c27684df123900f6029804b09da1394327810d003a0abc160817109d2137c08c81c3007a1324666865b068a32e4191811707391576112855c8993012c26f84ed09d2014c00e82af058213940b8810d0c9e04640e18591007b)) (q (ReplayFast.packedGroup 6 0x5ce5be838b0ada0d940b98199094e00c25bec38b0a9606342b64b7b971a1d925bac52d0a520e442b64b73872a159a5b7c4a301cd2db620a8b6b893e0b125b4c27f093a02b40744b5d88660c5a5abc2cb21e9166685890cf05c216640884b558b5607ca5a9c4170b952d4620a83a507f12d3e1f683a68d530854354457588de080c8b38605045202e20ffc1ff0aea16f25a5c19900992d1e09284fd0ece04425a2c44b0641281e2398479075100960128a06845f009411744d7804a2e5a162c02509ad090e01282c484830904153824296870c9419d831e967b2c5c4ec4a77812a24b253aca7514ee1754537478785aa141c3c34b398d2a0682574cae905a525f624a8279231925ee13c8622911b2364032888c910f23440338886927b24f44dc809315ed2336466897d013225ea59ac125021d2ca611481449647455c0a14b21a1b21fb258fc5bb0ab2209258dc2c70e1d2c661f981ea962f2c54049895c958700445614b0b8026432a582c12322b92c0e0f1807a9603462c31c41c7838e2d7257fc3b105a5067e88590ff033d2bee16584d88dfb0b4c37e8102958b0f1c1668ac48d23031400880a90d2201c257cd12722391b9630b86e495eb0f5c5624af3889a0c82430c86100592bc64cf898f00d2224a4d4c5d513512b8e1df83a695c30cec86842db8b2a0b6a56fc22522011c8e0e6872295bb191c3aa46dd83961b7256dc123021d2b6619d86dc959f43f40874767a28e1d9a566c1c1035a069a565d0df05a52b0e062802c957f0bc48684abd971a0b7a351c6a302892ade17891aa956b05840874aaf82b6043a555c2030c6d2a9e0ad9198954b056c0894aa3885a0e8a550c42d15892a7e18c845295370ec454cc2d50a0e1b0616384d88bf705ec36087750efe1e043dd82e90e9e17ec3114a8f8b76452c32784fc9357056c4d54a8b8ef61f0a33dc67b0d16022a544d16f05492a1e00d8316950b0bc41688a838ef20b7a2a9c5530b9929fe10685ca94f303dc25c86390cd21a2c021829d011529ce12d80c094e311c422c4a6d851203aa363c34502be1b1a535c44f0751266e53482de8d8f006c16590c321924454363899a94c706a40d38219038242da530c0390066297e0c5804c94bb137c6f6431386820c4a52dc3d305c5296610381ec8f4f088c3d34a57981630241624a4f81ba059c01c4a4b82b64572524c3d7073d290e2768d889337266c0a04a41864e0b5418ac315075a10941d44a3b8046010a51ac1cb022128960e88110943b0f1c509c3ad074d284622783aa941f07340d14a0b89ce37ca504c0e90071281e12f8187058928160d58ffa94032f045df82c493e70d448af8b888aff0ec42bf49f18396067a2bdc5bb0af527be0c9856a8d7b046435e49ed80f610641fa49e989ce37c24f2c0c300e1278e2ff846106dd277e1798d32937f0f4c17049b5a306188a3a6c2fb0e99266e18985190a79265619382d4931343fc32c49858bde17ac1438612930717c42f4825d0ba107ce106859c83df07cc15481ee92ff088c886497789ca37824b4c1250221257e1de83a8923b17bc2e882a70b9923ee7e581591d45232e67182d0914b2e34171488385560ae40f648758ab213ea430c04b0d95216e0e687848fdb048408147bd86820b8a3d8c1d102251e9e0e582c28f471a5c15247a1884a0c5a1b3c11906cd1e6687083168f2f0564089479595920b823c7c1af020d1e3620b859c8f1710941d14785835e067a3c1c12122b91df62cf84f902211dbe0ac81408edb0bc4170476385f20b823b0c2fb1a611d7e2dd857c8e071c0c26c475d85c21d6e898839e8eb3453c36c819e8ea708b40d4422f845e08d416247518432050a3a6c32705a11d2e0a487428e9306b42c6474785e60b823a2c1bb0e191d0e09381028e7f195432690c922121cd60a181070de30864378472d83c606aa395c1e3234d1ca62dd8723a2961c765ce859e8e370ec41cf47178e9e1f1238ac4e51bd91c3611b81a88e0744ac1cf46f58c62433c17046f3846e469c0e083668de306b40d446ef885e0e8a376c34305c51ba62ad86e78ef612e21b3c5a106ce0e8a331c2cd0cc51b9616686f48dc703cc8c446e187062f3a36dc0f5162d1b5e0798742881f18fc20746cf881a284a322c64516d11b3607987948d93103460b46c18c862df235cc63f16e51ade32191bc8c93192447d46a98c9245e216ac2c705a9170632085c08b7f19042df40b981e602e2310c63d0c41188e31e86228c3f18f430f42cf858e0b3a169c2c705a50b4616382d08b7b19042de42dd85920b72170c2c905c1011607b8044808303dc020455f8c86157a045c0f50115021e07a8086811303d404446038c7e180a303c63f0c0d180631f86008c0b18fc302431385960c4a18ac2cb06290c5e16583168ab7190c2ad469b8ea21c3234bc7510d51000e37280028d2b1b9436d46878dca1a1a33cc7450d2d19ce3be87228cdf1df438e46658f321cfa330c7990e69197e3cc86e08cbb1ec438d465b8ede1e12328c76f0d29193e3d187628c971e8c33946478f421e0a31dc7a10ec113663ae84d889731d3425c46398e9612e231bc749097118d63a384b8854b1bbc15246338dda0a92001c661000518c63288002873f0b341cf43a3859a0e8a069c0f101a5010e07b804285c70b2417140d781e2035a1c0c381178d) (ReplayFast.packedGroup 6 0x306c313856b12b20614111833d0dbe075201fc4c3055a174c08a84cf043a169c2d2803f045203e407e808109960ad42e9843501fe03bc07d84d5057e26844348b15124e22bc5848abb0c7e11bc12a806b080e123c0fb8271181a17d460a85c30ade2c440c2838506dd00fe2e984c3055a133c2c984d309960ad421a80f901de03f421384310856088414888890c7e00fc04a829515e2267c20382db8c7219941ee403f8c7e03e407e808101fe03bc07d88d3107a2444492806503ee09c420383dd181a1d0439e85f90d1e0cf431a803f0111088607c80fb05b5087608a84cb056a174c21a80f901f6087411082db813e02642ec88e08443174c26182ad099e164c26980ff01f6223c11082db052a025441e838506f224a42a3892085b70a44209820509960ad42e98435111218fc215842701fe03bc07d84d5057e1e6c3a784f10f3a15bc2de85f706de0b6c04a883d030a24a216dc0ff01f2212c0c289a28443132c15a85d3086a222414884c3055a134c29884cf0b260b6c110488f81f203ec4d280951255222607c80fb134d0b6e07f80fb052a025413a883d11fa0e142a48928852b03fc07c884b070a0de44d1854713390a4607c80fb01fa222404a889284430a4414782950856109c07c80ef01f6135415f84130f361d3c278879d0efe15bc2de85f50ab6268c04a8928843b174c26182ad022a134c29884cf0b26132c15a843501fe03e407784d5057e03f416d856f111e08744d08869162a22bc5898b110c7e09541028413030a0e1453a868f05d2031c043421d81fe03e4077821d0442205404989d713b2213c53b89d4911f03fc07780fb01fa249c4ae895b1086223c4ac821d044229de31f8205082606141c282e914eb1e7c3c085bd0bea156a16dc5d309860ab408a84cf0b26134c26582b5086a13c411482da920f256c04989d69137024c23789d8902b03e407d80fd1136024c447479b8c8208142098b010b7d0b6e29880ff01f203bc07d80fd134221a458a8927115e2c4c31f846f040a104c2df879b0f3a1dec5f98b110a8e2bf424983790e9d045626582b50ba610d407f80f901f6135415f80fd0cd618f42ed8a77134221a458a8927115e1254237811505b605fc0c2818102f2241c5888a0d14ea27bc2b7850b0a1a152c5898aef15fa104c0038383004229e216dc0fb124e132c15a85d3086a2c54237825501f2268424a827901fa22bc07f88690c7a03bc26a82bf18760a9417487c70f3e18942c98c3d162215bc27882db16261424577838308220dba16dc0fb124e132c15a85d3086a2c5423780f91342125407e88af01fe21a440a863d01de16542098b090e9e17041c183790bea2bbc16d8afd05ca328261ec0ef05d21e0407e88af01fe21a426882bb070a2fcc1b784f10826172c5894c3b81f2268424a827901fa22bc07f88690c7a134415d80ef040207dc10281fd141a2aec5898ab10f462c441c28c3b0b9630c42c985ad160e189458484030e2d30ee278850f17122bbc3bf84110e9d1e8e26a82bf0a1615ba08ac4cb056a174c21a80f901f619ac2ed8a77124e2c5412a89a1092a09e407f88690c7a135415f85310ad62c4429a8185070a29d407e88af01fe21a407c89a101de0afc156816b02de00743d18abb022a283400282011873010c33486328f4701940fb87a301ad176e07c80fb0bb6175c59e4a7781f203ec2ea89a794ee269a3d3c15b0f4d30de10381f082e30a2c2a7817109d6173261ac22b03511dbe009876e814b1a4c052479585920bc43ca440b881615cc2de40c188ee0302619c4db0b9901e603c84a301d130c610985850b9d30be0c8804c985b00440014c2b802e000a565cacb05b92186430814498530c841c38322984f18242f745438c9e1aba1c5c543071615b2612c4bd097e45cc1764b6d870e281c1d58b6d0751304e166912498031a642128c13184a300419d80f901fa45041e383d500fa2eaa600cbb9184a0c645f38c0096330aec07c82ad01fa01ec58c807c984b03fc07c80331801308e1e3807c984303fc07c8032982f305c64c4c1da2760b7a60cc0ff01f20d740194c17889a3092609c699002e302e15d82b5057e0ab4500844d1759242e07c80fd1215301e00d801718511a6600d8bba817302e406991030d313016043868b0dd5300e4c481a295972b2c3804c0180262ea2095c2bb057e04aa5cac2fb05e22e52116c22d0bd51d9617d85bb05a61d9427e4bff82ce08e25fec34315652fee1a58bf785e20b7a5f9c185070a2e221ffc205082602248e5804287f70ffc25e83fa8413007c13a80d683130dfc2328638826708240c4811502650f9e10285bc81db03b40d580e581ca09fc07583e717e503b614280ed01d62fce24e83aa97e30e7c5f6cca905a52fa614384a10b6617322c3c2610b0d1d96283876497cf0d7418f4be186c20c7a5efc4170ab92f6e1ea839e97af0e2c2b343cf879e174425d84750b9a17c25eac28d095203aa5e9c47508692f3e21a858e978f0bc41684b8587622e125e2c49b0bce133a28ec5590a392f065558602977b10541fe4337872a15b2199c337098e0cca5d7c2f305a1154e252855296f716ec5bd84fc974b0bc41694b9b88960eaa5cbc473066103b61428079094603b2581c0f901fa2c0a5c2cb8505a92e4e0098002970b32a41d04b7d8a5214ac130847d0809))) (q (q (ReplayFast.packedGroup 6 0x32c0458489012a0a4426180fb056a132c15f82ad0a9e17342c981bf111e104c0a78461125a17442b883e70b5e05c42d88793124a0074488910300d6035a0a7c08b0522104c10280ff01f6025441e8385030a190c065848901de0ad426582bf06de1d3c3ce85bd0ae217440a788f6837f130c15685cd01fe03ec04a883d070a0614321848905220aec07c80ef056a132c15f80fd05ca09a44888081124a01940fb8c0d080e30442ac8a570b86174460a89e31111032e07d808b012a03e413c827504e219ac47e82951221022e04584d5057e032c58881338ad6136c2b74115892a25ea065c0fd011622bc08a8b130826081410e80fb124e03fc43480f9134203bc15a82bf030a0e14065824504a20cf2065c0fd115e03fc43480f9134203ec13c80cb018e09d4138866b07fe29bc55d81bf000a04cc5064245830a0a9433f868d0c22031404340cf830a104c1028255048a033c0648c04848b09542378385030a104c102836f018e1b6a08ac21d011603f445780fb124e03fc43480f9134200fc26882bb01de0ad42658245022a08040fb81fd141a2aec55887a305ca2c443358385092a0f142e8859d0d522c5c2c98aef08de10444be43c581fa22bc07d892701f2268407785710b0a160c5838b1708d210345e0421d811603e407d84d5057e190c31e8b110cd607562a0856a822b022c1478245022a03f445780fb124e03fc43480f9134200fc26882bb01de0ad426582bf054a42f4346822104062bbc0ea8a0d000a1b24583821d0ba2173c58b850908de1ae45888517067b053c52341d581160a3c122811501fe21a401f87a303aa0e14588428f81f2268407d827904e219ac1728aba848b03ec045892701f2268415a84cb049a0954558833d162d075607e88af01f6249c07f886901f2268426880ef054a42f4346820304422bbc354821d160e11a420681d506dd08863468411044108762b88581162e11bc301411581fe21a40c08185141a1e8c588408b807e03fc07c80ef01f6205408a8093048e213c04584ad096a12c420684070822104c4e389cd1362275c10e82690cd607fc13582e9030206144b9824513a909ae26880f9040207f44b9898d0b0a1aa20ffc4d1057603e43e387b90c42164c2ce85710b0207fa134c4d109860aec15685a5056d087607c80fb04ce09b44cb82e50cd5022e07c8115012603fc4278247102a03ec0458973000a0604100821d0cd609a452689d4836308040d8426981fe03e442780ef09aa0afc2b5854704d626f401b898706f2270c1348b831871087640a820101fe03e4049884f048e03bc31e826d0361022e07c8115012603fc4278815007e03bc07d82b509960874045828f03ee08140fe899713ae26343d189d5070a0b9433583070b2616b44e6848d0c421f143a7889b067b160c2e8430781f203ec04982e50cd603fc4278385048e134415d80ef16f2172c0f9889b13b217b4278857119ca180c3da87b70ef61d3c30e8bf285cb134426182bb055a169c15bcc330b95022e10f808a852b130c156854f0b621732135c4d5057e15242b5408b822a024c10e80ff01f2213c01f80ef01f60ad426a84cb057e022c0bc8185130e27542b582450a62152c2a489b1137a19ac2f88383092210d4311889b0e2d07fe30189d8811703bc08a8093043a091c375868b102a07fc045424589aa0afc286856e8443001c045421d81f2190c32089d50f46275a0ffc11501f2024c40a80ff109e001c4d884d109aa45fa0b1c3d50745045607d82b5099603f408a895d0ba2058c2c1858100c106c600281811511058e26582b501f604544ae85d101f2236c135881509aa0afc4ad81ff0ade256410e8163048a053c47c416381f603fc421818508260814320857101de0ba419e82a50f3e440c0d8867f0b820f9c27984f5126e058c07d80f911b6134426a8493091e250c4a882e5060d058e07d87d50e1e130c15685930b9a14c407d80ff1086061407c88db228e058c48285531286008430841638412007c5128162843b03ec08a895d09960ad42f8843483ff132c15a84350be206fe26182ad09ba30ca08ac0f901f6236c1358815049204544ad820508260adc0df41d58192021a0dfc63f01f603fc42180f911b600fc26180ef09aa0afc1568cd7037e133c335849503aa13c42b78959030a15644da41d581f203ec46d84950c7e03fc42180ef03aa25640c2838505d20dbc3cf85fd0b81075607c80fb11b6125431f80ff108603bc26a82bf0ad614c431187c10f8a1f1c8c582e90b8205e42fe89050e9e152c1bc8942837f18fc07d80ff108600fc07c80ef09aa164c0df84f10b7e1e4c3cf87bb05d205fc0bc818511f224144ac89ef0a9214c430f866a837f164c01f8cd70c7e03ec07f884309a203e407784d509960afc2b78ccf12b215640c284f50a2e0ba447888f90f8e1e7c30f85bd081607fc33585711296243c0df83c5035616cc1d54115849218fc2f980f901f6236c13580ff1086205401f84d1057603bc26a82bf022a17b43358cd703aa15bc2e585cf199e25642c985710ab2061430f87bf0f8e080c174860303fa119c48785851295075601f80fb01fe210c5d38007000a24dc28788f0822b17cc26182ad022a17bc2674115849218fc07c80fb11b609ac07f8843102a00fc07784d5057e03f42c985a70b4a245c040806503ee) (ReplayFast.packedGroup 6 0x104c043804501f600fc1268c2703aa19ac13c824516221254039851306f20084147817f148e148419e846f0e9e1edc303428f8c6619a4020424d80e62f32067c46f0c0d03263208513081e170458a879f0a420ba40bf8a46818f021c039804501fe21a407e88af016600fc28984d1057603bc14780c7170e173c27884611622192450680051741031e059828f010e01cc02280ff10d203f445780f9134200fc28980ef01f6309c0ea866b0c7a031c5888185048a0ba4258840d0f722c1c30385811629031e07c80fb016600fc61381d507ba19aa043c073008a03f4457803f0a260a7c10281fd056e2ac404385830dae0cf2043c0fd115e081415b81f7052a13445aa407381fa22bc268857100e607dc102829516aa0ada039c0ff10d201cc523817f008a03f445780b301de021c25a84b108262d0415b86a1051e0a92043c0ff10d201cc523817f01fa22bc26884d50dc22bbc04384b310ce00148bf8a0c810f03fc43480fd115e01cc52386e115de05fc2b8804501f2268405984d101de2d04663869d0d4200143458a0d010e1aa406382b70c820a92039c571008a03fc43480fd115e03e44d080b3007e134415d824d067a18fc23780cf053a06040c28a0d1622192429182b715ee104c1bf80730dc61a74064868b010d033e126833d08de03fc43480f9134200fc28984c309aa033c588852315ee0dfc14b86690cde0104195801d003e00841858a6f15fa152c1b5429781fe21a401f824d067a033c588852315ee011434f80ba819f11bc31f804501fe21a407e88af01f22684059803f0a26134415d80ef01f6033c1c282b70b9e0a3c278860f0efe1e043bd867f05d2102c0fb8a0d052a1aa41728aef0cd6104424a84b8849b011401f85210a4a2c4457b846d049a1a7c039424d81fe21a41c28185007e144c26184d50cd219bc3bd86110656156c00e8345061614c41b58afc808b00fc14b829904a2093412a8a4715622c542908b11090603fc434838501fa22bc01f851309a20114433867f081a104c3bf8b07056e157c2788c30890703fc43480fd115e0aec15f8005000e28348c08aee88c306141c2868888570e14373860e884f0dfc31b865d06550ffe07c80fb12b2024c4ea43e781f203ec05984c3055a133c33584d10576172c40a803f01fe1584285850907fe0f9c002800b10e10ffe07c80fb11e2024c4b943dd87ba0ffa205c00500890ffe26882bb0b9603fc43480fd115e00fc2b0850b141a00141f3cba71746185c5cf43dd89aa0afc2e183c589c615b215bc0b3056e2c4a19ec0b301f203ec59e42b781f203ec4834295816603e407d8abb131e0254488429181f203f403e426d87d20eaa127c361064509260c2855a843b06141c286e883e7185c2d041d589860ab426984e3099d053e1928320811703fc07c808a82670f4c36e40cb819617642eb89da819726a44d0403f807e02ce07c80fb01662eb2045c151006100fe26882bb01fe03e407780fb056a132c07e803f0116032c04f8099110a20e409988dd0c8606141c2814f03aa14c40f9866b0be209b421a862311c21efc3e187bb08c20924101877b0c6a180c5c484130ae213c42e788de83e7075407d808b0196027c07c80990266237405080fb01fe03e441c87cf09a20aec26d84e509ce138c2a7854d0b96233c01b88d511be008c5fc8be517de2f7427984f50b3218c20eac0f901f6022c065809f013204cc46e80fd110a130c15681d50b9a16bc26e85b1010223644688069182230342ac8c0883ab07542b8814f01f6022c065809f01fe03e404c8839026623741c281850c8603f444287cf007e03bc15a84cb0cd617c4136843519ae337c470855908c209243018ccf0f6e1ee427084df0e9e0ba46348cad080e104410081f7155907560a780fb0116032c04f80ff01f2026441c813311ba0e140c2864301fa221401f84d105760ad426585d103aa23842f7866b08c2092466b8cdf04da15640f98ccf082613742ce88de83e703e407e80fb110a1344077863506de1eec0fb82050c42234446f859303e5075626582b50ba2130c15681bf8bde134a0a7c08b0196027c07d80f90132130c1568483090e2364335814f01f6022c0658099013e03e424288d5090e153433540cb811603e407d80cb11a6025c0b8c7d90299053e2d785cc8197132c15a80cb086a053c2f840cb82e203fc07d808b012a20f40998929070a061407c814f0cd618f40658489052200fc07788890bda118466b8cdf0ab2333c0df888f040a104c1b7874f0bfe1e742e041bf81fe03ec41e8ba7000e001448f850f11cd05c607f80fb0116025441e813312520e140c280f9029e19ac31e80cb09120a4401f84d1057603bc15a84cb0a62188c3e187c50ef62e2427885f1086a2224230874f0826223c2e785710f7e080c3e280ef01f61184301874f049e10344868585124504ce26a82bf0265053e07d808b012a135415f814f03aa24a20a7c0fb01160254148803f09a2130c15d80f9055a03f40b8814f037e223c1728269122202040328c1b0c4e0ada0dfc0ff01f6025441e88fd003e03ec26880ff01f2135426d84e50a9a00dc5f784f305fe247a0a7c08b012a03ec0b888fd019603fc41e84890522130c15a84cb055a17340df8593111e104c0a78461125a17442b883e70b5e16c43c989251222440c035820882e3)) (q (ReplayFast.packedGroup 6 0xd64162832f087e0c8227ec1ad09fa1632375c12114a918e60e486388dd3006c1128c028dcf14e42f14639844a18e2370c2250f5d0a3e2168c86847b0ab426582b5047a0a3a36eca7f0b191b6e00b8b288daf004406286c30cb11b460e080808c83004406286410cb1104e8a590b108251b362dc87488d871a14038466da21604640f946258c4a035c33687c68d73170c2c646a98746109418e46a18bd21a7e14085cc8d3b11f419c468f8b1e1624346c21316a51a2617782ec8cf717cc0d6858e8cef088c0e490b883b307240ec466f802e4544857466b824619aa110c2fb0441150e2a188748cd7071455a435786c60d5c16242b7858e12d426c850722560adc16a4669a24e1e5a32ec4510641091e23682468ca3005c25a4649858e435a0d1c2250345190632880a88743088c857426985aa09a41d0463982b6445a319c1cd03e5169e16385a68c4f09fc074455386861e64376431187aa0b240a684d9171a44ac2a98311074512e633784b88c3f08940a24143802e050a09dc13b0341187600d85ec8c230bc42924607859229a4292460585922ada253c4a701d10da6091836915b5180e1d88bda8bff1a3c3dc45fd85921362094c1290d861e022fcc3b1174917de1ec87948b672e3428385b28b830b2426c82c90b8117b6164814c8bb7114419145d998ca04122ebc2f30ae91706009914e8b7b0bc438586ff0b670b7c5a18bc68b6319dc01644fd8b7213f2259c149096516be7a88223200516b61c885668b4f004c0a6459987a61e522c2c0d10aa5050e11181428b0700440a645778396070a2baca83175d0abe09382ae8a9f0bcc2a7456f839a303a2a3c7430a8e0b422a4c2f3076215222b5c2f305bd158625d84c706c9156e09181271a9d154e1ea82e28a9f0b24570454b99c60282144c28901d10f3e1e789848a930b4c3bc85248a8f146427d452587aa0b82291c49914e1148602084fa8a170b1c285451f858e2d22287c323063e125c23984568a1b052400b8c928a1746a40504509823e0412280cbdb05e62fb227ac2f315d1133e66582d4896b0b1c0a644b3802e088c87d44b1a2620b72244c4cd07f9121e13d824289070d641f28c2488c3179412e840488bb049c3b2445b864630a45b5442b8446441a213c1e3034d104e0ad87b0881f08a4857440b84f608fa203c3d304890ffe238847906410f7609183dc87cf10742ae43dd83a2044435e86d0873f06bc4f8437f84f20c7a1b7c3e307760e9a1a6c2e3067b0cec3c5832286572a0c169430f85a61de4170430985e202ca183c44b168a0b9e5b6832285cb048c1638b050e1e053435a813902050ade18783a0855f04142bb84fc853b43f408241b183621c3a14cc2c7055d0a5e1ea8794852b0bc45a4428f88ae00fa13cc325153109ae1d8824484d310940a7424d87620e7c3938725219e437c16a8b4305c509260ad8a62848f03dc2134245859a1c0a110c2c71195087e321842a843b03dc10e4205802a2ff20ffc01310c107f6078897c83ab005c3d3418981ee06220dfc2c70ca905ee12a86d680830614020408782f6021a0d8c2c9000505fe31f86cc807b0b2401e4131870a0922097c131057204ba0bcc49716a105c600c8b5c81df11bc35c4073850201ca03cc28500f1032e20e8c3081930e645a540c785022f1205dc59909f902ce1d889bf07a61d6a050c2fb05a501061c28041125e092204fc45d0976116a04ec2ab0295026e1ec82e0813307940d3409788ea101204ac1970a020e2a043c537171101ce2f3849b09a500fe059803f00e6026404f80a101f203ec3e7814c80e700fc0598073012a025c07c817080e700fc05980f901f6234c3e9809d0299011633d8042807f03ec01f8927016603e446d809b0faa453c07d803f0faa136201fc0b3008a00fc5c0821f00e500fe07f80f901660114049884f007e130c07d82ad02fe05e40c288cd130e0ffc29080870a9206fa043c0ff01f202cc0228093109e06141ff803f01f605fc46685231372148444d833d048e144c06586b90f6e1a8405d407381f202cc0228093048e205407780fb056a132c03984ad0962101c2068413082227344e382b7136209a4135866b05d207fc2e985db0b021012039c0f9016601140498815007e144c07d807303ee08140fe8997056e2634172866b010e0cf444d85ed0bb61ae43db87ad0f76031c24689cd0b5a0f9c18383fe818f03fc07c80b3008a024c42780ef0e9e0e1431083ff0b260f9a043c2b50996160c2f8840480e703fc07c80b3008a024c4278247102a00fc28984d101de03ec26a863305d242f4152877b0f72459c11089b100e606c404380c706de226c236893d0a3e0ffc18484f108c1031e0598045012603e44b989b101fe213c123803f0a26135415f84ab018e156c1ff850d0ada032419e86050196151c2a489c31379032607c80b3008a024c01f80fb0a422d0446640c7803a03e405980450126130c26a8531069a26f4173836c810f03bc0228247217a01cc07f80f90166024c147884e80e703fc07c80b3008a024c4278247007e144c07d837f070a24f41ff851f0aea0cf2022c0b3007e03fc07c80ef01f60afc07e89a1115e21a40228073010e031c15b86410826093461381d50cd609e41228b11019213c414a838b15f90a5607780b301f2268407f886901fa22bc06382b70c82) (ReplayFast.packedGroup 6 0x2943208a010432086c0d481ab035a0704286810519261b5c0368201026e0f2c1e886cf0052091c86b4317858e2eb400b82910c621a0c33a864d2212031403d84251066190410c81a9035606b40e08105192601b409b80050051071616386990299022e5db82c7038a03e407d83171752022c8658c01002e02c45d64317858e2e4c0e2870b062e0d1600982c7063e0d145e4815f21950d1619d84db17860d6c5fb8bb8862f1c64009891f1776154c1a283168aa703e407d84250161071610c81c50aa50d161a1834512422ee22a9cbad04522f42052c0c5014a19522a8c03f098603e407d84cb015e115a148c07b175508f607c80fb047a02c20e2c0f901f602ba0e1c44d127905a6089913b05c103fe16481c5021d01ee2da8bb5038603fc07c8551160600fc10c80fd052201ec1e381c102d1070e07f80f901f615440588c0701fa242c03e83c717762eb45df842f107105a65dc8bb3177605a42a98ba882d30d0c0ac91550da21b12095c9f5144e009c4bc40ff8aa2250c07c80fd00f6070403e83c712560afc1568663160605a426884c306420c8c19d871306b60fd41d483ad163a04ac30684db124e173c07f8c571596314207fc0ff01f21e5c0e1885313ce25ac00f8be48f2f04840928c468e27154407c832301fa01f433184c309aa0bac1b646638aa200fc07f80f901f60ad415f82ad006200cc1b0816b160602c45ff455181fe03e415f82ad12862c0c2a8890d12862c0c2a886630736242c225844d055a0ad411f81ab0382248c425894b0e262e2c5ec884317c51c4e331894310961544225844d055a0ad411f81ab038205643cb86bb21921c4a425c94b1286198c58185510736242c225844d055a0ad411f81ab0382248c6008bdd183e31a411482c91096454436d484b81fe03e44a8884b004e2aca4a8c0231565252e07c80fd1845248e60b8be5195a08a44a8471388960e6c60586db17a1198e07c80fd184603e407e894b128624ac4a18b03176603f426884c301f2109403e83f50cc62fac1d187272162044c0ad84e517e9198e3318bbe8aa3250c26180f901f6132c2a88455233a114a331c6630f2d15462a88bba8aa703fc07c8031124600ca2a8c9431606154c15f82ad0e2605ac2a88c208e2703e407f80308aa7242c07c89431606109407e8ba90e26315c61185528e27242c0ac87131771256e8ab89598f2e03548aa4713980210941a183170da21c4a4a8cc57124b24948aa494b838201ea11ec44d08a208f24a1cbb50b6b250c2da890b17711bd616486f4921b00cc4868030928716d44a180f901fa01ec14883a50382300416480fb00c206b43ac494383360ad4156803f047224f607c80fb016124de09090da89eb0ec427a45b5833616d42768b188b6b134426180f901fa0a4403d85b507e908f611e80f901f60ad4156823b015d08f6261823c925703e407e892a925b05648ae406581f203f403288a7112a01ac45b406580ca2b04033899080cb01a403289ae924f249c4828c7c9257079403d49298b762d1a493c90519120be45c84925a1661e5a491c15115b11b4607c80fd219e42c41718113078e1b42490c4e51791247e26182b509960ab411f8459007d245e1a182de92230674089490f856a0afc0a54833976a2eac5d682230c811c2600588328b9f134415d85cf01fe03e45c58b9917462e842dd870891f3315c5c788f917b924361b0816a920f338c1674905972a2e641798c9c91f30d2c17988f891fb1354261836d09a20c0407f80f9194a2e7c5fa82f3130223e442f8027109923e607f80f921ed16fe8e285be861f0bc418748f787560ea420a849f07f923c61df858c91cf065402648df850a01fc07348db80fe03a246ac1a514b112de1c38331066611f429444af85b20bf2150c2d906a10a4e25b82a1052612bc2998b891516188a131c2630295234e1c98330883306440a5405d834a0ea402e80b48417082c20c48cf85922afa243c207090d2336166914e8efb2e7485890cf07a6072c3be89be919725fc00b89888aef0f4c2bb44198832320204cc121159e041202bcb4f07da079404c80570101224e0ed8893034d22be2708b74913706ac61b81a891270774108807a894f00c42538034911f0e642b6488983c60472438c283031a090a434c58f0b12108410985ca852b0b1c14a42e785ce0c82238c471082a125c1624395872a149a2e4c5c9084601fc03e828503d5219e1d88bf08e5f0ec4397486186ba176a427c2c70f39210e1798121038510ae165842a8aa700542a9483d8592453a41cc2cd233d087e07b821e843b190c10e48158592266a0fec63d03f905ee31f817a810f0ddc04345fb8c7e17ea3ecc219018602da3eac1590026076212cc25904711f4e30485e88f9f25a432980a08f8f0cec18d47b985e6181a397c72f0dfe09a23d7c1cb0f2d1e9e36085b385e216ca3d1c3d304d51d761d8875c8f3f0aac11c479d8392452c0a6910121621e6e09e81128a1306b428447998c1214b23c9c4e109d64272372c3d30dc9170e2e185888cf743fc08b867b03411e0608f811c8cf719ec2f04667802e199a3bcc3d5085a0d048a0475b803212d20abc34102ad177630b85dc8e93128426047418c12309c2f58b750e7b0aac30946a38c2e1a8a392c28d0b991a8630486a1184d1c5e304858e8e070b1c8a746ed86a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044428ef11dba3c1c78685d91dd11cd638b81bb04ae18242c4852909fe1e6410981c30ac61d0439a87d28e830e443a08238910b10042108069910e01ac0348897112a22143db889c910f221c44c848f00ce227c45388a9115618f41ba85ce9133264c4c889990f6f122c1ba863f0b9d1cd62d185cb097a1a8224ac6090a52162438b8213037a125420087350fa6309c14081c30aca168c2e54735892a1e643048529072210042398719838a111c19844958e2e06ec0de87190e2e06ec0de87990c1214a41c885890426144c2b885d30e6a11cc0e285c70846105c2e280c70bd61d043cf853109ce158c2a280c11216070c132827f02ee1254398c46908ce255224ac115076905de548889916c627145b28a2b118229440bb8253092a080448241158e621ce43dd87b70c02274408a8b768f3f1e7c2b6474188e615062288330818f182429480c70a821d0239ac717037a1824294858904261f4c61382810386158c2d185cc8e331e6430485290722162438b8213097a1c643e9862f0c5615940e14719897a1e6430485290722162438b82130892126c2f584ff0b961e7c1e2471181a235840918d488457126421e83530389032e38c91570e2244240a4873480e7069c1d583a700e6137406541b983c6036444981b9035608c40e1876102ca065401841b9817a08ac05741b5836a06e40e1476d837606a457183bf163a01843b6847714e5248e225831a92430444456cacd02090a2601982890069227e456806b113d247e25e84c5153d243e48989490b36253a44cc0f101ea2262315c6290c56172c15c856c921b09d41a8490b832e04b2483c177000a28ea068cd371efe04947b0409b81a2026a482c63d13691606245848d14510f9e2c083e6842f108c10b85ca84ef09dc139826f13ed23f67b08f6905e23d8a46dc8b111b51c2647e870910d923f60048005116923e673d81211a19239e71981491bb5237e2f28bd287ef12fc26683f68b6f10740658a7f034d01ce0d585b709c601ca446c499093a00e2438c2f10135212e0db87528edb0e9405580608ebf2b743af44d188962c721cbc5e509a10e261c483970065198e17886630ed9210e1aa831e907306ec0d3483383761e460d481a70432070449246878d0e1e423cbc2f1137d1e361c9852a8227074408942a58036005c6e2409f893a0a9422b809f005e11cc18f42a5893a29b2125c17d04960a9215ac25705691dbe24c838703891d860b2811c8e27113415f46ed834a261236bc1cb12d11b46018850d00711b3e36782f113bd1b3e3b08f548bb3048c0e585d88d330bec33ec1cb1251198e1e38a1305a519361a08abd15f519065c6850705be2d0c168460d85e21832312cf8d035e4182306c2fb1ad117c61dd81c48b4b10ec4af44d595ba15f2238c3bf14d50f2e22583a880af0f2c076805681d30a340744411891a16920ebc1f50216075a1b5c0f508d219f2094c381001213dc0944351892a009c29c8624810f021c013827509a90a9e1bb89f2850f0ddc29b808722be0d4206bc2330be20a1c0d5408984e2124c06b4007800e07dc208808882df0a9c159816e854712641b5429f97e624bc238425594f20a7c1518044819f095406745cf81e611bc55580ee88c703cc231874e86030c041b18c2486f303c41bc80210953124c5ad408f842e108c04740e9895203a22dac479071e07122d2c59b0c410a8624582a08adf16943c640b9891e01ac05c4471870a11c22a9cdd90aa30524712454384ae09f40e1452f824e150c3a5452385922b244df450d871a239a26bc56f141d135688980d689a30e942c744cb9dce3bb41e98ee8861b088c1128f5e83630b2c8a590cf03620c3416f40ff824203fa020c15902b60102261c8df01d5121e2438e0f04463742243c229044a36fa238c1850085116e22791a700ba1c32216c05500fd0fe624c8c2487a3036403e43cb80ae0fb407d80ad07550d6e058825b04750d5e00d8dee868b127425183aa8227044c5af8070866f0e9c29183aa862f10541fa4307885a2d5a167c2f1059d0b9e12b81c2805300a443842c58052116a15fc02905cd0aee0148470856b00a424342ad80521bb2148c02906ad091e0148306848700a45b6402580520092117c029045d08f601484d6843700a48c841c580520b120e1c029048504de293852d03260cda07ed1a7046e070416040fb83ca06aa07cc0df14c102960f2808280f7223448a406589d20fe2014c06509be0aec27682bf09d204dc0e282ad00f607c40d380f901f64674014890f09ca132c26a83390ada06ec5be406589aa134410d82ff00f6130c052813703860fdc01480f901f607140588c01233a15445db82c7064a0a4407e890500ca069403083ad120d086e27082ad026e071415f8029014a03e407d80b10632136c610816f233a2edc0e185510432300426882c709aa0c0447e88f902b6432a0e2c0a5047a04de09b84b5176d04de00b8bac814b00a426a84cb0661022e0ac90e90edd01b6166814c805300a45db403f8cde056c318821914a500a604581c50cba2eb414882bb056a0afc156801700522ea460c8c21168a2ee419d852f140100a632e803f00522ec201fc2c70cba2eb4616870b007e08641a24029858e2eb400b82910c621a0c33a864d221203145c0830b00f60aec15a82bf055a109422583171066) (ReplayFast.packedGroup 6 0x287c1328a2c809303c407b8848808b02741b88045000a136c01386090e2e162410985c309c20094278852700d2144c2b885d30bd6007c055827701ea160409680490c7e04542cd88e513f602044fe411583fa28c207aca211472285c5158a3714660a4c24880e988120ad204ec00509b6182429385c304de0cc2024ca450b36280a022c00509b6182429385c304de0b9c3504027800a18242938645074e06f2012c6ed130a09ec0f5401f84fa0092002c6090a4e1c5c034825f0b12084c28985710ba6007c2e582170d1a21a426684bd0802075c11a823d022a0e2c5cd85db073a009c0029177026214c404e85cc8017063c09a4005873a001402280f5001603a4024821d0402122c1ba82b504e22202100c94504022d62138c0f509160ad44b08aa908d2008c12a421d92a62dc4100c6c90bfe03ba024c87b129a2d9c5b08b4d070618fc02440e9801613dc69986511ac101161388383008a222c46188c5118222f432180498916173a022c38301ee011446488c7043a22fa022c0090706060407b864309ee0e046bf8d751a6635843bf83af0cfe1a6c3a7804305fa10a41a49134800b0e740028271116a22ec45b88b9116603dc14d4027832201240e1828d0071001607a839d004e0a8400284e70e49009e07a839d0542001414680e917aa07ac46d4005800a2cc44368b2f164a2ccc53d89ad0c8611bc013400588d200144398b37167e2c9c53e89b30c7e009e13a806706f10016321800510be21ac426837704ea009c43780f50916019c5ad4005830608040028981070a0112150c83f127224c449a893b12660a6e1c2821d891602e2098c2a10262214c50d8a1714322854237821c82630a9c14d83830c7e033c2e787b50ef604c4519848b14450a9e42b88550f6e2172150c8eb11d220ec47688ef11e6122c1ba80f705690a6e5178a37144e28f4234821d89160872138c835105a20c441787b7106d08f6304801f0e2e162410985cb0a4e08f42f78319071508f60eb86090b121c5c109801f0b9612f4140854d0b9902ae055839c83af18242f587d30b121c5c109801f0b961334262852700d2075c155854106a106161d3845482530614094412d847a28ac4fe896f00d604b211ec1fd0c421efc3e282030d2e034c51b8a0312f204ac513806b011107f651c8a45145228fc47a84030c7e0ddc2e7412d946225bc4f5890d143d007e30485890a4e1714096801f03af1c5c0c3d17500d104b6196832f038a111c31487d2803f18242c4801f0b4617aa05cc4030569007e05c801f00d2063c0c386090b1217142c985270a2615c42e985a309d216ac2d487d3025a0bfc22080ab0ede0244198837103ae2d8c59d8b770e6210240fe41d781e205fc4778935128224544a489531206255c0fa8409092609c429b85fa8173007c30485890b8a149c28985d30b4613a42d487d3025a0bfc22080ad01561dbc19889cf137623644e989af13a227141b886430922020620485ce803f18242c48527078e0bfc2d180690c12162453580910322063c0c381750b8a164c29385130ae2174c3e981bd0882112405581c50ede08f41b885ab03ae100c040801f01720a6c13984110f7e1f0c101867301a626dc4c589c110a2008c29c82a0803f100c078848f00d60ad45638a0315a62994572886515d60b6429c801f09ee0a9a040c40301020a6c078848f056a2b4c532890d15d50a6e44c88d08103020405c82730822123420187bf0f82080c33283df01a626dc16c89c081a7119c30040b993c205fc4714081880603c42478271056a034c040910308d202e414d863483af0edc24783c500d609c406986a70d2e197c3e284111462075c54b43c5922605fc56b43b791ae05fc4e542b58c7e119c15a42ff8c1216241d382ff0b461f4a1cac2ab06a10e2e26284cd066104b6096838f07290d460dd825885ff11cc22a82e7897e0cc215ac63704061802137c4bb08e61a82132c06b010d074e0fa810b04de074a11ac28b004904a60fa810b025106f630485eb0fa611cc24e80ad08a905de2398497038904b621082fe822b06ec38b40c78fa6309c31782e680d31824294858909fe1c5c0dd8799018e1f4c23980690c1214a41c881c50b121c5c10985cb0892138c2f582570f3d02064a3896511c2242448d827306a101a638b81bb00d101ee1668af480d318242c484170842108c2008799018e1f4c23987170bd6095c04085290722084c0d685130ae2174c02c8331037a114418c80630f3e13945b485310ac6139c2a282b5038601a4132807b025a05dc3988115076e19440bf86cf167506f62e284170f3211cc212821907360b34304852907220cc422883190f3e13942b184e70a8a070c2e4827f007236940d086d50db243fc858912b0746132c0de80170cb106f672e87af1da1031e3cc86090a520e442c48717042606f423980c6837b1e6430485290722084c61382570502070c2b28563037a168c35041bd897a18aa063c49b038a171c2e280c10c5a158c0de81c281831cf42b640818c1214a42c484ff010217bc2f585a3018d020630485890a5213fc3cc83910e2e095c0dd80810846085c2d183c50fa60aac23981c5089208e2040c495078e0e9c38b81bb04ae18242c4852909fe1e641c88213035a144c2e9873505560a0411a827f0ada0f141c587d309ce172c060827b078e)) (q (ReplayFast.packedGroup 6 0x38e5f0824f06c211cc5e5803901c6115a107c2cd059640ba104c3ff08360712101c3450c4d07f609181fc840318ec88482fb024e0abc3b241fd858e1d543879109228e24820fdc123125907e6564874683ef0b1c8934059846e1c342288059016906de0db8c3480bb06ac02e81a882270314089407187aa01c209dc2c70d6a1a54001813b020d07ae2be826703f216fa0b7c27d02de08e20eec39302ed019626684bf00ca0fda0ebc753034e076c0e141d3868200f20dec84b038606cc0ee81a6831b30a4190832f0389061e1af81c4830b04945574183802e370a0c0c2b3079d05fe0c6856882f700043874175859a1c3a05cc1c9017104c600d861e80d704c40358e8a826305640af8fd0825b10dc0e2412b835e045207cc58b0b1e107453f40bb85f2049432780ba819f03e4067412985e20b3c50e82e0822b049c08240f9897e0c0207bc1fb049503d625f80f881e70b1c2a5400b841e002a077c91f01a503a613d88d481cb097446f40d388e61dba067c41b0b69031e23a846080ff078c03f40b9839a3f52055c3f70575027600b801b1e61022620b81c4810f0e4c52f40818446432a03ac3990f1901ae0ad8ea880d3072c0e68eea8093056c76140458332223a021c3610bb5009e0928fae804b0acc0b5401f82923772002c069000a1c5c003c19322e900163048717000a170c26d80070bde17ac30982ab030d0076250869e800f001426d86090b86009c00380098fa612843504007804e18242c48717042601a412f8527000a171c2e18049008a007c04e84e109b6009428184df0a0a001c27885130ae2174c0bb84970bce02ac1b883f507fa0e6c535806300120074067806b08d2010c03a8081076a1cec39b8ae70ef602e44408aa9120e2322040c40d081222ea021c037008501ae5998b6715ae21f40948a94808703cc2b884690086060c040877f0e720ed42048a8101d221da021c9dd167e22045548b7f04ea0084204863d09510076031851308de03bc3d687b30f6a440c36f86610ef6007405c8043076a12b4204887314fa08244d94043969a272456a806b10f50076031851300ea09fc0e181750abe09640cd801d1526074c56a401d876a103420488b88013018c2b8808700ea09fc07281c3003a05d4021894512c2258c49c8845129a224424884090012119c12a40438abe1dd43bf87770f7619fc101804301a60224067404390821c24021408992ca246c13984910a66188a043c571006e022404380cf108e25840748908810f180406984ab129a24fc480808711ad02263d687b522061dec04480b98306157a044c94512322374422806b80420222013c6090b121c5c10980690a4e00142e18049003e027427084db004a13c428985710ba601ac05c8371097e0cb435085e70156009c063890f01a61ed43bd8185045e05d42af89631232166c4a940c78c12149c00285c3009201a404e84db01720cb425f86a100d6144c2b880f4804f18242938589000a171c2e18049008a01a404e84db004e00dc27084df0a2615c406340f582fe02440c240c782f6394c6fd8e2b1b3605841a588fe8173182429380b9000a170c02485890b8e1c6205cc6090a4e162400285c70b8601240e287d30c5e0cc430485270b1200142e385c30092011438b806904be176c0dd8238813b0e4c617406b8e2e18242c4821300d2007c00285c309c2136c01285030a4e171c02480450a0a001c28980cf00d60714240809c80d7144c30485270b1200142e385c30092011438b80690a0a001c281821309c2136c012801f019e137c2788371097e0cb435080270bce00dc05c8b7115522b944ee8b7f00d6166c48640b98306031c2af877f0d3602e4074c53700460a7c74781211d09033e5958ad3151a21e40948b58813b001430485890a06149c2e385c300920114282800709e2027459f888116e22d9c554840906ea00240c08023095e1a04021409d8c121c5c2c48213000a170c27084db004a140c26f85270b8e01240228505000e13c4289809d018f21dc43f886510c60b6408585371fb102760c180810efe1a6c3ba872106ee027405cca95153a2a042018009095d02761bb853700460d3c185833081030ddc2af404989b609ba022c3870ede086c3e940078c12162400285c70b8613c4293871700d2097c10985130ae2174c02284df09b61384281802504de02042f587d3003e02ac0bb849706e20e4c1fe8063009201d413f81c302ea001c04e8a2f148a286c50188f3114618f420481f7144e12441b5409d81a6033c47640078f661ed4345877b0abe28644508859000e27fa040c4f10a26174c322823509421e240e283fd14d60dc41c98063073a012602484ab01021ddc1018601144e124c4bc40818102124c42a860f144502064ba86b712cd012602488eb142a21545118a1f144e11bc204821e809302040248a3d13ea021c4bc408192de27ac0438a2c8093012406982b50f5a1024881896b13ce08244294045800a18242c485030c12162400285c70b86149c03487170426136c1378045065a176c0e28447018e0e5461340458c121c5c2c48213000a170c27084db004a13c429380690a2615c42e98027013a0dc41c98045046a01240408a2112e2285c5158a37092603a2040c0810916123c4b64081810202e45138a3d143627d409582d9050d02064fe896f13d6) (ReplayFast.packedGroup 6 0x3d1c81580c105560acc1148617047e205a0f7c18d05920b1c138815b1f8e09cc0538531004201bc2708bd7063d06361518272814f09cc1388531058e029c29a8539103e08b413880a704e60b1c16682c920460a1c0ad902d1f8e185c275902a814f09cc05381ef01cb09c416382c902be3a7a053c27304e214c401082c700020b34164818d17ce210c18f832118fe408c096835f084a1134143840109823d1c816881d105208a41be85e3102e1ea43d580e50cf2455c03780a9014e199c411848f08da0944371418d84e609c401082c705922f9c0ad818c81cb008440e82c7059203948138515105509ce16382cb04e209cc0ad8fc884e30b2c16382c904e20abc8104271858e0b241389029054700845f381ef84e20b1c0f7427180420b1c16484e517c23a7c0ac8270850f00845a2427385960b1c16484ed204100861398387055a008416382cb059a40bc1649021050e0eac27282a2855f139481a42ad80420ab2143c021055a0a1c1d3827305960b1c01082c920420d8c143838708f217c2139c273050f0084143421384de172c1588213179d09be2c6826f0b1109ce0108273055b01bc199427385960b1c01082c920420bb41c78a07066108d630b880280430b1c1398259004208d426f82ed22da0e9a14fc4ed09ca05b2149c8230a662082145c28b044608a4807428b9e7608947ab426f84c210d211ac319046700841d58258845b0d740f7c4ed00d5008612b82c709ca011c12c83e907d61d246d38e1d0042386a0eec617046903a629980e8821f14543f4401f803e38fa045c08b021d06362758fc682ff137c2b440e98a6e200a010c3e507c2018c17584ed0b220b1c191831f03ba0a240b68b6f00d61fd43e588030fae185c0108ea881171aec86486da808f09bc276826f09ca011a032c1490115011e023806504de137c16682cb04ce00dc83e907900de41dc0c6907b20ea2f7c2b38b1e80cb13a41374047806e0b3416582671fba09bc02383f3006e0192023c26f09ca011c26f82cd0596099c01b907920fa01bc83b818d20f641d45ef85590b7605fa023c2cd0596099c01b826f09ca056c83c403784de139414d8036804703143ee87c900461f5a01bc26f09be09bc01b83e507d217340c682a90ade0aac145403780de063413783e507d200741d2844f084a0f840e283eb04ce0f1c14985eb16d217ac16582c7206a40dc7a490391de6011c01b80e909da0b1c1658ef320723f240e8829f049207ba074c2cb058e084c103822c806f0b1c1658ef3207240dc2f5859d006e03a4116c4ed1f920744404880b0ae6201a023c2cb058e08cc2768ff903aa3f2201bc2c705963bcc2f58219055a069c11681c103e2070c3488ea1052205940238036855b0b1c1658ef320723fe40f681cd053f202c403857910090a4e037818d04de174415982b109be063413783e907c21674145c06f04ce15a416582c7206240d481b9039163e40ca133c26f031a01bc272828b04ce0f941f4844b003b260c00e891c84cf09bc16682c704ce13a48224267859a09bc27282c7208201bc81f818d0b26099c1498be709be40f45ef85590b5a2092149c2cd058e3a8c1338593059a09bc27282c7208201bc81f818d09da137c7e5903d17be05842ac817f8ffe05fc4124267859a0b1c0c6904304ce09ba145c26f087a139414585e90bde13a400e428b84de10f423e82eb063509be13a82c90596091c137427782b608d212fc4e504ed06360c682cb058e384a0c6c4d104b105de144804d14be0aac504411383a22492037c25f04ae01bc0c6817702261f4c24b822b04cb08f418f4177831a01bc12f84a1047a2d1412b84e904be095c03784a1047a0b1c16684e520822f9c751815f05263d2c5f485cd003a0a2c0d587ef04463fea089c25f04ae01bc14982c7059a0f1c132823d065a05dc1f783e507e21a94276811284cb01bc12b825f031a13a416382cd168a13948208be71d46057c821904504ca139427885bb0aba1ffc146c4ed02d9063612f825700de0a4c15683e5047a0634146831e85270a4c14f42ad84ae01bc175850e853f0ab418f4293865e0cb40bb82c4851b0d4c096420fa006185c7ff417984821fba037c3c704ae0b1c165820f07d63bcc1f49039052605e481b82c70596137c81885bb00de074414f417984ae0b1c10783e907ca0fac14684e5000a05e4350428d858e083c14982cb04ae0fa481c83eb1de60f1c14688390376070403785b911e10a9e26f9030854312e4194429b8872257a149c2c70596095c149903709be40c414d829f89da3f2214dc2c70596095c10783e920720fac77983c707ba3dea149c2c7041e0efc163820f010a00143b6828d858e0b2c12b820f07d63bcc1f490391ff2073481d84ed09ca07bc3a490350c2e2032143c2cb059a38ba13bc3e9003909d616482cd1c4109ce1648e1084e3139c7e3426f858e4082037c06f0d0e167a133c5bb04cb137c81e425f84ae0f8412cc2c7059a385212bc2c9058e384212ad14712b508760a4873e81a31c44068821d024e3f3209cd15d0eaa04e4356424b8356095c0d3412d888604b211ec32f065a071211cc5af0452089479c423583a21ec435e85a082273bd475190451e963f2c47d8112845f004c00b8e6a843f156c082421d8242034210dc1210209085e16a84cf0df206b486487510351))) (q (q (ReplayFast.packedGroup 6 0xbfe0e6820885fb073406242df86560b7c1d68705075244543d042e995660b9e5338b5685b70b2c3de425984b205ba16cc1c10411026e179809a807b2e3401e42d38e3a08aa0a9c153150d0b3e1a08306842f052410b412b82560b3635a816e8597433c11542c982920b1e591816e858b0d042c242c382b6006c15dc225052504e610d86be8003000409c42b580021d7a10ec001043907ee00081fa8567000459042af80021e0a156c0010e5102060008080854f000454742a380020cd2150c00115f10a7e000875885270004865403f800200fa146c0011195076600081d8850f00043ea4285800219b213fc0010cdd09f6000841284eb00043354273800212ca138c0010dc1099e000858284bb0004615425980022e4a12bc0010e45071e00081c680a70004029425380021cfa128c0010c61092600086548483000432c423580021d52119c001218508b600084d8845700048a5421b8002453a001c0010005085e000851081470004051420980024402103c00122310536000814c83ff00040918a4a83f30f4c3be8727154507d600086e883df000449b41dd80020f4c55041cf844a067e00091068197052400d832701960c5410b4193839603a20c6c12302890626178817f80021c3c3aa851f0d6a18ec1d684fd020903e60d481a701f208642f985de82fb2e340bcc3d30e8d05be000870e82db0f4c17c8b7b0ec5057e0e08145800229520a0c0010dd502ce17980b2826f0004090914b0eaa42c4884811182222b3410d40f180021e72075c2f305a503a60008aa681cf000426a40e58002067a066c00103f1031e0e08838818b000456f40a78142194c59a4095800226aa049c0012215022e0af8001161502261908c290d3901f6179852280e7125c044406f884a0894897406786b602da028c00122b9011e45285fc806f130c03e402b85f2307459a4029805208941118f5a8053406c1148f3c80471f4c25286a0804319a4000c2c9058e0b2c01080a7004609648108051028e139427684e909be019c81a8fc9207240c40158ff9006e0e9c1d585b7000240ec5088f490492011c29e853b00de1e64295852d206e031c30585bb03561ffc1038028808f0b2c1638023059240842768fc909be40c40538773228e2b6c7bd400184b20b1c1658023059240842768fc900563fe401b83ab084a13a481c84e5206a019c05380010c2e1a8c29d82190ee606ac8a390e2806f0b2c163802305924084274903909da3f24272903504b2029c1e3804707d640ec0ee8ef28057029c00082c700460b2c01b82c3059240840e5802a806f0b1c01182cb04b2088c1128f49207600dc508406f84b20b1c01182cb05924084274903909ca40d430b903b006e0cec03384df206601bc5b982ec80df09641638023059640e430b903b006e1854028814701ca0a4c1f385951049019e163802305960b2481084df2062139481a8051028e00842ab85590a5640ca028c2cb058e008c7bd82cb058e008c1649021014e13b47e48369054d00ae27490388047008c13a802117ce13b4011802b00a20d64272816d09d20b1c16690472082029c82284c104690146010831e8057008418f83590676019c010865d04ce0b3416384e50046029c8208ea31e9601bc01580c301d607fc13f828504462812015c2c7059a3d2c7518c85190641040538021000201cc06680510432051436286750ed600ac29e838501161fdc3fc8403045a1fca045c16d0eae05ba028c2c7059a3a8c7a58073019a018c64280a70042000416480511022204c407814508061b141ed86750cca06240154051858e0b347a580a70446024c7fd875700fa06a40b680510fa101ce16382cd1d46029c3eb81ff02da0864111872d1ff501be16382cd1e963a8c6428c83014e0084165800101ce3bd40628ac30fb61f843ef86750096119420186c50ee2050429e853f06fa146424682a080cf1394276816d0046008418f835306b2029c10487f1064208ac20e87ff058e0b3426f903d014e13cc27c87fd012a1f8a011c02104ae2f9c5a2825709ca008c14681ef0b0e0084579806f0352069c12e840a80470084579825100de029c1288257059a13940108af303de2004011835306b20bac3fc87f308d618fc1d580ed025a1f5c27482090802107420f80f1091e13043f887ff0f9a019c401406f814e0b1c11c81788047029c128880103de008412b8af3058e13943fa806f00e60fa41f283eb074a2dbc26080e90ff6200c3fe82330baa0c1475780231ea101ce0378021014e0944400825715e613940398443063501ce2768021014e1fcc3fa837308d618fc16582c701d21ff409b87e50a36094c64690531e9a3a9c1948fcf0e3e08a4492808b0fde07040fa817d048201cc17481cf20a103a601080a70fe60b1c28a90531e9a413c0748229031a1fba09bc19302fd01be12b84e5004201bc26f813705d9094614f825683df00840f7831e84673bdc77d86171df108b616382cd08ca0eca0f7c23304ae0d4c09683e1074d009613e8025047d063614084d280cf1654033837b05b5061e212867a81cb008407281870a2e146c40c41878042206c28c8826821f0d540c340e580421fac08787e68183057c0ad8e8c814f09c416382c904e6029c0c680e502b63f1c0f782c705920b348118287205a14c401084e10c3213ac42183210ada) (ReplayFast.packedGroup 6 0x7a402b84df01da116c06081410502071c7f2811321050a067f381132109071e19481c682833f24089903081db00dc02a84ed09be015c0f4832b01da3f94140908281db015401b80ed227e07041f583a7075a13b40f4814105420cdc19342a183d200dc02a84df07d613b4076913f038205041d383ad06b23f7c1ac83eb03d23534571845d1fc505061508fc880ab00dc0f480551cfe13b41808f6480ab07a40a0825900a9050627681e904b2398c74684df009101562748eb8806f139401b825903d23a5c38982af1cdd00de0f4805504b23adc0a080371cc90506274805504b207a475b82471d8e07340628ec880ab13a40f48259028239fc74382471d121c4c15f80551cd5050612c84e907ba0f841ef84e9028200dc733414183960f940a08713057e109402982271a110f961238e69006f0fac3898037057d0f7e1ef84e907c90f7e1ef84ed0e260afc02a8e6c87c307a475c8ea11cc60fac26f84ed074e3ad474683ad03961f3c68743dd81e20f7412c84e907c20f962768e9087c307341ef8209044e13b43898e6c87bf091c2768e9287bb096427481e91d7207342768e8d0282343a01bc443006e0e9a02ac425044e014a01bc055006d09fe114827e87b7113458e43cf844a022a1e5ce8d06b239fa1e2c21904110ede17e8dfa876b073409c43a5844a081a130c3eb07560e941d3404983a208ac0a290b1024601243d841e187d62b8a0ebc1db03c2075c0e182610dd90ece29c82a2875f0efc57183e1107206ec36e43a5875a10941948b5683eb049c17d817e81733f5c05c81f483af45f40eb40cf8836033a1cec49707f102ae1d280aa8103005c040439b886608a40294041824a0bec3a68041166909d613a8ee287330d646ee4397955e1d9c43a4395854a05321c5c1e91c5d0e16227835b14d5094e00b8252870704dc67b4381824600021bec17519f10dee09b8cf486f3005c37a435b80b6466a1acc02102ea33d414c8cf886ab0484000417b827605ea1a7c3a7078e1d1a198c331012504ce0918132866b086c1ac42df80420a7e12c829d83d23642143c647046909d61e986f484870d045ab41ff86820b7a0accb1d15c61aac0dd83968273088c104411382b2048c3c88adb035a0a72044c0190299008612380211bba008413a84510bb619741218e1504ea11442ed865d04860c94044835d0676008471085d719f502260108089022611442ed865d04863852089c2af0112370206bc2af1b8d0226010808901ae176c32e84510486044c6c985db0cba11441218159002607646d641138cba114402c85db0486381206bc089055e008406b8dc71b0a004c1ad40d78272371c6c2844b0212370c6df8d9f04da035c44d8dcf0432044a044c02103fe09d42ed865d08a2016419d832504862a142eb8d571aea344400985db0cba114412184dd0112391472181cb035e0a7a13ac2af0042091c6e341ff804207fc22885db0cba090c6c9802103fe11442ed865d0486004c14384e509be38f413a8e40850f00840ff84510bb619741218e2083ff0abc0108dc7089643046e141fb833a04fa0bac121026700040a64111839203a2010c02103f605d4088865d008601642ed833b1baa0c946eb8de1150a056c6ef813309ba37920fdc175004204442ed835d1bb105d601081110bb6114419d8d870026056414987d906f1044601082af1b75008601081110bb619740218451067605d40fd8e1904be33d20fdc325150a175c67e8089153207be1d88d0282eb044432e83250042176c1ae835508a2384402c8e01109e2a646d483ad0762466c714847f000a0ce2088c2af1b8205d46e18ced05e6048408886411b7e1afc2bb8aaf066905d627284df1b9a07fc6e44099869622941b440218042197419285db067602640a680131b1a175c6744021855e36140ba8dbf03de13740108dce83df07ec6e441399b3e0a1c6c24099813209646c64099813204e432e832503de0ace272825919d2097c6cb41ef833633dc6c780130c920acc0f783ad069e15421bcc01302b216c41244139855e370c2728d8519da3734009813881330abc04c80591c0213946c580131c1204e467940999b7e36140ac8ced013206b43c84051824a01421bbce7d09ca3a121bac5fd069b44ac5c683d306990dce179864086e313746a140d582b60352052c0c301490dae092835081ab03a406a829286d31afc365895886cf09742de404189f60104006411182420bcc32086b30d7e04421b1c4db1b2d0d6e5cd83cb078e0eb4559864906760c94491415f8432057a1acc6bf14690d4e26f84e906650196091806483df07bc00181af0e5e3fda1a8c15b00a10d3e0028e2882eb09540ba42af802e053201fc017007d0a06008827484bf056c157423d968a134400ec4e5173600741f283e104790226614832309ba136c0118089067217bc2f484bb050230ca00ec3cb1736112c13683e5003904e609081391569007600e847b0bde097c2f4415f8246057c0d5433184320cc21a4cf3f09ce3cb219acdcf09c63732199c609000a16dc86e433195a20d9a197c2f90c990cae6e282991b810ca619d83278d12147a190c22d171a08d431d91090ce2049c17c874b001a193448b852086370efc002431987a60b6a18ac01b060900860e58020860f006c0ad81d8860b0d04174430184aa05ba167c01b059d)) (q (ReplayFast.packedGroup 6 0x16cc7c340a5845a2e3405d87971a6d0186116912b07aa0cf42c2402d805a3dd411685b31ed900b60168fa51ed200847da83011d0608cc864824f084a0d843898f2704521b6c15181510c2a00d40648554805b00b47b388fd1ec2012e3ca8025878e00941d3402d805a0c04157804a80bf08b45c685070251012e7358f2317c20c94302402d8e261e9c7be402b9ba603cc0158f8b1ee23e7c01682a501a900b67ce8f7b005a39fc3ca829701d20f1c02f8eda8057374c010802b00963c9c7d7827f1f6900461a580111029012e6f0802b0182374a015cdd301e600ac7b78f751eee3db43ca8297119e03a41e38ed7069607044588e788057377c0158f931f060bc43ca82970466148c1e38ee121923ee407d81e5043222c48aa8e84805700ac0b79147030a34e2015c04b060600ac3ca829701d20d441e381c1024a22c468c402b82b604bc0308d3705f20614015810d0d7e0cec5c6831f0a4a0cb476c809994be0af2025cd87005b056c1a58013013209541b483c707a60f54385804b17f600b47c380a51db1043617c87a481e7376c07987131bb9018669b82f900c103ce6ed8dd31bc203046ef40e7821e0992060c02106d6030469640bb817608aa067c021018309fc6a240b985961d8a053c6410459027626f8df2803b0e847cf4019824605fa001c01d00060fac1d3801906ba2f9c06782ec8033000c1f583a7003a01e400183eb074e0eac00c839d14e101e606c810c80bf0704458401980060fac27284df047a0e9c1d68079003213a4508809d1b8a0a941ac8f9f1f463e747d0815b03aa017c7b8409d847a00642768dee8033027400c405f814e0ad200cc05f00f2000c1f583a7075a13b4508823d09be13a4272832b003237ac1ac8f6d1efe3e0c7c28f870b76056c07380a78de20a4a02fc07900060fac2768a11047a13a4272832b00be0276001823d07d62844195801904c1017e04e835900bd02767b0842b1fa501e60f0800280c303447bf8f81072e3e0a02fcf8303aa3e1a001c4e90005009e6d78ceb1b421d2c6d84003803a000c1ae809d090601845f380c10671000e0018027014e12d2013ce1b0007137c2728002804b0eb428f400380f2042400184bb098a131c14d85a512be01840968025066d000e001801d004e0eac1d3839d07760a440e282ed071e2f9c02f80b908b1017e02f8389015a06a2013c3c7004d03061c987130511009e00183af00f2030409b816f004e451c76f81851dc1009e0e8827d004e0512060cceb03a203ca05cc45b072901e626f80b880c3131c00e85a502ed00962638003003a16941de895f08ee018412581ab0406009411f803105560132030c20b00f201840d981f105560a0c02680308173030405c813909da044411a8cf11bf208046f9413989da07a47e44111875e000a079cd03055a33f2076c61704ed02e63898140813b00741ae8591017101a60e680e50d9a095a001c4df0005015611282231da5000e2728002801307240ec824102a21a144f280388007000c6d280031c12000c00480551c1a056c0fb87b080ab09f4800400989da37a4001c4ed0006015477b8eeb1e323c3c03480091e2e1a6469240099dee3c3c78c81cb02de08d48a390df0dae00240628f1a80d30a347674055800613b402a8eed1df23c4c58d9147030a34a202ac19300a900263898a6b00120eb468f89951a45015600184ed1b45000e276800300aa03c43898fd105323f8202ac0551fe2072406290a506b23ee202ac06900aa0a346e6405582723cca001c4ed000603c46fd801d00aa02741ae859080ab284422783c702b1000e00184ed01da015407980551fe63fd479a8227033e3daa076c11101da08f47f98f351fca10ac7b540ed84fa0ed46de40b9863e1a94196844302ed000e276800308e21c4c04e80b90c720c1c84740b99faa0a647f2409d84fa073404e80c5045a03b47f3409d81723f22001c00300aa050404e80f38cee18e47af409d9fea3cd404e8fe5044e0aec21983b316ad015613e81cd076a015479b86950345000e0af80030cee0d6479540039aa63cd47ea8fed002e08840df80f300060c9488a83ad0dfe2d140028fe514823fba0afc27d028202741da84b51e5d05660e682ff0126086408c82c0828300741ae86a5063e110c144839302ed044e062905481db006c38140a7803638e202acb1b1e5d0126212822500a500fe30b84d6801328442278008806f161c293401d803a096402a8037089a09b46cd403781da00dc12c801d09d21394763803f1ce5007601b825905ae00741bb80490226015412c801d014e39ea089c22f01a9012612c801d09da39da00ec25901da0074089825900aa1394076844d15e6137c1d490c1064a0eb454c80491cbd044e2728113055e39c2089c2332192103c6c2401d81da007402a825909ca3b2475781131cea113457983a921820c941d6815b1cd20b5432987b08227096400e80ed006e139401f8ec881db096452140c189da374a053c44d15e60ea419283ad1531015e2128052803b015401b8b9b05d6248c0ac801c80ab13940f4805500ae3e7c7bd81e907d613b47b284df1f3a0e9c1d68e7f02c2029c69d4057806e13b40f484df00ae40d47f081fd2101015e01b80552182109427684df00ae07a40608eb907963a3475d8eb502be014a060c03700aa0fac1d383ad09da) (ReplayFast.packedGroup 6 0x139c027804d1c02138411590cf1bfe3694162861100c24042027d0091ab23ffc03e901c809b033c033810d004e380408d8bcb04560cec867816a804f13ac0134047801a3e4a013c02709ce389c2738047004e013c273804d022636cc0e68e52809f019c08681e703be070406c842505b2086405780bd009e070c1e8816509c20f1c5e58e4907460cec08982f10961011e27580cf004e139c270805b008e36cc11583d50622433c68087632101016e8378eff05fa41b2026cdb307aa03346804033846a082488481c10f02040a013c4eb004e109403d80f70a62019c22984c70ac2293c026815114be00cc0618159046608b4864912b02c6016a026c561009a00d415c819503da0472033c49901e9009e0d180f700f6138403380c307f605642708067018608cc11590c90d06009c0a8808700b60f5418881cd02ed016e6dc81311b55009e2708235221214c403881c1023a047c0818105028e06bc0ce805b032e009a02dc2352212047408f8105035a019c06e83030a6245c41588135047602d402d858d1cae0f4c18c815e80e3024c87f823521be4424115868300ce037406187850412039410c81ad016a02fc05e805b00e20ae40f6811d032e063c013c195006a0cec25b85850a56009a038c263038604d42c6840500e22dd4781815d1e22349c3a68f14826b0854106811c80cf019c05b82a9055609ec0b38134810f01c40628db880f713ac07b80870186056403d804682b336a40498e2b07ae0734361404786460cec0ac8046810f03dc043807b884a024c56883a300f6056603083d31b6d021e04380671852059c0ac407b9b5201ec71540f789d606cc29880cf01ee22c408d8bcb111a158422941b389d6033c21280d9028a04340e081e7036608ec057804f158a0f420d9c0d9017a0f1405741a38a62064e0068dd880230d04008418b9e0240bc83e85f720e906161a0856a82ff3c2c783832f1a4105de84187952071057e08e917105520ac410a84c904762c345878aed1572165c0af903882e33c2478381691a4104d609a811c82db046c2958045006105ae52d8d5b0ad640020b4c2f90a5d058628f840705e235fa0afc2f105e635c2026c4c70ac2013401a415d9df6031477741598062143402688830239054e0a28456810f00e401980870639051625f835f14c1050600d8dda82731b9c0b8409981322f2a094c2f103fd04461ec863281f7105c13740f7892e114c26283f481e7127c07a403f87b200fa03bc83915c601dc3b6402585e608ac867802505c100360f4800c819f03644fc919b04b608ec13d8b2c8023185c21980f2801b376c008800d1bae033c117814c819f11341d580cf075103b61d48bbd0755033e1d683c7046a08ac86f90cf01570b5417183250f8d0046055801081830f6408840b1889a0ea41d5841507fa127c2c840ab801a11346eb83ab075210541d683bd021e09e418e40a785e6029a054c3a90756016c1dd80aa8147056c888408581da053203fc14d018200ee226801d86b60ea2008c0c10bd9003e0da81a6801b378430e80b1001a375c0078f9b1a760a943dc8eda801f003c69e8edd1e4a0bcc00b86f507b23eac2758f67004209fc7d6400f8022003c00e8d2d019e34d200ec2f3003a005c30380d51da900761798ecd1e3e0f542a4815b02d2031c7944011801e19447668f21109e3c7a007c13905e636ec00b84eb01f50036058800d1ef63e6c69d832b054a0bcc46686f50d960f4c7d184eb1eca007406a8f70801b0034007803b1a7a3a0479282f3002100ee117806c801f39ec1338f22801b04a47be8d3d1e4a0bcc00b825104921bd432590c9078e00347b9800f1ece00842078fac801f078c3ab807f01c20214007811f084e1d84108824b0385003600b8815067e0d1c19d821b0db20924864869304a2192c37a8c411886088c04083a1028605440ae8f6709d600d401c8fab0076030c1e681a1001a028c054846301ed04e63288d2c825301b4060c0171b7502c66ed80b1018103b60098d8681833774094805903360b5c6eb80c1005636841ea81391a8a34d40768370827301640608da107aa09ac28083ad1bce374c6f1916101da1ae46f240c189d604e4060829709c234fa060c3d504d60bcc29287070232379c6f28de31072070406041399a3201f477141299bae04a46ea8da1109e374a097c5db0cba0cec19285d68253377467782f30252176c32e812d86760c942ba412989d636846f38de507aa3754088c225007d03ee303827481b7086435540b18162036c6eb8d870696004c04588151566377410c82f307a603ec6a140db81b602c2086c0d913da22c206dc1b91bae036c19d8dd302b633bc6ee82f30ad61c0486f86d315fe07048b081a681b7036401c82bd031605ac1188283035502c608682d70222176c32e8451070e0db406d849f0cae02c2088c1111baa361c1a58013079e20541798d4482233db47c483cf1cf504366778dd70a9e036401c82bd14be0e4c421403d807a17f2069c39301a60af2055c0ab07fa128c05840f38452054a064c10f064503061e981f2817705bc1128b38814b054408f8888805b04940b6402b9bb200ac0168f9d01763e6c7bd82f10a46029205dcf9d1ef6012e178804a814b138c7d1402d814a00b447e852309c63daa052c02d045a02947bf83731a7d029605284e3045a)))) (q (q (q (ReplayFast.packedGroup 6 0x43241168149006636fc333900f0292005c33382c904720dcc6ae40338e26002a014c4e70016000c019803f0e2600a40cf403f835e085a019c00d1f263e647c88f970c2e08942fa8093022e177a00fc01f007e421c01990130016000c7d08273065601262278385015100ce7d090130066423201fc00b0006139c0248247007e41c48358033201500fe005824709ce000c024803f203e406411981492192199c3898f40807f139c0058247009a428c84f90a1044a00fc78a803b055e3d62026c2730016091c01987131eb901260068f94804f00347c5401f8092007c0138e028093007c013800b04664324238832b11ce050a01ec00300ce3e2a013c4d10015007e273800b003e009c02684e1000600f41d68049200a0a54808404989c2000c02d8295009100f61d483a7007a11d4347405ba10a00cc83f404d89c20134005404fa02e0d9c807404d857e10dc01e83ad0772043c1bf403d807a0e9a024d05d0066416a013c01f004e40cc81d80331ff100f607d8212804f002c3898239004e08cc0439163007a011621282be807b178c30d808d209e09cc7a7402f807602c2013d057200200cc828401f8016000c0068f931f323dbc7cb80491639002e27684e7009e3884270802f009e002c275806c8017016c00f802f009e013427084eb007a009c04d84e1008a1cac152800a807b41f484983211af5002e8be803d03c6109c0de81ad0ec202fc00581970d661ac4294852b21de196c2f983250af64254189907a808b05fc780403d814a3c1a017c04f1c42016c00f8027009e0134275802f1096391401384e100c645f402c82cd017e06b40d481a70236129c02284190a521794191833b007900be0278dad004e016c00f804f09c200bc026401f89ce016c027804d004e007c82f80af009e031a057c14900b2094c7a9401f809e13ac02684e1003e02d4036c06303d2062a00fc05b009e01b400f8dad004e1cb43958219054a0b1a036c05b009e0134270806d084e06b410b80ae80db05c4785404f89ce016c036804f019a009c04d84eb01b202946d48e2b07ae08b4115912b173a0e8c21280fd065610bc70f40d989d603646d48e2b07ae08b48958e290e36384206cc4e1005f0b3401740cd80da016c275804f004e036411680e522560cac15280a501ba03bc82d80cd01b60b22077c6ef07ae38aa072c02700da016c38681ad009e08d48848553020d03760f48efc81b301b402d804f004e01646e18017043a3892017c427035a1cb403d810702ca150c0a3889316ea00bc2f2832281af121422f407b884e1424444406d80b6009c06b84eb09c20364036822d171a01ec72687631a0901b639582a500d903661e9822d012644ac08c806d0de60a9206bc02706ea016403684eb002e373a066c4eb22fa0b2410c81ab0302075a052c16f0d6a1cb4395842704320a940d68293014a041204dc4eb09c20cca02dc09b00b60e2a064c1490f1d031e0f490588137026c063801b096a37fa063c09b00b6380a061c00d1edd02867c786c10a0e028469c409b80b6026c0f48e1e817b067c71b409b89d6016c1ca81e900b6009c71c809b038207346d5810d01e622c204dc3d30662082202dc09b00b6026c71084e70136013401380bd0186138472181af059a02fa061c00507820f0c0738447019102fe71e811519f502f627380b589c202bc05a822d06e633ea05ad0411abe05a481e40afa07e029c6bb409b89d6138404d8e01015e08b41b98cf2815f40047fe822d07a62e343b18d54813713840278027015e02d404d8e2319ee04ac71440b582de1ad42a98cf70e86388a057c4e109d6013c01380af016a08b404d837303de058205ac4e7045608d404990cf21be1da456880bd016a39342fc8e56817b024c56882350ed208ac86780b51c9a07d468240b587a605e41d18d0119fe33f42128149029e1472057c4eb045a0d3470d409b800a0eb41e083c3182610940644033844a00ca046c20f2001021e7a89053002e0b22019c14902de455c09f8151006501ee1e983d51b6d009e03d802701ad01ee276807b004e13ac1578dc31b9e0f4c2fe8b8d0e8e33b203dc4ed00f501f6715839b1c4d01ee275802709ce38746e084310452384470c86e51c35019e273800c804f13b4013806700f6388427581b91b5a33ec04d8e4480f73854033c06700f601f414c8e1e80fb009c0dc807d09ce13ac043808d1c6a0774729408d8ef208b467c817d1c71021e6d582cf1b6501f62738db91caa0b1471d407b80ce384401381b909d601c4273807b1c261de470c407b9de63bdc0ab8ef880e307a481d4067809e009c0dc84eb09c201f40338da9045a44ac7158a49076233dc71481f51c45019e27381b909d601c4030807b018e019a038c1b909d601c435588390236055419d85851b7101f670880611b4d01ee6758db7016636d2038ce5b1a0e02cc72c40679b6636dc1e98284809f139c0c9402789da139c02780271c2a08ac8678e211c8238bc0c28cfa809f009c027805ba00e355c0538ffa809f009c0278e4709d608941048dad039a3912027c02709ce013406c80cf028a10fc27584e1021a07040ef811b045600c45e590cf021e0e34077808d185e05b41e883c716a60c5c137804f0456433c04990ff01ca1e1431287471af1013e8118d5f0ec640f2026c00d1f19009e27684eb004e) (ReplayFast.packedGroup 6 0xb47c28133209100b6033802d09b63dfc271904b02de1a541cf8050805b136c271806700ee04cc7c3802d1a6d01de7be81332079019e26d806700ee42440998fa880ef019c26d84e500ee3e54099906480ef138c26d80772136148c1798d7c80ef0bc429181331f75019e03b8067026613946ec84e305e202943ae406789b601dc27284e309ce027c05981331f5634f4033802a8167139427180b2813f027c059cf8d20c6048c30682a6813f08b428382f103620b4203bc07709b638f203bc4e509b6388c26d84e300ee35fc7d98359213a0a3c053908280ef136c1e980b307620adc1268d7080e737cc4678dea80a30144061807700e633ca03bc05100d20acc03480510186000c0b7914700e633ec14c8cf909ca0d74680809f02b6340c871883880e7048400084b480a337540348077010a01cc05f835d013e014441c81c101d225da028c4e51f6e35040ad805109be3ec205fc4e5017d01ce27280031f4e056c0398d3c80ef01dc0a080d51bc102fe7c1815b09be3dfc0288d3680ef1394034c07700d2380203bc07700d20e0a03bcdd900d301dc034817519e5020e09082f30fda1bf435783ad219e0d3a03bc0c3019a00840348235045644248588083106620e409b80c703822a9403b83631b2901de03b80cf1a01020e041813702de09746764083810604dc1808ce8810708b4055822b216244ac010813719f6033c6808aa51a0607041d88603048a02fc1e38082819f33ec04c806119d502ae2838b8d089a0eac1d483c7075a02aa034c0cd0616042403440cd81920df414c80c2819318746ed40c7824622b40c64083849606ac04188b101c208fa047c01b1c3d01de1df81bb0eda01dc04740c39bfe0dec6eb40c189b6377a047c08f0b1902fe675825f1b6502f611482c6813f0ec41bf40998132093c5f080e308e6027c0a940b5a132138c84e409b802e370204cc36117c2093c04d80988163113412740af8036384a009c0131b0502b60908d80814b0f4c6f2409b899a034a04ac00301d9023600188f68113002c7b3401f803e00f2005c00b007901ce26f80511f4901b62a9809480d300ac26d800c80cf0be433e403d89ce13b40c9803389d6139c044803300d201cc01e871300da026c6c181e30356086404683c709c2019c3ca8eb48137026c036c0031cc23ac40f1801b00da06aa01ec08900e601a4389803d1b360f646cb82db1b21026e75083151d5101a6039806880c70974031408d83c606ac1d580ad0ead01ee0018e1080cf006c033406d8432019e0b782930d6a054403d40638dfe1c2c3314033807a019c0f4803304b23a5c036803d00660964685808d00c63a52046c03304b23a6401e8d0b0456433c04684eb1d3902361e9876309c23a6a019c1e9006602240368259007a0f6c68780251d41022612c803d053a023467484eb014e0222046cd11014e3a8a00ac343002a0b9c1024087844a0b22019c29f00da1c4c019406385e616440968af2806701b401e8073006604246cc808700c6073c75f406380c6073c68b4087839e3aba019c65d064a021c0d7808d00663444179813b0dfe0b42019c1af0065023675184eb01130dd475640878cba0c946898ebd1d560bcc16886f7219e26fc2758eca80c70bcc0d784f500c60ec42a480b310ce049c37f86fb07921a5432d910503d61e12039c0130bda00f2036c25900d30abc6c24063876203aa02dcb1d077e061a02ac12705f608b40b782350a0e1ad431d85468093004c10d403d89da09646c7403382761cba00fc4eb0066007c185803d01120caa01ec049001500ce01e80330016000c700403d89ce007c005800300660c2c0498117045a43bc00d804d007a0cac1458293007e10cc09c404d8006389a01ec00b007e089400580031c560bfc029803d1b5100fe0018e2c807b109406740338c3a007e00f80331c06002c00f8033007e00f402a804d065501560058049007d0136111831b017901260018048807b007c0058033007900fe00f80331c06139c0058003003e00cc013803f09c238c40958cf8807f007c019800b000613841158b9d045a2e3471b804d007e01546d58e351c3e044471c4055a11e417484288711e09013600f80330016000c013816f0d2a455c026832b0446050c0d081011c2638c40c48e1e809b000c1199163003a1094709804d20ba00946b9404d844a178c71a86171c7100fe81d9039204240d40608ef28067002c12384e70016000c38980331c1a138415f804d084a382424380528067002c01f803300b61c4c02a830d033d01560b7869510b601540cf405b80160afc027c43708860dbc073403f801600fc70580030e26042427082bf084a10dc22180e707720e9c34785f3009e403480a900106ce3d0a027c04d0466458c2ee85e104520d22026cf45009e400a01fc00b007e395c389800309c20afc21284370886039c1dc83a7078e1a3c2f9830d009a178408b8092809b415c3c98f5f20e60bc41bc403f8e2600fc27382bf084a10dc22180e7009a08940298e50809b3d741da836f1e3900fe38982bf086e110c07384cd07720e9c1e3807307c616340d6816f00d21a5402a81a08067139c0058003001a030c7c98f97048e3e641128029808a014a00fc4e70016007c0148003004e380c0b786b5019238ca014c00b048e00a4703800b0006139c01480c30466)) (q (ReplayFast.packedGroup 6 0xb401e81b900b613ac00181c300be00d40d48037007200c40468191088a139c03a8364806f0d145b48094806b00b401e809709c206e427581a500ba02dc21d84e7006e00d40c8819911a614aa01bc081000605cc1b280a3070e00dc1d34097837213ac0d58761032a1b4401a8b690119016e118917a8077000c01d87131c3d00ee0018183029900b6016801f000600ec02d90251ef204cc7e3405b807600b400f80970102000c0508093009e01dc7ed8225033e016c6fc4077816a04cc03b40b5844a04cc10390668143000c01d802d003e025c0098b4f075a0284016801f000601a66f681331c4500ee26e803a809f3d8c7cc83a51f2d00ee001802d003e37b4016801f012e02040018e2d074a38aa016c01f00d200ec0648085002600b4027824e80d3000c03480cc8077030402880cf0026030406880b5007601c60b784b5228e04ec09e89108077020411c82591d5e00ec03840b5840e136c06885310102138c05a82e520ad034627184db044a04cc1038e4c819f0304099806b004e0204067904d0b4e3b12067c02700d601046ca40c1803e0304066c01f1bd103060408dfd044a067c6fc805b0125028e25f848881030014123839480c7000c67e8cf700c633d2016c06b0102000c277402780d60204009800d06b2028c01d8027039605340c6801b005a4212013c00d06b204cc84b909d004e420a051c06b029a0a9404d87a7014e33f2040c06b0102003403c801307da2b8c1ac819b090e067c0998e4a81030204035801309d62d3c1d682951be502062758dea80f3004c1f68079169d01ae009806b010200342f6829902de0abc000817b228e455c08080a3019a137406040cd82b607ec55240c186b2373401d9089005a422a051c081001a05bc8a3817504b20d6426e8d15039600b45528ec88103138411685c11b12004c0f4821b1bde005c060406b89c201ac04080131fa20c546f7803b055e3cba040c00d06b2004c03580a320aa359c0ad80ff0102006c7a8803b2075028e00684dd044a05d46b180a31ac901ae00684e1019a0964686806b11f2000407f40cd89c237aa060c03b1b79004e0cd801f0025023e001808e80bf05940b381c28027017c060830b002602940668deb076e1374061c04b1be5030600980f10171017e037801383d236ac060805f00250306061805f8336007c060805f019e3b9468e81750019033e02f80c1048e033c00680d102ea34aa068c0c1001a00940b784b51a4a455c09d8001044a056c080813e819f03040128d1a80bf136c5f083251b5e030402f8ee502663b62066cdef048e37f2009c0130969030e12c8e5e8183000c6d440a5800637b204bc003018501666b584dd1ad901061388050804f0b0c02840238b720b4a003c587012e0ea2002c00700b202e40028deb025e33c2002c00700b22974002401986b20084004c1410299001e003802106b207a47bd400786b2008414c800509be136c013400580120064430800706b200147ce82991efd0016003835919de00640048861000e008c1ac8125000a3dec00d833509d20292002c00700320024430800307320d64285822b046a0eb41d8864b2162193c86f800500823e82011c051000f0024003800305ae01640118fc11f7a3f0c6a3850b075a0ec40028fc480330b7c02c800700120b5c0118fbd0b4e3622004c0590032091c05c801914d628441e3824706b20b7c0288dd9001a0e140a080c11ef63b64004833b05d103061d6830f0181006602c80191bda01ce1ac8dd88033006402c80b90bb60cec039401986b2006400640c7804a33c2011c0c709d2031c2768023017307a46f74023818e13b426f84e50006114435280231bf208b40b780850d6a06bc08280d10172087c7f440238bb6114401140c79bda016600f80078336014422d800b1bd6116c11b800b0e8a37e402c80cd0e1a06b46f880070be60a1c2bf40078bde031c0038526819b116c005874503360c940288df91bd6002c38681ad046e033421285ef0be637c41d887870afd03360058df1170a37aa063c52d0a520e445cb40c380a23efa05bc44501be02da05fc357096902e68958507076209a2059c09f007a362204fc19b00a101be078805080cf00f416f8d888057091c005401980ce0064037802b02663df2015c4e500ce0064015809f09c601bc052822b0efa030a015c4e300ce006403780a509ca02cc7bc802b03f2030a059c067026601ba052c1331f0d027e7bc8359205900ae00c84e51ef200ac7bd406f8032019c27184db20963dfc1ac904d005b0e940284019813e01bc27184db00323ecc3d381e91f45006604f806f00ce00b427184db1c9a0bc400c409f80de019c27284e309b63e5c099906680df019c2728093045601a487f90b1039644343cd814c8057019c0428f7d09ca136c273830b0042093c015806f1f1101de7c7835920d1019e4f4806709c6139c03b8fd507a6136c7e68c4f18a600b42b8809f05ee0bd4049822d080e2b445c683a301ae0b8a04fc9e909c6139c03b8fd50a46019a03bc9e900ce138c2738dfb0b32136c505406789ce1c52016c02d13d2139c26d802d09c6019c03b8fd51f9a0f4c05c84e71a9101de26d84e700ee3fac17884e309ce148c7f9407789c6136c27383b100ee101c7f6407789c6139c1848dfa80cf139c38a802d89ca019c708806709b6) (ReplayFast.packedGroup 5 0xe00a800f0006004c00d84db00d1006e00d80130292005c1ac801f1c3a020c683401f829201441128087018a05bc0009157003b042c09f4013802e014400980031bb201fc064401b801e001c0f482af1c6602c46e54017802a000c6f580c71bd90056273800f801e007400f801500d637a400e801500d60142007c09f000e0074006801f001e006c0128d510bfa087400b80ab1a5d009600d80250039006e00f8dea801f027c00f8def0036003c00f80be801f003c00ec01509c2007200fc4e10029007600a8003003a3f64028804706b241bc112820709ba41b200ec01d003e0294010800300a2009c0e58e2a804f000c02880c51c59007e04780a5000e000c036401d89ba005600f803d003a00540018e01002a000c7138015000638440138015000e000c7128e2d048e387c0658dd8804f000c00f84eb002a001c013808f005206e4015842500f638948758e1e8057000c0544029803e13ac00a802b002a000c01484331c3d00ae00180290452014c71540298006370a013c4eb000600bc0018183000e370c2a980bc803f007402880150149007600e819b003d007600a80031bda005400180730006007400a802700ee013a013c0130336000c1f68b4f00f20a2c10481c10859007600a801d004e019c00380031c4a000c36382471c3d009e00a804c803b0054001801d20de3acc01e80411fb1007600a803f00060f3c6c74015804e00f4013801f004e007400a800d000e00a404d8e17029202f46e0402989d6001c001802f015e087470b401d804e007400a800d0052001c015821d20a500ae014802b000e087418a9032805302bc1238e1c804f003400a8deb003a0054003805102b6009c01483cf05760e04752402986b2414c82680651d5d007670c80158096009467e401180663622007c3051fa1001e016809f001e13ac26e8007018637aa007c01d09ce00440078e13002a386200ec00f005a027c6f540118e26003c003809b0bd9003e0088713000e003c01284f100c633b2008c00f00220074003801b004a04a4680401d800e009467c401189ce001c0168025013e33c2007c00f09b600a42708010802b0c540034011805a027c00380811bfa37bc00d822b002a433c05980111bee37ec12181d3084a00746d140119bee37ec0088dbc8053136c2708081005a027c6fe87131bee37ec6de861704520114151400f8102003c38980311c9e39346e484e7045200a47244031805a027c6f9400f9c62006c116883d000f00b404f80a509d600ec18580070656139c001808100fa38b2003c02d0102016c01882b90562076c007814b09ce069c00388ae806300b401d830b036e))) (q (q (ReplayFast.packedGroup 4 0x2b4400882ef0e660c945f3401186ba0bb41e3878b0d49001605c80131bd2006c0118011044a37f40028df480230054272801b1bee022c00888611bfa1a9427480571bf5006e1578dbc802705341ab8027004a005c11590cf0036066c6f58dfb02f2004a013c025002e08b426e8df30b6637aa012c0b9003600946fc822d1bd62a6c1928be700923622012c4df0466458c0138353004a37f2013c0231be900960dd84e509d203e46fb86171bf5008e6f5801519e2015404e401f801a02140218f1e802b005c0f48def003637ac3d380a706ea37cc26e80148037000c6f840178006002c6f681e91c3e37640ba802100a235bc0998225040e0162009c003002e0144009800b1aa637bc6a58d471a9207743d18dfd1bf21d6c3a2832a802f000c028800f1a9d004e0098051002b000c0058d528027000c00a801300a2005c00d800b1a8e0f4c001800b04d637e412283ad107206ec0e080230b19006e00184e11a9d005e001800b1a950056028801309c23522009c00f002601446a440138006004c007801700a2352c00a8d4e802f01446a94015845a44ac2838b8d178e0bc41e9832505ba0cec354401380a237cc007c0030015001e26e8d948007096400b80070026007c00182df1b39001e0018007002e004c00782590266136c7604013810a) (ReplayFast.packedGroup 2 0x36ba007c22502de000405d80c522ae040400e400d80320012005c051000b003c00280098006002c004800d055e3c7a006c0030012002c7b080b90006002c04280910112004400b8061003e0032004c00900063772004cdd700a202140048021109e00340088016801b000c042800d0132029c68c40118126)) (q (ReplayFast.packedGroup 1 0x2b2003c009000a00341aa8d66800700140f4806f000a00241be8009000a04cc008800d00060014004813304b2001c04c84dd1c92097c67e401189ba) (ReplayFast.packedGroup 0 0x14d00160024002800f00160024002800d0006001c0388001040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27991 : (runProg 6 (evenMask 217) (s27991,get4 s27991 0) p27991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s27991 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4415,(R Z7695 u98 98),(R u1 Z14 1)⟩,⟨(R u32 Z1430 32),Z5360,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3179,(R (R Z6983 u6 6) u70 70),Z3179,Z3179⟩⟩,⟨⟨(R Z563 u67 67),Z4899,Z7804,(R Z563 u67 67)⟩,⟨(R u96 Z1602 96),Z5549,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R Z6536 u98 98),Z2401,Z2401⟩,⟨Z3399,(R Z7088 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z894,Z5108,Z894,Z894⟩,⟨(R (R Z1866 u68 68) u98 98),Z5729,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u115 Z2661 115),(R (R (R Z6727 u6 6) u68 68) u70 70),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3642,Z7370,Z3642,Z3642⟩⟩,⟨⟨(R u32 Z1218 32),Z5225,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R (R Z5879 u6 6) u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R Z6883 u68 68),Z2984,Z2984⟩,⟨Z3832,(R (R Z7526 u82 82) u98 98),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z309,Z4679,(R Z7733 u98 98),Z309⟩,⟨Z1482,Z5391,Z1482,Z1482⟩,⟨(R u112 Z2285 112),Z6300,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,(R (R Z7002 u6 6) u70 70),Z3234,Z3234⟩⟩,⟨⟨Z638,Z4948,Z7846,Z638⟩,⟨(R u32 Z1639 32),Z5577,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),Z6582,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z7129 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z992,Z5140,Z992,Z992⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5751,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2775,(R Z6772 u68 68),Z2775,Z2775⟩,⟨Z3680,(R Z7400 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5263,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6018 u68 68),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6918 u6 6) u70 70) u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3866,(R Z7543 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4761,(R Z7750 u98 98),(R Z377 u6 6)⟩,⟨(R Z1517 u85 85),Z5415,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2331,(R Z6373 u82 82),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7018 u6 6) u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z5036,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1656 96),Z5666,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),Z6640,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5166,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1989,Z5785,Z1989,Z1989⟩,⟨(R u115 Z2818 115),(R (R Z6803 u68 68) u82 82),(R u115 Z2818 115),(R u115 Z2818 115)⟩,⟨Z3724,Z7441,Z3724,Z3724⟩⟩,⟨⟨Z1360,Z5290,Z1360,Z1360⟩,⟨(R u74 Z2178 74),(R (R Z6076 u6 6) u70 70),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3078,(R (R (R Z6936 u6 6) u70 70) u98 98),Z3078,Z3078⟩,⟨Z3883,Z7581,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z4820,Z7779,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5528,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6432,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,Z7059,Z3327,Z3327⟩⟩,⟨⟨Z767,Z5071,Z767,Z767⟩,⟨(R (R Z1789 u3 3) u51 51),Z5697,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6700,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3575,(R Z7316 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1167,Z5188,Z1167,Z1167⟩,⟨Z2019,Z5839,Z2019,Z2019⟩,⟨Z2867,(R (R Z6842 u68 68) u98 98),Z2867,Z2867⟩,⟨Z3793,(R (R Z7491 u82 82) u98 98),Z3793,Z3793⟩⟩,⟨⟨Z1397,Z5312,Z1397,Z1397⟩,⟨Z2217,Z6128,Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6955 u6 6) u70 70) u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4231,Z7608,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4503,Z7701,Z160⟩,⟨(R u96 Z1444 96),Z5365,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6270,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3189,(R (R Z6988 u6 6) u70 70),Z3189,Z3189⟩⟩,⟨⟨Z590,Z4910,Z7813,Z590⟩,⟨(R u96 Z1606 96),Z5562,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z6546 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z7094 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z936,Z5113,Z936,Z936⟩,⟨(R (R Z1870 u68 68) u98 98),Z5738,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2671,(R Z6733 u68 68),Z2671,Z2671⟩,⟨Z3649,Z7378,Z3649,Z3649⟩⟩,⟨⟨(R u96 Z1232 96),Z5231,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z5956 u6 6) u68 68) u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6888 u6 6) u70 70),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3852,(R (R Z7530 u82 82) u98 98),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4719,(R Z7737 u98 98),(R Z321 u3 3)⟩,⟨(R u21 Z1486 21),Z5396,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2308,Z6318,Z2308,Z2308⟩,⟨Z3249,(R (R Z7006 u6 6) u70 70),Z3249,Z3249⟩⟩,⟨⟨(R Z644 u9 9),Z4994,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z5582,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z6592,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7133 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z1014,Z5144,Z1014,Z1014⟩,⟨Z1945,Z5765,Z1945,Z1945⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6777 u68 68),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3701,(R Z7408 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5267,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6030 u6 6) u70 70),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3033 115),(R (R Z6923 u6 6) u70 70),(R u115 Z3033 115),(R u115 Z3033 115)⟩,⟨Z3871,(R Z7549 u82 82),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4768,(R Z7756 u98 98),(R Z403 u70 70)⟩,⟨(R u32 Z1523 32),Z5462,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,(R Z6388 u82 82),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7023 u6 6) u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z5052,Z737,Z737⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5671,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2479 112),Z6660,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3522,Z7169,Z3522,Z3522⟩⟩,⟨⟨(R u21 Z1102 21),Z5172,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1995,Z5813,Z1995,Z1995⟩,⟨Z2822,(R (R Z6808 u68 68) u98 98),Z2822,Z2822⟩,⟨Z3759,(R Z7445 u98 98),Z3759,Z3759⟩⟩,⟨⟨Z1374,Z5294,Z1374,Z1374⟩,⟨Z2191,(R (R Z6086 u6 6) u70 70),Z2191,Z2191⟩,⟨Z3094,(R (R Z6940 u6 6) u70 70),Z3094,Z3094⟩,⟨Z3983,(R Z7589 u98 98),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z522,Z4854,Z7786,Z522⟩,⟨(R u32 Z1574 32),Z5533,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6446,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z7067,Z3335,Z3335⟩⟩,⟨⟨Z773,Z5078,Z773,Z773⟩,⟨(R u115 Z1799 115),Z5706,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R (R Z6713 u6 6) u68 68) u70 70),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩,⟨⟨(R Z1195 u85 85),Z5197,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2026,Z5849,Z2026,Z2026⟩,⟨Z2888,(R Z6849 u68 68),Z2888,Z2888⟩,⟨Z3810,(R Z7495 u82 82),Z3810,Z3810⟩⟩,⟨⟨Z1407,Z5332,Z1407,Z1407⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6960 u6 6) u70 70),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4355,Z7612,Z4355,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4527,Z7706,(R u1 Z205 1)⟩,⟨(R u96 Z1451 96),Z5370,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6278,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3208,(R (R (R Z6992 u6 6) u70 70) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z618,Z4917,Z7820,Z618⟩,⟨(R u32 Z1629 32),Z5566,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R Z6556 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,Z7105,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5127,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1886,Z5743,Z1886,Z1886⟩,⟨(R Z2680 u114 114),(R Z6741 u68 68),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3661,Z7385,Z3661,Z3661⟩⟩,⟨⟨(R u96 Z1241 96),Z5248,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R (R Z5990 u68 68) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2998 u114 114),(R (R Z6893 u6 6) u70 70),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3857,(R Z7534 u82 82),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4743,(R Z7742 u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨Z1504,Z5402,Z1504,Z1504⟩,⟨Z2314,Z6332,Z2314,Z2314⟩,⟨Z3258,(R (R Z7010 u6 6) u70 70),Z3258,Z3258⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5008,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5603,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z6604,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3493,Z7137,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5149,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5770,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2787,(R Z6784 u68 68),Z2787,Z2787⟩,⟨Z3707,Z7415,Z3707,Z3707⟩⟩,⟨⟨(R Z1333 u10 10),Z5272,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2144,(R (R (R Z6046 u6 6) u70 70) u82 82),Z2144,Z2144⟩,⟨(R u115 Z3043 115),(R (R Z6927 u6 6) u70 70),(R u115 Z3043 115),(R u115 Z3043 115)⟩,⟨Z3875,(R Z7554 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4782,(R Z7761 u98 98),(R u74 Z497 74)⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,(R Z6410 u98 98),Z2341,Z2341⟩,⟨Z3319,(R (R Z7031 u6 6) u70 70),Z3319,Z3319⟩⟩,⟨⟨Z746,Z5061,Z746,Z746⟩,⟨(R (R Z1735 u2 2) u50 50),Z5684,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2483 112),Z6672,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3540,Z7305,Z3540,Z3540⟩⟩,⟨⟨Z1148,Z5178,Z1148,Z1148⟩,⟨Z2002,Z5825,Z2002,Z2002⟩,⟨(R u115 Z2832 115),(R Z6813 u68 68),(R u115 Z2832 115),(R u115 Z2832 115)⟩,⟨Z3763,(R Z7452 u98 98),Z3763,Z3763⟩⟩,⟨⟨Z1380,Z5301,Z1380,Z1380⟩,⟨Z2202,(R (R Z6098 u6 6) u70 70),Z2202,Z2202⟩,⟨Z3104,(R (R Z6945 u6 6) u70 70),Z3104,Z3104⟩,⟨Z4135,(R Z7593 u98 98),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4863,Z7795,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5538,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6508,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5083,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z5713,Z1821,Z1821⟩,⟨Z2628,(R (R (R Z6718 u6 6) u68 68) u70 70),Z2628,Z2628⟩,⟨Z3619,Z7346,Z3619,Z3619⟩⟩,⟨⟨Z1199,Z5202,Z1199,Z1199⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨Z2946,(R Z6857 u68 68),Z2946,Z2946⟩,⟨Z3824,(R Z7514 u82 82),Z3824,Z3824⟩⟩,⟨⟨Z1411,Z5336,Z1411,Z1411⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6964 u6 6) u70 70),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,⟨Z4383,Z7628,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4607,Z7724,(R u1 Z212 1)⟩,⟨Z1466,Z5378,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6288,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,(R (R (R Z6997 u6 6) u70 70) u98 98),Z3223,Z3223⟩⟩,⟨⟨Z628,Z4930,Z7839,Z628⟩,⟨(R u32 Z1633 32),Z5573,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6574,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7121,Z3451,Z3451⟩⟩,⟨⟨(R u115 Z971 115),Z5134,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1899,Z5747,Z1899,Z1899⟩,⟨Z2750,(R (R Z6765 u68 68) u82 82),Z2750,Z2750⟩,⟨Z3670,Z7393,Z3670,Z3670⟩⟩,⟨⟨(R u96 Z1247 96),Z5256,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z6006 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R (R Z6898 u6 6) u70 70),Z3009,Z3009⟩,⟨Z3861,(R Z7538 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4751,(R Z7746 u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1513 u85 85),Z5407,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2327,Z6348,Z2327,Z2327⟩,⟨Z3262,(R (R Z7014 u6 6) u70 70),Z3262,Z3262⟩⟩,⟨⟨(R Z694 u10 10),Z5017,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z5657,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),Z6624,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩,⟨⟨(R u21 Z1045 21),Z5153,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5776,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2807,(R (R Z6797 u68 68) u82 82),Z2807,Z2807⟩,⟨Z3713,(R Z7434 u98 98),Z3713,Z3713⟩⟩,⟨⟨Z1340,Z5280,Z1340,Z1340⟩,⟨Z2165,(R (R Z6066 u6 6) u70 70),Z2165,Z2165⟩,⟨Z3052,(R (R Z6931 u6 6) u70 70),Z3052,Z3052⟩,⟨Z3879,(R Z7562 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z4795,Z7769,(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1547 96),Z5513,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3323,(R (R Z7035 u6 6) u70 70),Z3323,Z3323⟩⟩,⟨⟨Z761,Z5067,Z761,Z761⟩,⟨Z1770,Z5692,Z1770,Z1770⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6688,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3560,(R (R Z7310 u82 82) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1160 21),Z5183,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2014,Z5833,Z2014,Z2014⟩,⟨Z2841,(R Z6835 u68 68),Z2841,Z2841⟩,⟨Z3769,Z7480,Z3769,Z3769⟩⟩,⟨⟨Z1386,Z5305,Z1386,Z1386⟩,⟨Z2209,(R Z6114 u82 82),Z2209,Z2209⟩,⟨Z3115,(R (R (R Z6950 u6 6) u70 70) u82 82),Z3115,Z3115⟩,⟨Z4211,Z7601,Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z557,Z4881,Z7799,Z557⟩,⟨(R u32 Z1582 32),Z5543,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6528,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R Z7084 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5097,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z5722,Z1828,Z1828⟩,⟨Z2648,(R (R (R Z6723 u6 6) u68 68) u70 70),Z2648,Z2648⟩,⟨Z3635,(R Z7360 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z1209 32),Z5206,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5865,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z6866 u68 68),Z2965,Z2965⟩,⟨Z3828,(R (R Z7522 u82 82) u98 98),Z3828,Z3828⟩⟩,⟨⟨(R u32 Z1420 32),Z5352,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨Z3167,(R (R Z6968 u6 6) u70 70),Z3167,Z3167⟩,⟨Z4399,(R Z7689 u98 98),Z4399,Z4399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4419,(R Z7696 u98 98),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1431 32),Z5361,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6260,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R Z6984 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4900,Z7806,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),Z5550,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6541 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R Z7089 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5109,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5730,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u115 Z2662 115),(R (R (R Z6728 u6 6) u68 68) u70 70),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3644,Z7374,Z3644,Z3644⟩⟩,⟨⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5883,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R Z6885 u6 6) u70 70),Z2985,Z2985⟩,⟨Z3842,(R (R Z7527 u82 82) u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z310,Z4691,(R Z7734 u98 98),Z310⟩,⟨(R u21 Z1483 21),Z5393,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),Z6308,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,(R (R Z7003 u6 6) u70 70),Z3235,Z3235⟩⟩,⟨⟨(R Z639 u9 9),Z4950,Z7847,(R Z639 u9 9)⟩,⟨(R u32 Z1640 32),Z5579,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2434 112),Z6584,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R Z7130 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z993,Z5141,Z993,Z993⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5757,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2776,(R Z6774 u68 68),Z2776,Z2776⟩,⟨Z3684,(R (R Z7401 u82 82) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5264,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6022 u68 68),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u115 Z3030 115),(R (R Z6919 u6 6) u70 70),(R u115 Z3030 115),(R u115 Z3030 115)⟩,⟨Z3868,(R Z7544 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z378,Z4763,(R Z7751 u98 98),Z378⟩,⟨(R Z1518 u85 85),Z5416,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2332,(R Z6375 u82 82),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7019 u6 6) u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5038,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5668,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),Z6648,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3515,Z7159,Z3515,Z3515⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5167,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1990,Z5786,Z1990,Z1990⟩,⟨(R u115 Z2819 115),(R (R Z6804 u68 68) u82 82),(R u115 Z2819 115),(R u115 Z2819 115)⟩,⟨Z3733,Z7442,Z3733,Z3733⟩⟩,⟨⟨Z1362,Z5291,Z1362,Z1362⟩,⟨(R u74 Z2181 74),(R (R Z6078 u6 6) u70 70),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3080,(R (R Z6937 u6 6) u70 70),Z3080,Z3080⟩,⟨Z3884,Z7582,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z512,Z4824,Z7780,Z512⟩,⟨(R u96 Z1559 96),Z5529,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6436,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z7060,Z3328,Z3328⟩⟩,⟨⟨Z768,Z5072,Z768,Z768⟩,⟨(R (R Z1791 u3 3) u51 51),Z5702,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6704,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3579,(R Z7318 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1173,Z5189,Z1173,Z1173⟩,⟨Z2021,Z5841,Z2021,Z2021⟩,⟨Z2870,(R (R Z6844 u68 68) u98 98),Z2870,Z2870⟩,⟨Z3794,(R Z7492 u82 82),Z3794,Z3794⟩⟩,⟨⟨Z1400,Z5328,Z1400,Z1400⟩,⟨Z2219,(R Z6130 u98 98),Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z6956 u6 6) u70 70) u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4259,Z7609,Z4259,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4507,Z7702,Z161⟩,⟨(R u96 Z1445 96),Z5367,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6272,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3193,(R (R Z6989 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨(R Z591 u10 10),Z4914,Z7814,(R Z591 u10 10)⟩,⟨(R u96 Z1607 96),Z5563,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z6548 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R Z7097 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨Z2672,(R Z6737 u68 68),Z2672,Z2672⟩,⟨Z3651,Z7379,Z3651,Z3651⟩⟩,⟨⟨(R u96 Z1235 96),Z5233,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z5958 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6890 u6 6) u70 70),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3854,(R Z7531 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4731,(R Z7739 u98 98),(R Z323 u3 3)⟩,⟨Z1498,Z5397,Z1498,Z1498⟩,⟨Z2311,Z6320,Z2311,Z2311⟩,⟨Z3251,(R (R Z7007 u6 6) u70 70),Z3251,Z3251⟩⟩,⟨⟨Z654,Z5000,Z654,Z654⟩,⟨(R u96 Z1645 96),Z5585,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R Z7134 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5145,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R Z1948 u6 6),Z5766,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6778 u68 68),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3703,(R Z7409 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5269,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6038 u6 6) u70 70),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3034 115),(R (R Z6924 u6 6) u70 70),(R u115 Z3034 115),(R u115 Z3034 115)⟩,⟨Z3872,(R Z7550 u82 82),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4773,(R Z7757 u98 98),(R Z404 u68 68)⟩,⟨(R u32 Z1530 32),Z5469,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,(R Z6396 u82 82),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7024 u6 6) u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5053,Z738,Z738⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2480 112),Z6664,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3524,Z7170,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5173,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1996,Z5816,Z1996,Z1996⟩,⟨Z2823,(R Z6809 u68 68),Z2823,Z2823⟩,⟨Z3760,(R Z7446 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z1375,Z5296,Z1375,Z1375⟩,⟨Z2193,(R (R Z6088 u6 6) u70 70),Z2193,Z2193⟩,⟨Z3099,(R (R Z6941 u6 6) u70 70),Z3099,Z3099⟩,⟨Z3995,(R Z7590 u98 98),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z531,Z4860,Z7788,Z531⟩,⟨(R u32 Z1575 32),Z5534,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6448,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z7068 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z774,Z5080,Z774,Z774⟩,⟨(R u115 Z1808 115),Z5707,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R (R Z6715 u6 6) u68 68) u70 70),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3616,Z7328,Z3616,Z3616⟩⟩,⟨⟨(R Z1196 u85 85),Z5198,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2027,Z5853,Z2027,Z2027⟩,⟨Z2890,(R Z6850 u68 68),Z2890,Z2890⟩,⟨Z3820,(R Z7499 u82 82),Z3820,Z3820⟩⟩,⟨⟨Z1408,Z5333,Z1408,Z1408⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z6961 u6 6) u70 70) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4363,Z7620,Z4363,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4531,Z7709,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1452 96),Z5372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6280,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,(R (R (R Z6993 u6 6) u70 70) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z621,Z4926,Z7821,Z621⟩,⟨(R u32 Z1630 32),Z5568,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),(R Z6560 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,Z7106,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5131,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1894 u53 53),Z5744,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2734,(R Z6745 u68 68),Z2734,Z2734⟩,⟨Z3663,Z7386,Z3663,Z3663⟩⟩,⟨⟨(R u96 Z1242 96),Z5250,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R (R Z5992 u68 68) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R (R Z6894 u6 6) u70 70),Z2999,Z2999⟩,⟨Z3858,(R Z7535 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4744,(R Z7743 u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨Z1505,Z5404,Z1505,Z1505⟩,⟨Z2315,Z6336,Z2315,Z2315⟩,⟨Z3259,(R (R Z7011 u6 6) u70 70),Z3259,Z3259⟩⟩,⟨⟨(R Z668 u69 69),Z5013,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1649 96),Z5649,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6608,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,Z7141,Z3495,Z3495⟩⟩,⟨⟨(R Z1040 u68 68),Z5150,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5772,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2795,(R Z6787 u68 68),Z2795,Z2795⟩,⟨Z3708,Z7419,Z3708,Z3708⟩⟩,⟨⟨(R u74 Z1336 74),Z5273,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2158 u10 10),(R (R Z6050 u6 6) u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3044,(R (R Z6928 u6 6) u70 70),Z3044,Z3044⟩,⟨Z3876,(R Z7555 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z4789,(R Z7762 u98 98),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1534 32),Z5501,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,(R Z6411 u98 98),Z2342,Z2342⟩,⟨Z3320,(R (R Z7032 u6 6) u70 70),Z3320,Z3320⟩⟩,⟨⟨Z747,Z5062,Z747,Z747⟩,⟨(R (R Z1736 u2 2) u50 50),Z5685,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2484 112),Z6676,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3543,Z7306,Z3543,Z3543⟩⟩,⟨⟨(R u21 Z1149 21),Z5179,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2004,Z5827,Z2004,Z2004⟩,⟨Z2833,(R Z6816 u68 68),Z2833,Z2833⟩,⟨Z3764,Z7454,Z3764,Z3764⟩⟩,⟨⟨Z1381,Z5302,Z1381,Z1381⟩,⟨Z2203,(R (R Z6100 u6 6) u70 70),Z2203,Z2203⟩,⟨Z3105,(R (R (R Z6946 u6 6) u70 70) u82 82),Z3105,Z3105⟩,⟨Z4147,(R Z7594 u98 98),Z4147,Z4147⟩⟩⟩,⟨⟨⟨Z544,Z4864,Z7796,Z544⟩,⟨(R u32 Z1579 32),Z5539,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6512,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,Z7080,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5086,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z5714,Z1822,Z1822⟩,⟨Z2645,(R (R (R Z6720 u6 6) u68 68) u70 70),Z2645,Z2645⟩,⟨Z3620,(R Z7354 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R Z1200 u85 85),Z5203,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),Z5859,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R Z6862 u68 68),Z2958,Z2958⟩,⟨Z3825,(R Z7515 u82 82),Z3825,Z3825⟩⟩,⟨⟨Z1412,Z5337,Z1412,Z1412⟩,⟨Z2235,Z6152,Z2235,Z2235⟩,⟨Z3158,(R (R Z6965 u6 6) u70 70),Z3158,Z3158⟩,⟨Z4387,Z7630,Z4387,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4615,Z7726,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1474 21),Z5380,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2279 112),Z6290,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,(R (R (R Z6999 u6 6) u70 70) u98 98),Z3224,Z3224⟩⟩,⟨⟨Z632,Z4932,Z7840,Z632⟩,⟨(R u32 Z1635 32),Z5574,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2430 112),Z6576,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7122,Z3452,Z3452⟩⟩,⟨⟨(R u115 Z980 115),Z5136,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5748,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2754,(R Z6766 u68 68),Z2754,Z2754⟩,⟨Z3672,Z7394,Z3672,Z3672⟩⟩,⟨⟨Z1254,Z5258,Z1254,Z1254⟩,⟨Z2083,(R Z6008 u68 68),Z2083,Z2083⟩,⟨Z3018,(R (R Z6899 u6 6) u70 70),Z3018,Z3018⟩,⟨Z3862,(R Z7539 u82 82),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z353,Z4752,(R Z7747 u98 98),Z353⟩,⟨(R Z1514 u85 85),Z5412,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2328,(R Z6360 u82 82),Z2328,Z2328⟩,⟨Z3264,(R (R Z7015 u6 6) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5019,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1653 96),Z5658,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),Z6628,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,Z7151,Z3501,Z3501⟩⟩,⟨⟨(R u21 Z1050 21),Z5155,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6798 u68 68) u82 82),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3715,Z7435,Z3715,Z3715⟩⟩,⟨⟨(R u74 Z1343 74),Z5286,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2166 74),(R (R Z6070 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3054,(R (R (R Z6932 u6 6) u70 70) u82 82),Z3054,Z3054⟩,⟨Z3880,(R Z7564 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z4796,Z7771,(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1548 96),Z5521,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨Z3324,(R (R Z7036 u6 6) u70 70),Z3324,Z3324⟩⟩,⟨⟨Z763,Z5068,Z763,Z763⟩,⟨(R Z1786 u51 51),Z5693,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6692,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3561,(R Z7312 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1161 21),Z5184,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2015,Z5834,Z2015,Z2015⟩,⟨Z2864,(R Z6837 u68 68),Z2864,Z2864⟩,⟨Z3771,Z7482,Z3771,Z3771⟩⟩,⟨⟨Z1388,Z5306,Z1388,Z1388⟩,⟨Z2211,(R Z6116 u82 82),Z2211,Z2211⟩,⟨Z3121,(R (R (R Z6951 u6 6) u70 70) u82 82),Z3121,Z3121⟩,⟨Z4219,Z7604,Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4885,Z7800,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z5544,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6532,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R (R Z7085 u82 82) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5100,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6724 u6 6) u68 68) u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3637,(R Z7361 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z5869,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6867 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3829,(R (R Z7523 u82 82) u98 98),Z3829,Z3829⟩⟩,⟨⟨(R u32 Z1424 32),Z5353,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2239,Z6164,Z2239,Z2239⟩,⟨Z3168,(R (R Z6969 u6 6) u70 70),Z3168,Z3168⟩,⟨Z4403,(R Z7690 u98 98),Z4403,Z4403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4423,Z7697,Z158⟩,⟨(R u32 Z1432 32),Z5362,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6264,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R (R Z6985 u6 6) u70 70),Z3182,Z3182⟩⟩,⟨⟨Z565,Z4904,Z7807,Z565⟩,⟨(R u96 Z1604 96),Z5560,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z6543 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,(R Z7091 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5110,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5731,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u115 Z2663 115),(R (R (R Z6729 u6 6) u68 68) u70 70),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3645,Z7376,Z3645,Z3645⟩⟩,⟨⟨(R u32 Z1221 32),Z5229,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5938,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R (R Z6886 u6 6) u70 70),Z2988,Z2988⟩,⟨Z3847,(R (R Z7528 u82 82) u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z315,Z4711,(R Z7735 u98 98),Z315⟩,⟨(R u21 Z1484 21),Z5394,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨Z3236,(R (R Z7004 u6 6) u70 70),Z3236,Z3236⟩⟩,⟨⟨(R Z640 u9 9),Z4971,Z7851,(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),Z5580,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6586,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,(R Z7131 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z999,Z5142,Z999,Z999⟩,⟨Z1924,Z5761,Z1924,Z1924⟩,⟨Z2780,(R Z6775 u68 68),Z2780,Z2780⟩,⟨Z3697,(R Z7404 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z1281,Z5265,Z1281,Z1281⟩,⟨Z2110,(R Z6024 u68 68),Z2110,Z2110⟩,⟨Z3031,(R (R Z6921 u6 6) u70 70),Z3031,Z3031⟩,⟨Z3869,(R Z7546 u82 82),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4764,(R Z7752 u98 98),(R Z379 u6 6)⟩,⟨(R u32 Z1521 32),Z5417,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2334,(R Z6376 u82 82),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7020 u6 6) u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5040,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5669,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),Z6652,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3519,Z7162,Z3519,Z3519⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5168,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1993,Z5787,Z1993,Z1993⟩,⟨(R u115 Z2820 115),(R (R Z6805 u68 68) u82 82),(R u115 Z2820 115),(R u115 Z2820 115)⟩,⟨Z3756,Z7443,Z3756,Z3756⟩⟩,⟨⟨Z1364,Z5292,Z1364,Z1364⟩,⟨(R Z2183 u98 98),(R (R Z6080 u6 6) u70 70),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3081,(R (R Z6938 u6 6) u70 70),Z3081,Z3081⟩,⟨Z3885,Z7585,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z518,Z4847,Z7784,Z518⟩,⟨Z1572,Z5530,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6440,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z7064,Z3331,Z3331⟩⟩,⟨⟨Z771,Z5076,Z771,Z771⟩,⟨Z1796,Z5703,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6710,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3613,(R Z7322 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z2024,Z5842,Z2024,Z2024⟩,⟨Z2879,(R (R Z6846 u68 68) u98 98),Z2879,Z2879⟩,⟨Z3799,(R Z7493 u82 82),Z3799,Z3799⟩⟩,⟨⟨Z1402,Z5329,Z1402,Z1402⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨Z3141,(R (R (R Z6957 u6 6) u70 70) u82 82),Z3141,Z3141⟩,⟨Z4315,Z7610,Z4315,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4511,Z7703,(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1446 96),Z5368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6274,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3206,(R (R Z6990 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z595 74),Z4915,Z7816,(R u74 Z595 74)⟩,⟨(R u96 Z1608 96),Z5564,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z6549 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7099,Z3437,Z3437⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5116,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1875,Z5740,Z1875,Z1875⟩,⟨Z2673,(R (R Z6738 u68 68) u98 98),Z2673,Z2673⟩,⟨Z3658,Z7381,Z3658,Z3658⟩⟩,⟨⟨(R u96 Z1236 96),Z5242,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R Z5972 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z6891 u6 6) u70 70) u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3855,(R Z7532 u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4733,(R Z7740 u98 98),(R Z326 u3 3)⟩,⟨Z1499,Z5399,Z1499,Z1499⟩,⟨Z2312,Z6324,Z2312,Z2312⟩,⟨Z3252,(R (R Z7008 u6 6) u70 70),Z3252,Z3252⟩⟩,⟨⟨Z660,Z5001,Z660,Z660⟩,⟨(R u96 Z1646 96),Z5586,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z6598,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3488,(R Z7135 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R Z1037 u82 82),Z5146,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1953,Z5767,Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6779 u68 68) u82 82),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3704,Z7412,Z3704,Z3704⟩⟩,⟨⟨Z1307,Z5270,Z1307,Z1307⟩,⟨Z2136,(R (R Z6042 u6 6) u70 70),Z2136,Z2136⟩,⟨Z3035,(R (R Z6925 u6 6) u70 70),Z3035,Z3035⟩,⟨Z3873,(R Z7551 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4774,(R Z7758 u98 98),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1531 32),Z5480,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨Z3317,(R (R Z7025 u6 6) u70 70),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5681,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2481 112),Z6668,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,(R Z7293 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5174,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1997,Z5819,Z1997,Z1997⟩,⟨(R u115 Z2830 115),(R Z6810 u68 68),(R u115 Z2830 115),(R u115 Z2830 115)⟩,⟨Z3761,(R Z7448 u98 98),Z3761,Z3761⟩⟩,⟨⟨Z1376,Z5298,Z1376,Z1376⟩,⟨Z2197,(R (R Z6090 u6 6) u70 70),Z2197,Z2197⟩,⟨Z3101,(R (R Z6942 u6 6) u70 70),Z3101,Z3101⟩,⟨Z4067,(R Z7591 u98 98),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z4861,Z7792,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5536,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6500,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨Z775,Z5081,Z775,Z775⟩,⟨(R (R Z1813 u67 67) u97 97),Z5711,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R (R Z6716 u6 6) u68 68) u70 70),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3617,Z7330,Z3617,Z3617⟩⟩,⟨⟨(R Z1197 u85 85),Z5200,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,Z5854,Z2028,Z2028⟩,⟨Z2891,(R Z6854 u68 68),Z2891,Z2891⟩,⟨Z3821,(R (R Z7512 u82 82) u98 98),Z3821,Z3821⟩⟩,⟨⟨Z1409,Z5334,Z1409,Z1409⟩,⟨Z2231,Z6144,Z2231,Z2231⟩,⟨(R Z3155 u117 117),(R (R Z6962 u6 6) u70 70),(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4375,Z7621,Z4375,Z4375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4535,Z7721,(R u1 Z207 1)⟩,⟨(R u96 Z1457 96),Z5374,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6282,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R (R (R Z6994 u6 6) u70 70) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z622,Z4927,Z7827,Z622⟩,⟨(R u32 Z1631 32),Z5570,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),(R Z6564 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7118 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z967,Z5132,Z967,Z967⟩,⟨(R Z1896 u53 53),Z5745,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2748,(R Z6746 u68 68),Z2748,Z2748⟩,⟨Z3665,Z7389,Z3665,Z3665⟩⟩,⟨⟨(R u96 Z1244 96),Z5252,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z5994 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,(R (R Z6895 u6 6) u70 70),Z3005,Z3005⟩,⟨Z3859,(R Z7536 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4745,(R Z7744 u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨Z1508,Z5405,Z1508,Z1508⟩,⟨Z2317,Z6340,Z2317,Z2317⟩,⟨Z3260,(R (R Z7012 u6 6) u70 70),Z3260,Z3260⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5014,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),Z5653,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),Z6612,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3496,Z7146,Z3496,Z3496⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5151,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z1974 u70 70),Z5774,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2796,(R (R Z6793 u68 68) u82 82),Z2796,Z2796⟩,⟨Z3710,Z7421,Z3710,Z3710⟩⟩,⟨⟨Z1337,Z5274,Z1337,Z1337⟩,⟨(R Z2159 u10 10),(R (R Z6058 u6 6) u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u115 Z3045 115),(R (R Z6929 u6 6) u70 70),(R u115 Z3045 115),(R u115 Z3045 115)⟩,⟨Z3877,(R Z7556 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z4791,(R Z7765 u98 98),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1535 32),Z5505,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R Z6412 u98 98),Z2343,Z2343⟩,⟨Z3321,(R (R Z7033 u6 6) u70 70),Z3321,Z3321⟩⟩,⟨⟨Z748,Z5065,Z748,Z748⟩,⟨(R (R Z1737 u2 2) u50 50),Z5689,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2485 112),Z6684,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3555,(R Z7307 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z1155,Z5181,Z1155,Z1155⟩,⟨Z2007,Z5828,Z2007,Z2007⟩,⟨(R Z2837 u117 117),(R (R Z6829 u68 68) u98 98),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3765,Z7455,Z3765,Z3765⟩⟩,⟨⟨Z1383,Z5303,Z1383,Z1383⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z3108,(R (R (R Z6948 u6 6) u70 70) u82 82),Z3108,Z3108⟩,⟨Z4171,(R Z7595 u98 98),Z4171,Z4171⟩⟩⟩,⟨⟨⟨Z545,Z4865,Z7797,Z545⟩,⟨(R u32 Z1580 32),Z5540,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6516,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,Z7081,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5087,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1824,Z5716,Z1824,Z1824⟩,⟨Z2646,(R (R (R (R Z6721 u6 6) u68 68) u70 70) u98 98),Z2646,Z2646⟩,⟨Z3632,(R Z7355 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z1201,Z5204,Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z5861,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R Z6863 u68 68),Z2959,Z2959⟩,⟨Z3826,(R Z7516 u82 82),Z3826,Z3826⟩⟩,⟨⟨(R u32 Z1418 32),Z5338,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3163,(R (R Z6966 u6 6) u70 70),Z3163,Z3163⟩,⟨Z4391,Z7632,Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨Z300,Z4619,Z7728,Z300⟩,⟨Z1476,Z5381,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z6292,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3228,(R (R (R Z7000 u6 6) u70 70) u98 98),Z3228,Z3228⟩⟩,⟨⟨Z633,Z4935,Z7842,Z633⟩,⟨(R u32 Z1636 32),Z5575,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6578,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5137,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5749,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6769 u68 68) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3675,Z7396,Z3675,Z3675⟩⟩,⟨⟨Z1255,Z5260,Z1255,Z1255⟩,⟨(R Z2104 u57 57),(R Z6012 u68 68),(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6900 u6 6) u70 70),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3863,(R Z7540 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z360,Z4757,(R Z7748 u98 98),Z360⟩,⟨Z1515,Z5413,Z1515,Z1515⟩,⟨Z2329,(R Z6368 u82 82),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7016 u6 6) u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z703 74),Z5029,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1654 96),Z5659,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),Z6632,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3503,Z7155,Z3503,Z3503⟩⟩,⟨⟨(R u21 Z1056 21),Z5160,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1978,Z5780,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6799 u68 68) u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3716,Z7439,Z3716,Z3716⟩⟩,⟨⟨(R u74 Z1352 74),Z5287,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),(R (R Z6072 u6 6) u70 70),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3075,(R (R Z6933 u6 6) u70 70),Z3075,Z3075⟩,⟨Z3881,(R Z7578 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4797,Z7775,(R u74 Z504 74)⟩,⟨(R u96 Z1549 96),Z5524,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3325,Z7053,Z3325,Z3325⟩⟩,⟨⟨Z764,Z5069,Z764,Z764⟩,⟨(R Z1787 u3 3),Z5694,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6696,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3566,(R Z7313 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1163 21),Z5185,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨Z2865,(R Z6838 u68 68),Z2865,Z2865⟩,⟨Z3773,Z7487,Z3773,Z3773⟩⟩,⟨⟨Z1389,Z5308,Z1389,Z1389⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z6952 u6 6) u70 70) u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,⟨Z4223,Z7605,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z4887,Z7801,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),Z5547,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z6534 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7086 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5104,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,Z5727,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6725 u6 6) u68 68) u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3639,Z7362,Z3639,Z3639⟩⟩,⟨⟨(R u32 Z1212 32),Z5217,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z5870,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6871 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3830,(R (R Z7524 u82 82) u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u32 Z1425 32),Z5356,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,Z6168,Z2240,Z2240⟩,⟨Z3175,(R (R Z6970 u6 6) u70 70),Z3175,Z3175⟩,⟨Z4407,(R Z7691 u98 98),Z4407,Z4407⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4487,Z7698,Z159⟩,⟨(R u96 Z1440 96),Z5363,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6268,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R (R Z6987 u6 6) u70 70),Z3184,Z3184⟩⟩,⟨⟨(R Z588 u10 10),Z4909,Z7809,(R Z588 u10 10)⟩,⟨(R u96 Z1605 96),Z5561,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z6544 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R Z7093 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5111,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u68 68),Z5733,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u115 Z2664 115),(R (R (R Z6730 u6 6) u68 68) u70 70),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩,⟨⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5943,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R (R (R Z6887 u6 6) u70 70) u82 82),Z2991,Z2991⟩,⟨Z3848,(R (R Z7529 u82 82) u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z320,Z4715,(R Z7736 u98 98),Z320⟩,⟨Z1485,Z5395,Z1485,Z1485⟩,⟨Z2305,Z6316,Z2305,Z2305⟩,⟨Z3248,(R (R Z7005 u6 6) u70 70),Z3248,Z3248⟩⟩,⟨⟨(R Z643 u9 9),Z4992,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),Z5581,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6588,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R Z7132 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z1005,Z5143,Z1005,Z1005⟩,⟨Z1930,Z5764,Z1930,Z1930⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6776 u68 68),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3699,(R Z7405 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5266,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6026 u68 68),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3032,(R (R (R Z6922 u6 6) u70 70) u98 98),Z3032,Z3032⟩,⟨Z3870,(R Z7548 u82 82),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z389,Z4766,(R Z7753 u98 98),Z389⟩,⟨(R u32 Z1522 32),Z5459,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,(R Z6378 u82 82),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7021 u6 6) u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5043,Z736,Z736⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5670,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2478 112),Z6656,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3521,Z7168,Z3521,Z3521⟩⟩,⟨⟨Z1095,Z5170,Z1095,Z1095⟩,⟨Z1994,Z5788,Z1994,Z1994⟩,⟨Z2821,(R Z6807 u68 68),Z2821,Z2821⟩,⟨Z3758,(R Z7444 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z1371,Z5293,Z1371,Z1371⟩,⟨Z2189,(R (R Z6084 u6 6) u70 70),Z2189,Z2189⟩,⟨Z3092,(R (R Z6939 u6 6) u70 70),Z3092,Z3092⟩,⟨Z3886,(R Z7588 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z519,Z4848,Z7785,Z519⟩,⟨(R u32 Z1573 32),Z5531,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6444,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7066,Z3333,Z3333⟩⟩,⟨⟨Z772,Z5077,Z772,Z772⟩,⟨(R u115 Z1797 115),Z5704,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6712,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3614,Z7323,Z3614,Z3614⟩⟩,⟨⟨Z1191,Z5194,Z1191,Z1191⟩,⟨Z2025,Z5848,Z2025,Z2025⟩,⟨Z2887,(R (R Z6847 u68 68) u98 98),Z2887,Z2887⟩,⟨Z3800,(R Z7494 u82 82),Z3800,Z3800⟩⟩,⟨⟨Z1403,Z5330,Z1403,Z1403⟩,⟨Z2228,Z6136,Z2228,Z2228⟩,⟨Z3147,(R (R (R Z6958 u6 6) u70 70) u82 82),Z3147,Z3147⟩,⟨Z4335,Z7611,Z4335,Z4335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4519,Z7704,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),Z5369,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6276,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R (R Z6991 u6 6) u70 70),Z3207,Z3207⟩⟩,⟨⟨(R Z616 u68 68),Z4916,Z7817,(R Z616 u68 68)⟩,⟨(R u32 Z1628 32),Z5565,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z6552 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7103,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5122,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1880,Z5742,Z1880,Z1880⟩,⟨Z2674,(R Z6740 u68 68),Z2674,Z2674⟩,⟨Z3660,Z7384,Z3660,Z3660⟩⟩,⟨⟨(R u96 Z1238 96),Z5247,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z5978 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6892 u6 6) u70 70),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3856,(R Z7533 u82 82),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z346,Z4741,(R Z7741 u98 98),Z346⟩,⟨Z1502,Z5401,Z1502,Z1502⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨Z3253,(R (R Z7009 u6 6) u70 70),Z3253,Z3253⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5007,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z5597,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),Z6600,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3489,(R Z7136 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5147,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z1958,Z5768,Z1958,Z1958⟩,⟨(R Z2786 u114 114),(R Z6780 u68 68),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3706,(R Z7413 u98 98),Z3706,Z3706⟩⟩,⟨⟨Z1316,Z5271,Z1316,Z1316⟩,⟨Z2141,(R (R Z6044 u6 6) u70 70),Z2141,Z2141⟩,⟨(R u115 Z3042 115),(R (R Z6926 u6 6) u70 70),(R u115 Z3042 115),(R u115 Z3042 115)⟩,⟨Z3874,(R Z7553 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z4779,(R Z7759 u98 98),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1532 32),Z5484,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,(R Z6409 u98 98),Z2340,Z2340⟩,⟨Z3318,(R (R Z7026 u6 6) u70 70),Z3318,Z3318⟩⟩,⟨⟨Z740,Z5059,Z740,Z740⟩,⟨(R Z1734 u2 2),Z5683,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2482 112),Z6670,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3536,Z7303,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5177,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨(R u115 Z2831 115),(R Z6811 u68 68),(R u115 Z2831 115),(R u115 Z2831 115)⟩,⟨Z3762,(R Z7449 u98 98),Z3762,Z3762⟩⟩,⟨⟨Z1378,Z5299,Z1378,Z1378⟩,⟨Z2200,(R (R Z6092 u6 6) u70 70),Z2200,Z2200⟩,⟨Z3103,(R (R Z6944 u6 6) u70 70),Z3103,Z3103⟩,⟨Z4123,(R Z7592 u98 98),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4862,Z7793,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5537,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6504,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z7071,Z3341,Z3341⟩⟩,⟨⟨Z777,Z5082,Z777,Z777⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u115 Z2626 115),(R (R (R (R Z6717 u6 6) u68 68) u70 70) u82 82),(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3618,(R Z7343 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R Z1198 u85 85),Z5201,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2029,Z5857,Z2029,Z2029⟩,⟨Z2892,(R Z6855 u68 68),Z2892,Z2892⟩,⟨Z3823,(R Z7513 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z1410,Z5335,Z1410,Z1410⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6963 u6 6) u70 70),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,⟨Z4379,Z7625,Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4551,Z7722,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1458 96),Z5376,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6284,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R (R (R Z6996 u6 6) u70 70) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z627,Z4929,Z7838,Z627⟩,⟨(R u32 Z1632 32),Z5571,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z6572,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z7120,Z3447,Z3447⟩⟩,⟨⟨(R u115 Z969 115),Z5133,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R Z1897 u53 53),Z5746,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2749,(R Z6747 u68 68),Z2749,Z2749⟩,⟨Z3668,Z7392,Z3668,Z3668⟩⟩,⟨⟨(R u96 Z1245 96),Z5253,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R Z5996 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R (R Z6897 u6 6) u70 70),Z3006,Z3006⟩,⟨Z3860,(R Z7537 u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4749,(R Z7745 u98 98),(R Z351 u67 67)⟩,⟨Z1511,Z5406,Z1511,Z1511⟩,⟨Z2326,Z6344,Z2326,Z2326⟩,⟨Z3261,(R (R Z7013 u6 6) u70 70),Z3261,Z3261⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5015,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1651 96),Z5655,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2469 48),Z6616,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,Z7148,Z3498,Z3498⟩⟩,⟨⟨(R u21 Z1044 21),Z5152,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5775,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2797,(R (R (R Z6796 u68 68) u82 82) u98 98),Z2797,Z2797⟩,⟨Z3712,Z7422,Z3712,Z3712⟩⟩,⟨⟨(R u74 Z1339 74),Z5275,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2162 u10 10),(R (R (R Z6062 u6 6) u70 70) u98 98),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3048 u121 121),(R (R Z6930 u6 6) u70 70),(R Z3048 u121 121),(R Z3048 u121 121)⟩,⟨Z3878,(R Z7561 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4793,(R Z7768 u98 98),(R u74 Z501 74)⟩,⟨(R u96 Z1546 96),Z5508,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨Z3322,(R (R Z7034 u6 6) u70 70),Z3322,Z3322⟩⟩,⟨⟨Z749,Z5066,Z749,Z749⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6686,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3559,(R Z7309 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1159 21),Z5182,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2010,Z5832,Z2010,Z2010⟩,⟨Z2840,(R Z6832 u68 68),Z2840,Z2840⟩,⟨Z3767,Z7460,Z3767,Z3767⟩⟩,⟨⟨Z1385,Z5304,Z1385,Z1385⟩,⟨Z2205,Z6112,Z2205,Z2205⟩,⟨Z3109,(R (R (R (R Z6949 u6 6) u70 70) u82 82) u98 98),Z3109,Z3109⟩,⟨Z4199,(R Z7596 u98 98),Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z548,Z4866,Z7798,Z548⟩,⟨(R u32 Z1581 32),Z5541,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6520,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R Z7082 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5091,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1826,Z5720,Z1826,Z1826⟩,⟨Z2647,(R (R (R Z6722 u6 6) u68 68) u70 70),Z2647,Z2647⟩,⟨Z3633,(R Z7358 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u32 Z1206 32),Z5205,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5862,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,(R Z6864 u68 68),Z2962,Z2962⟩,⟨Z3827,(R Z7518 u82 82),Z3827,Z3827⟩⟩,⟨⟨(R u32 Z1419 32),Z5339,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨Z3165,(R (R Z6967 u6 6) u70 70),Z3165,Z3165⟩,⟨Z4395,(R Z7688 u98 98),Z4395,Z4395⟩⟩⟩⟩,⟨⟨⟨⟨Z308,Z4635,Z7731,Z308⟩,⟨(R u21 Z1480 21),Z5390,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2281 112),Z6298,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3233,(R (R Z7001 u6 6) u70 70),Z3233,Z3233⟩⟩,⟨⟨Z634,Z4936,Z7843,Z634⟩,⟨(R u32 Z1638 32),Z5576,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z6580,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z7128 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z989,Z5138,Z989,Z989⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5750,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2774,(R Z6771 u68 68),Z2774,Z2774⟩,⟨Z3679,(R Z7398 u82 82),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5262,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6014 u68 68),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6917 u6 6) u70 70),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3864,(R Z7542 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z372,Z4758,(R Z7749 u98 98),Z372⟩,⟨(R Z1516 u85 85),Z5414,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2330,(R Z6372 u82 82),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7017 u6 6) u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z704 74),Z5032,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1655 96),Z5660,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),Z6636,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,Z7157,Z3505,Z3505⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5165,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1983,Z5784,Z1983,Z1983⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6800 u68 68) u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3719,Z7440,Z3719,Z3719⟩⟩,⟨⟨(R Z1355 u82 82),Z5288,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u74 Z2172 74),(R (R Z6074 u6 6) u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3077,(R (R Z6935 u6 6) u70 70),Z3077,Z3077⟩,⟨Z3882,Z7579,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z4816,Z7777,(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1556 96),Z5526,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6428,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7058 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z765,Z5070,Z765,Z765⟩,⟨(R (R Z1788 u3 3) u51 51),Z5696,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6698,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3572,(R Z7314 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1164 21),Z5186,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2018,Z5837,Z2018,Z2018⟩,⟨Z2866,(R (R Z6841 u68 68) u98 98),Z2866,Z2866⟩,⟨Z3774,Z7488,Z3774,Z3774⟩⟩,⟨⟨Z1394,Z5309,Z1394,Z1394⟩,⟨Z2214,Z6120,Z2214,Z2214⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z6953 u6 6) u70 70) u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4227,Z7606,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z4892,Z7803,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),Z5548,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R Z6535 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,(R Z7087 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u98 98),Z5728,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u115 Z2659 115),(R (R (R Z6726 u6 6) u68 68) u70 70),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3641,Z7366,Z3641,Z3641⟩⟩,⟨⟨(R u32 Z1215 32),Z5224,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z5871,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6872 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3831,(R (R Z7525 u82 82) u98 98),Z3831,Z3831⟩⟩,⟨⟨(R u32 Z1426 32),Z5359,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3176,(R (R (R Z6982 u6 6) u70 70) u98 98),Z3176,Z3176⟩,⟨Z4411,(R Z7693 u98 98),Z4411,Z4411⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27991 ok27991)
