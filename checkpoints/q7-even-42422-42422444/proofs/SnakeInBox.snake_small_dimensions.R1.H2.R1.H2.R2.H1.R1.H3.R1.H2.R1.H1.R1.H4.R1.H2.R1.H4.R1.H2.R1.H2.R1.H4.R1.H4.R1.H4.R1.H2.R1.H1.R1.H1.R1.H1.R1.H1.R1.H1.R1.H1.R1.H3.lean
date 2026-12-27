import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29794 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3506545) (lf 141841429446666) (lf 141841429446666)) (node (lf 11068316686594672459788) (lf 9003083039456151584776) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448841) (lf 9076843028238220197958) (lf 5436448841) (lf 5436448841)) (lf 1974385)) (node (node (lf 7527046286980976582794) (lf 927848736091652124) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685058213) (lf 7748371183765775745046) (lf 12685058213) (lf 12685058213)) (lf 9076798002144061472918) (lf 140204310421719)) (node (node (lf 100615985504407) (lf 981894683016511560) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 137449289236506) (lf 4228341807) (lf 4228341807)) (lf 14832738461) (lf 1139544861982818492)) (node (node (lf 105014031999119) (lf 7896026211044618059816) (lf 105014031999119) (lf 105014031999119)) (node (lf 99740291233317385855918146) (lf 135253218738246) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 1117020815994978472) (lf 3309863))) (node (node (node (lf 1188972293469110281) (lf 3309947) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 34637770711055) (lf 137448349712396) (lf 34637770711055) (lf 34637770711055)) (lf 1522266157712302146) (lf 1085498367650955440)) (node (node (lf 113809185431691) (lf 1134993975838007326) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292311) (lf 108861718052886) (lf 12819292311) (lf 12819292311)) (lf 16711884953) (lf 136905641238745)) (node (node (lf 101165338640520) (lf 1080980466318344227) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441185969646010416) (lf 108862657576996) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 14966972575) (lf 1148555359906676926)) (node (node (lf 125906229469349) (lf 9150566944242804670516) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 130857453863016) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3211591))) (node (node (node (lf 900812294652559497) (lf 783705503086960656) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1450033) (lf 127552879132686) (lf 1450033) (lf 1450033)) (lf 7852499029) (lf 1675407239156768820)) (node (node (lf 114908697059465) (lf 1080958476085649452) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 8781695096670051434518) (lf 12416622745) (lf 12416622745)) (lf 138003542139035) (lf 140204713140467)) (node (node (lf 120407194837147) (lf 7822122127965194256400) (lf 120407194837147) (lf 120407194837147)) (node (lf 47834058006599) (lf 137450094542886) (lf 47834058006599) (lf 47834058006599)) (lf 1925315) (lf 3293449)) (node (node (lf 11678318759) (lf 9224011622776840503304) (lf 11678318759) (lf 11678318759)) (node (lf 1695823) (lf 129755660517446) (lf 1695823) (lf 1695823)) (lf 130307497500845) (lf 3195219))) (node (node (node (lf 42333143965709) (lf 819738698689306648) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840467) (lf 8707773007988211138574) (lf 12550840467) (lf 12550840467)) (lf 119311441748119) (lf 9298262528114529304756)) (node (node (lf 5704687641) (lf 1116988373153112110) (lf 5704687641) (lf 5704687641)) (node (lf 1548349) (lf 111061009776666) (lf 1548349) (lf 1548349)) (lf 9224371956382669815962) (lf 2072701)) (node (node (lf 103914386186381) (lf 9371720694350722990108) (lf 103914386186381) (lf 103914386186381)) (node (lf 128107132035271) (lf 8781695105466144456742) (lf 128107132035271) (lf 128107132035271)) (lf 1621361844068098088) (lf 3326231)) (node (node (lf 101716168335497) (lf 134149546344456) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 135254024044626) (lf 113813078204559) (lf 113813078204559)) (lf 13503521126143666798638) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 84671790792716) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 9224444004624952574026) (lf 16174948559) (lf 16174948559)) (lf 13577312605488242360368)) (node (node (lf 25840603766799) (lf 1135014318951071772) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 7748380190965030502422) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 5973385289) (lf 1144050661371822262)) (node (node (lf 118209782145171) (lf 1080976068271767619) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 91270471270436) (lf 8523341879) (lf 8523341879)) (lf 6376054863) (lf 14093884494345342271550)) (node (node (lf 999903581552459926) (lf 7822230229749414133804) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 120410416455883) (lf 129755928952906) (lf 120410416455883) (lf 120410416455883)) (lf 8255283307) (lf 3408175))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524477583) (lf 82472901722126) (lf 97318524477583) (lf 97318524477583)) (lf 118211795902611) (lf 16443662547)) (node (node (lf 783713206245908618) (lf 963877533915988008) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577388695) (lf 129752439291926) (lf 16577388695) (lf 16577388695)) (lf 52232909905995) (lf 1121531562716496056)) (node (node (lf 118759605084296) (lf 1144030862041055267) (lf 118759605084296) (lf 118759605084296)) (node (lf 1548473) (lf 129753378816036) (lf 1548473) (lf 1548473)) (lf 1827033) (lf 3219847)) (node (node (lf 810742502202318980) (lf 8855392028460266979400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323595) (lf 130857722298476) (lf 130306155323595) (lf 130306155323595)) (lf 62129722466349) (lf 3342663))) (node (node (node (lf 5033271307) (lf 927820693310300176) (lf 5033271307) (lf 5033271307)) (node (lf 11879702697) (lf 135249460641806) (lf 11879702697) (lf 11879702697)) (lf 120960776315090) (lf 139104933028021)) (node (node (lf 936828446616682632) (lf 1144008871808360492) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16711622809) (lf 9076870023447705403414) (lf 16711622809) (lf 16711622809)) (lf 138003676356811) (lf 139105067229371)) (node (node (lf 120407194820747) (lf 6198817661073102192664) (lf 120407194820747) (lf 120407194820747)) (node (lf 118211393167559) (lf 127554489745446) (lf 118211393167559) (lf 118211393167559)) (lf 16443580645) (lf 3211535)) (node (node (lf 22542605918217) (lf 84671522357256) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 137452242026566) (lf 43435743043599) (lf 43435743043599)) (lf 8855504637150434525356) (lf 3342675))) (node (node (node (lf 9887797121270329483274) (lf 954846689523687448) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102266796671122) (lf 9003083042754686468110) (lf 102266796671122) (lf 102266796671122)) (lf 122609976631495) (lf 69827109511223)) (node (node (lf 151738242203672) (lf 954862082686615587) (lf 151738242203672) (lf 151738242203672)) (node (lf 12685107381) (lf 130852219371546) (lf 12685107381) (lf 12685107381)) (lf 6241820749) (lf 14020088509751603462204)) (node (node (lf 120956816408716) (lf 9150539909450900865052) (lf 120956816408716) (lf 120956816408716)) (node (lf 128106595147913) (lf 1900648) (lf 128106595147913) (lf 128106595147913)) (lf 132506789388489) (lf 3375389)) (node (node (lf 128104984289445) (lf 111059801817096) (lf 128104984289445) (lf 128104984289445)) (node (lf 131406606491847) (lf 135255500439656) (lf 131406606491847) (lf 131406606491847)) (lf 132507192090799) (lf 3342691)))) (node (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 91268860657676) (lf 130304812884109) (lf 130304812884109)) (lf 14027432081) (lf 132507192074417)) (node (node (lf 43432789794827) (lf 810734798842003486) (lf 43432789794827) (lf 43432789794827)) (node (lf 11437260579666835849238) (lf 111060741341206) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14564384969) (lf 2039929)) (node (node (lf 963870386017198226) (lf 954876383787122766) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325179) (lf 111061680865316) (lf 17114325179) (lf 17114325179)) (lf 14967070935) (lf 140204578824415)) (node (node (lf 319523) (lf 9298086850338686091310) (lf 319523) (lf 319523)) (node (lf 120410282221707) (lf 137452510462026) (lf 120410282221707) (lf 120410282221707)) (lf 8255266891) (lf 3359035))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458746023) (lf 84671925010446) (lf 131404458746023) (lf 131404458746023)) (lf 8043744303020015894674) (lf 2023667)) (node (node (lf 927837191354310794) (lf 1134999473395925027) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9076653869361651826838) (lf 137449020801046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 67626072694811) (lf 69827377979483)) (node (node (lf 50029725442059) (lf 1135039055815114787) (lf 50029725442059) (lf 50029725442059)) (node (lf 1597507) (lf 108862791794726) (lf 1597507) (lf 1597507)) (lf 1777873) (lf 3293443)) (node (node (lf 1026919682631049348) (lf 9150666041026793046100) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886871693) (lf 134156391448686) (lf 130305886871693) (lf 130305886871693)) (lf 13429788191944845393964) (lf 3162443))) (node (node (node (lf 9597722763) (lf 1134986279256350736) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 115458251046926) (lf 11879686289) (lf 11879686289)) (lf 1761367) (lf 139104664461525)) (node (node (lf 10403111059) (lf 927837185984806947) (lf 10403111059) (lf 10403111059)) (node (lf 12685107355) (lf 90170288537626) (lf 12685107355) (lf 12685107355)) (lf 120410684874907) (lf 140204578660539)) (node (node (lf 8043618172539944263826) (lf 8043564126041450856472) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117661570228418) (lf 135251071254566) (lf 117661570228418) (lf 117661570228418)) (lf 16443547813) (lf 3178773)) (node (node (lf 57727112224777) (lf 8560036922513145774088) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 130855440597066) (lf 114912858300615) (lf 114912858300615)) (lf 1957999) (lf 3318163))) (node (node (node (lf 112709673787525) (lf 1116976278524944408) (lf 112709673787525) (lf 112709673787525)) (node (lf 133053390700690) (lf 6051225692985136201750) (lf 133053390700690) (lf 133053390700690)) (lf 118211661586583) (lf 1684415537923153974)) (node (node (lf 47830836387863) (lf 1144014369366499382) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 108861986488346) (lf 12685058221) (lf 12685058221)) (lf 14832853205) (lf 139105067180221)) (node (node (lf 1302559) (lf 9371729702649489375262) (lf 1302559) (lf 1302559)) (node (lf 972891882211819656) (lf 2015350) (lf 972891882211819656) (lf 972891882211819656)) (lf 128108474212521) (lf 3195173)) (node (node (lf 6789194545579406164104) (lf 130851011411976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125297862) (lf 134156391448686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263) (lf 3178861)))) (node (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 115458116829196) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1728595) (lf 132507057660081)) (node (node (lf 9961593097067841052682) (lf 927848736225869854) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 101717107859607) (lf 130851950936086) (lf 101717107859607) (lf 101717107859607)) (lf 16711885013) (lf 136905775554793)) (node (node (lf 1677910025) (lf 1144027563506122819) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 130852890460196) (lf 12819226783) (lf 12819226783)) (lf 14967038159) (lf 140204310388927)) (node (node (lf 1315079681447600162) (lf 8043735278220454035508) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8043708269824413548682) (lf 134154512400466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846282987) (lf 3375425))) (node (node (node (lf 756688309946753156) (lf 711647908310794256) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176731410598) (lf 1163278) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1744981) (lf 2007157)) (node (node (lf 79724190736521) (lf 918828887084204067) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9002920917566147346454) (lf 12416639145) (lf 12416639145)) (lf 138003542139091) (lf 69827243499579)) (node (node (lf 10404368998033204142090) (lf 1135043453861691427) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630403) (lf 129753513033766) (lf 1630403) (lf 1630403)) (lf 1925349) (lf 3482023)) (node (node (lf 1324087979945549858) (lf 78074452492296) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 990906280989769868) (lf 137455329034356) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104396091597) (lf 3293515))) (node (node (node (lf 13624270987) (lf 774702701744513048) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 134149948997646) (lf 16174686353) (lf 16174686353)) (lf 65426780905495) (lf 9298276040563618513108)) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 16845889723) (lf 91269800181786) (lf 16845889723) (lf 16845889723)) (lf 8191345281055680184474) (lf 9372081034555501002938)) (node (node (lf 1286173) (lf 8043744270026546003992) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 9076689888258703278118) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3162391)) (node (node (lf 92919941079177) (lf 115457848393736) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 127557442535506) (lf 114912858267791) (lf 114912858267791)) (lf 62129856700463) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 1143997876692082712) (lf 112711552966797) (lf 112711552966797)) (node (lf 7852236853) (lf 9224065673668950442006) (lf 7852236853) (lf 7852236853)) (lf 9076798002144061571270) (lf 136905775538359)) (node (node (lf 1252047977422454807) (lf 927851487487967304) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 129752707727386) (lf 16980091053) (lf 16980091053)) (lf 14832804045) (lf 1139548161054703836)) (node (node (lf 105014032031895) (lf 7896107270340352737310) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663051) (lf 127556637229126) (lf 1663051) (lf 1663051)) (lf 136904835670185) (lf 3162407)) (node (node (lf 8560118009301034123400) (lf 8560235080896750436360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8781650092566125265038) (lf 137455329034356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374702) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 11068532865974057410596) (lf 78074720927756) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7583965201) (lf 9003056054142271029322) (lf 7583965201) (lf 7583965201)) (lf 62129856946281)) (node (node (lf 7527046286980775231620) (lf 954848888546943004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443220149) (lf 91269531746326) (lf 16443220149) (lf 16443220149)) (lf 9076798001593970114710) (lf 140204310421687)) (node (node (lf 118208171548823) (lf 1080973874818842696) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 8707773014585280905242) (lf 8523341883) (lf 8523341883)) (lf 16980353181) (lf 2089087)) (node (node (lf 122606218043535) (lf 7822320299542938452008) (lf 122606218043535) (lf 122606218043535)) (node (lf 99740291179273090748661770) (lf 137452242026566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1117024664621220008) (lf 3326247))) (node (node (node (lf 1188989885655154697) (lf 3342715) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 61026049777679) (lf 108861046964236) (lf 61026049777679) (lf 61026049777679)) (lf 1522266157846519874) (lf 1085497268139327664)) (node (node (lf 113810124972175) (lf 1144001175226966046) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577454263) (lf 111060741341206) (lf 16577454263) (lf 16577454263)) (lf 9150562459341049888920) (lf 1121531563521933528)) (node (node (lf 118757524684936) (lf 1117009263874179107) (lf 118757524684936) (lf 118757524684936)) (node (lf 1564861) (lf 111061680865316) (lf 1564861) (lf 1564861)) (lf 17114587295) (lf 1148553160883421374)) (node (node (lf 125905424130181) (lf 9298140896832749518900) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928820162635) (lf 134155988795496) (lf 59928820162635) (lf 59928820162635)) (lf 68726792478765) (lf 3227975))) (node (node (node (lf 1138699) (lf 783705504496336912) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 129751902421006) (lf 3288719405) (lf 3288719405)) (lf 12544308438262711230546) (lf 1675405039931916340)) (node (node (lf 97316510998665) (lf 1116987273641295907) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 9076843001849941131286) (lf 16711622837) (lf 16711622837)) (lf 122610245066955) (lf 140204713140459)) (node (node (lf 120407060603027) (lf 7822194185559232315408) (lf 120407060603027) (lf 120407060603027)) (node (lf 1468216364308684866) (lf 108862791794726) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1990851) (lf 3326217)) (node (node (lf 12215189671) (lf 82472499068936) (lf 12215189671) (lf 12215189671)) (node (lf 44535523106831) (lf 130855172161606) (lf 44535523106831) (lf 44535523106831)) (lf 139104127393965) (lf 3227987))) (node (node (node (lf 42334217707533) (lf 837753097467224088) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936851) (lf 9224281842053018107918) (lf 16308936851) (lf 16308936851)) (lf 135804250415303) (lf 9298276040562678857908)) (node (node (lf 5704687645) (lf 1135002771931029550) (lf 5704687645) (lf 5704687645)) (node (lf 4094124077) (lf 115459056353306) (lf 4094124077) (lf 4094124077)) (lf 1810525) (lf 68727732084845)) (node (node (lf 121506572230797) (lf 6862999529118679597084) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614601) (lf 1622086) (lf 114912455614601) (lf 114912455614601)) (lf 1621357445551554600) (lf 3244315)) (node (node (lf 128105521160359) (lf 135249057988616) (lf 128105521160359) (lf 128105521160359)) (node (lf 131406606491851) (lf 137453047332946) (lf 131406606491851) (lf 131406606491851)) (lf 13503584177088541343790) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 90169349013516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448465) (lf 9224444023316650246252) (lf 14027448465) (lf 14027448465)) (lf 132507192107241)) (node (node (lf 43432789811215) (lf 1144000075715338268) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9076545764274534137878) (lf 1499191) (lf 1499191)) (lf 8120901717) (lf 1117028513516011702)) (node (node (lf 118209782210711) (lf 1135019264605519907) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325111) (lf 8781397866791225835556) (lf 12819325111) (lf 12819325111)) (lf 8523604055) (lf 140204578889967)) (node (node (lf 999903581552459918) (lf 7822338316140471222316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 129206509478091) (lf 130855440597066) (lf 129206509478091) (lf 129206509478091)) (lf 7315742795) (lf 3457327))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403519221927) (lf 8781325797102559870990) (lf 131403519221927) (lf 131403519221927)) (lf 133605361377491) (lf 2007283)) (node (node (lf 927828394321764490) (lf 1080956277062172707) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642742935) (lf 130851950936086) (lf 105015642742935) (lf 105015642742935)) (lf 67626341195803) (lf 1121530463204868280)) (node (node (lf 1269787) (lf 1144030862041055299) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 134151425392676) (lf 1548465) (lf 1548465)) (lf 1827025) (lf 3227907)) (node (node (lf 1026919682631073957) (lf 9150539933640156676168) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912724082829) (lf 134156257230956) (lf 114912724082829) (lf 114912724082829)) (lf 68726792233005) (lf 3408201))) (node (node (node (lf 1812062219) (lf 927848735286345744) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 137448483930126) (lf 11879702673) (lf 11879702673)) (lf 134154915848402) (lf 136905641205973)) (node (node (lf 936845489248256140) (lf 900815587818102830) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1531963) (lf 9224443976037650251798) (lf 1531963) (lf 1531963)) (lf 122610245001371) (lf 139105067163835)) (node (node (lf 120409073901723) (lf 6715371531134182948888) (lf 120409073901723) (lf 120409073901723)) (node (lf 963883583378350274) (lf 129753513033766) (lf 963883583378350274) (lf 963883583378350274)) (lf 15638241445) (lf 3244303)) (node (node (lf 57727112241189) (lf 90169080578056) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556239) (lf 115462277578826) (lf 61028197556239) (lf 61028197556239)) (lf 9298240007368015970476) (lf 3391829))) (node (node (node (lf 9887797121271134789642) (lf 963853888912646168) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 133053390700724) (lf 9076870019049658892302) (lf 133053390700724) (lf 133053390700724)) (lf 135804653068499) (lf 66528440148023)) (node (node (lf 151738242203676) (lf 954863182198259747) (lf 151738242203676) (lf 151738242203676)) (node (lf 12685107373) (lf 134150754304026) (lf 12685107373) (lf 12685107373)) (lf 8389369941) (lf 139105067245805)) (node (node (lf 120958896808090) (lf 6715371534432717832222) (lf 120958896808090) (lf 120958896808090)) (node (lf 128107132035209) (lf 1933420) (lf 128107132035209) (lf 128107132035209)) (lf 132506789388457) (lf 3490077)) (node (node (lf 101716168319113) (lf 115457848393736) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439662223) (lf 137454523727976) (lf 122609439662223) (lf 122609439662223)) (lf 140203907735759) (lf 3178857)))) (node (node (node (node (lf 11074084997) (lf 3309943) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 1146892) (lf 846773498580074636) (lf 846773498580074636)) (lf 16174948553) (lf 132507191877809)) (node (node (lf 43433863536651) (lf 918821190502998046) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639143) (lf 115458787917846) (lf 12416639143) (lf 12416639143)) (lf 16711885015) (lf 66528440393833)) (node (node (lf 963870386419859607) (lf 981897981551394894) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292335) (lf 115459727441956) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 140204578824383)) (node (node (lf 1351717) (lf 7896161322331974303790) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 127557442535506) (lf 129207314800843) (lf 129207314800843)) (lf 16040960235) (lf 3391803))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384938639) (lf 90169483231246) (lf 131403384938639) (lf 131403384938639)) (lf 8929188018558074372242) (lf 16846315731)) (node (node (lf 1187857) (lf 1135014319756378152) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 7453376400973216923670) (lf 3825655849) (lf 3825655849)) (lf 67626072629275) (lf 68727732002907)) (node (node (lf 50031738724379) (lf 1135039055815114819) (lf 50031738724379) (lf 50031738724379)) (node (lf 581699) (lf 111061815083046) (lf 581699) (lf 581699)) (lf 122060556402896) (lf 3318163)) (node (node (lf 1368103) (lf 9298239996915272777818) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 135255903092846) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873069) (lf 3195211))) (node (node (node (lf 10403029131) (lf 1135014318145765392) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 127552879132686) (lf 16174686381) (lf 16174686381)) (lf 65426781003847) (lf 139104664461493)) (node (node (lf 1237139) (lf 927837185984978990) (lf 1237139) (lf 1237139)) (node (lf 16845873339) (lf 90170288537626) (lf 16845873339) (lf 16845873339)) (lf 138003407855771) (lf 138004481663163)) (node (node (lf 8043618172539944263818) (lf 9371729699350954491928) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 7453376409769309945894) (lf 1646665) (lf 1646665)) (lf 1099008067021611172) (lf 3277077)) (node (node (lf 89462576903014139050622984) (lf 8781397851398063046664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131405666967755) (lf 134153975529546) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574827) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 1134990677302861848) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 84672461881366) (lf 1482805) (lf 1482805)) (lf 135804116164759) (lf 1684412239320891446)) (node (node (lf 47832447000599) (lf 954865381221548067) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 111061009776666) (lf 12685058205) (lf 12685058205)) (lf 14832853197) (lf 139105067049149)) (node (node (lf 17044242358287) (lf 6862999530218191224862) (lf 17044242358287) (lf 17044242358287)) (node (lf 1044949476249747592) (lf 2048122) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905372803273) (lf 3260709)) (node (node (lf 8560118009301034123428) (lf 134149546344456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8191291231262545068174) (lf 135255903092846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773485231) (lf 3244397)))) (node (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877763625100) (lf 130851279847436) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 50033618231379) (lf 1085498367919587536)) (node (node (lf 9961593105863934074890) (lf 954849988058570782) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135802102669479) (lf 134150485868566) (lf 135802102669479) (lf 135802102669479)) (lf 14564368537) (lf 136905775456473)) (node (node (lf 101715094462601) (lf 963886874261880867) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 134151425392676) (lf 17114325167) (lf 17114325167)) (lf 17114587351) (lf 1148555360443678942)) (node (node (lf 99517413531813) (lf 8855392017465150701620) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634004080183119200394) (lf 135254024044626) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819) (lf 3440961))) (node (node (node (lf 900803498022609028) (lf 711647910458277904) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1071953480082833550) (lf 108861181181966) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5973385299) (lf 68727597867093)) (node (node (lf 97316511015053) (lf 918828887084392492) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 9076707893861119770646) (lf 12416639129) (lf 12416639129)) (lf 121510733439131) (lf 13946306041455445884986)) (node (node (lf 10404369013426366930954) (lf 1144050653250650147) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1663171) (lf 130853024677926) (lf 1663171) (lf 1663171)) (lf 1990885) (lf 3514795)) (node (node (lf 1324087980348203042) (lf 8781289765007005958152) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1062963875027697804) (lf 137455463252086) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 139104396091565) (lf 3342667))) (node (node (node (lf 13624369291) (lf 783709901133471768) (lf 13624369291) (lf 13624369291)) (node (lf 12550856885) (lf 135249460641806) (lf 12550856885) (lf 12550856885)) (lf 103367511432038939215151126) (lf 9298276040563618513076)) (node (node (lf 1728659) (lf 981880382318731310) (lf 1728659) (lf 1728659)) (node (lf 138001528610971) (lf 91269800181786) (lf 138001528610971) (lf 138001528610971)) (lf 9224371956933029675162) (lf 9372081034554964132026)) (node (node (lf 1946378253) (lf 9371909843336049639448) (lf 1946378253) (lf 1946378253)) (node (lf 12101532535098593321030) (lf 8781559997477323096102) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 62129453998121) (lf 3211543)) (node (node (lf 128104447402149) (lf 127552476479496) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 129756465823826) (lf 131405666967695) (lf 131405666967695)) (lf 69826438094895) (lf 3490145))) (node (node (node (lf 6346382602072256233604) (lf 774704902311346204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7852171301) (lf 90170020102166) (lf 7852171301) (lf 7852171301)) (lf 8191327264458147414166) (lf 140204444672215)) (node (node (lf 1252047979033067543) (lf 954873085252239432) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091037) (lf 130852219371546) (lf 16980091037) (lf 16980091037)) (lf 16980353237) (lf 1139548161054703804)) (node (node (lf 122606218076311) (lf 7896134291938117009438) (lf 122606218076311) (lf 122606218076311)) (node (lf 50032947060747) (lf 129755660517446) (lf 50032947060747) (lf 50032947060747)) (lf 1117024664621449416) (lf 3211559)) (node (node (lf 8560118009301034107016) (lf 8781695088973470040072) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092016033906830) (lf 137455463252086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1080995317913600174) (lf 3309935))))) (node (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 82472767504396) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 8781713139655863271498) (lf 14027448525) (lf 14027448525)) (lf 13577312605488510992432)) (node (node (lf 7527046286980976582788) (lf 954870333855924252) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443154597) (lf 91269531746326) (lf 16443154597) (lf 16443154597)) (lf 1777753) (lf 140204310192311)) (node (node (lf 118209782161559) (lf 1144024264971190339) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 9003056027753991962650) (lf 4228309039) (lf 4228309039)) (lf 6376087631) (lf 69827243729007)) (node (node (lf 855771350710796430) (lf 8855392010868080934952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99740291233316286277107722) (lf 115462277578826) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1925227) (lf 3424553))) (node (node (node (lf 1188989886728896521) (lf 3375485) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11142328850567662002190) (lf 127552744914956) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 120410953392339) (lf 16577896691)) (node (node (lf 113811198713999) (lf 774711497837576227) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282290327) (lf 115458787917846) (lf 12282290327) (lf 12282290327)) (lf 1794139) (lf 1121531563521933496)) (node (node (lf 118759605084310) (lf 1135023662652096547) (lf 118759605084310) (lf 118759605084310)) (node (lf 1564857) (lf 115459727441956) (lf 1564857) (lf 1564857)) (lf 1585318752055656528) (lf 3162371)) (node (node (lf 99517413499013) (lf 7896107283534492270646) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710733) (lf 135255500439656) (lf 59928551710733) (lf 59928551710733)) (lf 68727060930637) (lf 3260743))) (node (node (node (lf 1006739467) (lf 900799095143424016) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 130851414065166) (lf 7583703057) (lf 7583703057)) (lf 134704738771155) (lf 1675407238955171892)) (node (node (lf 114910844559497) (lf 1135001672419213347) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524441) (lf 9224416954439885979670) (lf 12416524441) (lf 12416524441)) (lf 138003676356819) (lf 140204713140443)) (node (node (lf 120407194820755) (lf 7822203192758487072784) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762355195970) (lf 111061815083046) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 133056612303042) (lf 3244301)) (node (node (lf 12215238823) (lf 82472499068936) (lf 12215238823) (lf 12215238823)) (node (lf 52232104534087) (lf 134153707094086) (lf 52232104534087) (lf 52232104534087)) (lf 9298240007368016167116) (lf 3277139))) (node (node (node (lf 42334217805837) (lf 900803493189935128) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856851) (lf 8781713106670514438158) (lf 12550856851) (lf 12550856851)) (lf 119311441649815) (lf 2023543)) (node (node (lf 151736094523416) (lf 1135014320159031342) (lf 151736094523416) (lf 151736094523416)) (node (lf 4094124061) (lf 127553684439066) (lf 4094124061) (lf 4094124061)) (lf 6241869909) (lf 14020088513050675347548)) (node (node (lf 121508719730843) (lf 8043591149838238384156) (lf 121508719730843) (lf 121508719730843)) (node (lf 128107668906183) (lf 1654858) (lf 128107668906183) (lf 128107668906183)) (lf 1621361843598065704) (lf 3277083)) (node (node (lf 128104447402121) (lf 137448081276936) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439694991) (lf 129757942218856) (lf 122609439694991) (lf 122609439694991)) (lf 13503584176538449985582) (lf 3260771)))) (node (node (node (node (lf 1597587) (lf 3211639) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 90169349013516) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432137) (lf 9224480053213180903534) (lf 14027432137) (lf 14027432137)) (lf 132507192107217)) (node (node (lf 43433863553039) (lf 783713199668355102) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 1228822) (lf 31339772698647) (lf 31339772698647)) (lf 8120901705) (lf 1144050661371592886)) (node (node (lf 819742003801809042) (lf 1135019264605519939) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325103) (lf 1343524) (lf 12819325103) (lf 12819325103)) (lf 6376054815) (lf 140204578889951)) (node (node (lf 999903581552427150) (lf 9298140892434703007788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 113813212455051) (lf 134153975529546) (lf 113813212455051) (lf 113813212455051)) (lf 8255299691) (lf 3359031))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403519221903) (lf 9076473702282449567758) (lf 131403519221903) (lf 131403519221903)) (lf 133605092909203) (lf 16846348531)) (node (node (lf 927837190414786698) (lf 1080971124227833896) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135802505322663) (lf 134150485868566) (lf 135802505322663) (lf 135802505322663)) (lf 67626072694859) (lf 2056315)) (node (node (lf 32437673631771) (lf 1144034160575987779) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 135250937036836) (lf 1515697) (lf 1515697)) (lf 1810649) (lf 3252619)) (node (node (lf 1026915284316102788) (lf 9298140910026889052236) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 130306960629963) (lf 135255768875116) (lf 130306960629963) (lf 130306960629963)) (lf 13429788193594314407980) (lf 3457353))) (node (node (node (lf 5033287691) (lf 1080943082922598416) (lf 5033287691) (lf 5033287691)) (node (lf 16174686383) (lf 108861181181966) (lf 16174686383) (lf 16174686383)) (lf 134155184283858) (lf 136905641205941)) (node (node (lf 936845489248256136) (lf 900827139535339566) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1414164371881811994) (lf 9224470997635414523926) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 138003676356763) (lf 139105067032763)) (node (node (lf 6862900449933387776138) (lf 7379454317788934766616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113263121064130) (lf 130853024677926) (lf 113263121064130) (lf 113263121064130)) (lf 16443613413) (lf 3293455)) (node (node (lf 26940786663433) (lf 90169080578056) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232104501263) (lf 127556905664586) (lf 52232104501263) (lf 52232104501263)) (lf 9298226494919463764140) (lf 3424599))) (node (node (node (lf 95117487743115) (lf 981868287690563608) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122248850) (lf 9224443971639603740686) (lf 133053122248850) (lf 133053122248850)) (lf 122609976631447) (lf 69826975031351)) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 135250265948186) (lf 12685107357) (lf 12685107357)) (lf 8389369933) (lf 139105067245789)) (node (node (lf 990895282651873420) (lf 7895963155152276619294) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107668906121) (lf 1949806) (lf 128107668906121) (lf 128107668906121)) (lf 136904835899593) (lf 3359007)) (node (node (lf 128105521160357) (lf 127552476479496) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532684431) (lf 130857722298476) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735727) (lf 3211625)))) (node (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025444) (lf 108861046964236) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14027399313) (lf 132507057856721)) (node (node (lf 43433863667727) (lf 927828389891694622) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639127) (lf 127553416003606) (lf 12416639127) (lf 12416639127)) (lf 14564384921) (lf 66528440393817)) (node (node (lf 963870386419851410) (lf 1080977167783411779) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 127554355527716) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 140204578693311)) (node (node (lf 1315075283132653602) (lf 8043735274921919152174) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 120410416439435) (lf 129756465823826) (lf 120410416439435) (lf 120410416439435)) (lf 16846266603) (lf 3473723))) (node (node (node (lf 110512261177481) (lf 684626310546522128) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 90169483231246) (lf 131404458745999) (lf 131404458745999)) (lf 8929206032956583854226) (lf 2056435)) (node (node (lf 9346855575561) (lf 1144006672785104936) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 8560199059796312801302) (lf 3825541145) (lf 3825541145)) (lf 104576584825608357357895706) (lf 68727732002875)) (node (node (lf 50031738740763) (lf 1135039060579942512) (lf 50031738740763) (lf 50031738740763)) (node (lf 614467) (lf 115459861659686) (lf 614467) (lf 614467)) (lf 876579) (lf 3326211)) (node (node (lf 30239724216359) (lf 76974940848136) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629901) (lf 137454926381166) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091621) (lf 3244363))) (node (node (node (lf 13624254603) (lf 1143993478645571600) (lf 13624254603) (lf 13624254603)) (node (lf 11879653521) (lf 129751902421006) (lf 11879653521) (lf 11879653521)) (lf 47834326425623) (lf 139104664330421)) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 8781388854094412939290) (lf 138001394393243) (lf 138001394393243)) (lf 138003407790235) (lf 9372081034555501134042)) (node (node (lf 8043618171440365453450) (lf 7822230218754297856024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 7748524314949199642662) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 3293461)) (node (node (lf 97318121824421) (lf 1114120) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300559) (lf 135253487173706) (lf 114912858300559) (lf 114912858300559)) (lf 69826572574799) (lf 3408225))) (node (node (node (lf 112711552868493) (lf 1135014318682636312) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852204085) (lf 84672461881366) (lf 7852204085) (lf 7852204085)) (lf 122609976533143) (lf 1684415537855774774)) (node (node (lf 47832447049751) (lf 1116994970222805027) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 115459056353306) (lf 16980091061) (lf 16980091061)) (lf 16980353243) (lf 139104664527037)) (node (node (lf 10551960982613777399822) (lf 8043591150937750011934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044953874296258696) (lf 111063962566726) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136905372803241) (lf 3309861)) (node (node (lf 8560081976655523119240) (lf 135249057988616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781587041621250719886) (lf 137454926381166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140203773255855) (lf 3211631)))) (node (node (node (node (lf 40134926016521) (lf 3244411) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 134149814779916) (lf 1433647) (lf 1433647)) (lf 12470404365078758056002) (lf 1085498367919587504)) (node (node (lf 9961593105864873598986) (lf 954849988058832926) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669463) (lf 135249997512726) (lf 135802102669463) (lf 135802102669463)) (lf 16711885001) (lf 136905775456441)) (node (node (lf 119307280507017) (lf 963886881576763476) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 135250937036836) (lf 17114325151) (lf 17114325151)) (lf 14967038111) (lf 1148555360443678910)) (node (node (lf 125905692598437) (lf 9150539922645040398388) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058123378647646346) (lf 137453047332946) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16846250187) (lf 3473729))) (node (node (node (lf 900812294115631236) (lf 756683904920084496) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176731410574) (lf 111060204470286) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 6241820755) (lf 68727597867061)) (node (node (lf 114908697059469) (lf 954857684640038947) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 9224281846451064619030) (lf 16711622839) (lf 16711622839)) (lf 138003542139083) (lf 13946297033705294348346)) (node (node (lf 10404369013426501148682) (lf 1144050653250650179) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1728707) (lf 134151559610406) (lf 1728707) (lf 1728707)) (lf 1876163) (lf 3178761)) (node (node (lf 100617059377319) (lf 9002650693891923230728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472097464460) (lf 111063962566726) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507057627309) (lf 3457357))) (node (node (node (lf 1155085) (lf 783709902542848024) (lf 1155085) (lf 1155085)) (node (lf 12282405011) (lf 137448483930126) (lf 12282405011) (lf 12282405011)) (lf 119311441748167) (lf 9298276040563618382004)) (node (node (lf 3557007385) (lf 1080959575597277230) (lf 3557007385) (lf 3557007385)) (node (lf 16845856923) (lf 1261594) (lf 16845856923) (lf 16845856923)) (lf 9224371956933029609626) (lf 9298289549712696230074)) (node (node (lf 6241361947) (lf 6641539521041959993372) (lf 6241361947) (lf 6241361947)) (node (lf 12101532530700077023240) (lf 8781596026274342125606) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 66527500509225) (lf 3277079)) (node (node (lf 97318121824393) (lf 129751499767816) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609439695047) (lf 130855977467986) (lf 122609439695047) (lf 122609439695047)) (lf 13503584177088541573198) (lf 3514795))) (node (node (node (lf 7526974222789667537028) (lf 783712101566103580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622757) (lf 90170020102166) (lf 12416622757) (lf 12416622757)) (lf 9076798002144061571222) (lf 140204444672183)) (node (node (lf 1252047979033116695) (lf 963880277192015907) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9298010295745849426076) (lf 134150754304026) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14832803997) (lf 1139548161054572732)) (node (node (lf 105014032031887) (lf 9150512888952648220702) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081278475) (lf 130855172161606) (lf 50033081278475) (lf 50033081278475)) (lf 1117024664621449384) (lf 3227943)) (node (node (lf 1417261) (lf 9076842994153359736840) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7748542346939895201862) (lf 1712209) (lf 1712209)) (lf 1144046262788145326) (lf 3457393))))) (node (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 82472767504396) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448521) (lf 9224434997425697816650) (lf 14027448521) (lf 14027448521)) (lf 13577312605488510795824)) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 7305658333195195957270) (lf 134702859460773) (lf 134702859460773)) (lf 5973401685) (lf 1144050661371822294)) (node (node (lf 100615985488019) (lf 1080976068271767587) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 91270471270436) (lf 4228309023) (lf 4228309023)) (lf 6376087583) (lf 14093884496544365527102)) (node (node (lf 999886538786652302) (lf 9150539916047970631720) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99740291233317385788735498) (lf 127556905664586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449976939) (lf 3457325))) (node (node (node (lf 1188989886728962057) (lf 3391869) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11142328850567594819598) (lf 129751768203276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 133605092925651) (lf 16846332147)) (node (node (lf 113811198828687) (lf 954855485616750627) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388711) (lf 127553416003606) (lf 16577388711) (lf 16577388711)) (lf 51133398278171) (lf 1121531563521802424)) (node (node (lf 972878684850667656) (lf 1135023667417153620) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564849) (lf 127554355527716) (lf 1564849) (lf 1564849)) (lf 1827037) (lf 3195139)) (node (node (lf 125906229436549) (lf 7896161328929044070458) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124504285802504266) (lf 137454523727976) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 68727060930605) (lf 3293511))) (node (node (node (lf 1812045835) (lf 900827137522073616) (lf 1812045835) (lf 1812045835)) (node (lf 11879702701) (lf 134149948997646) (lf 11879702701) (lf 11879702701)) (lf 134705007206611) (lf 139104664576213)) (node (node (lf 792713258540826760) (lf 1135001672419401772) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16711622825) (lf 9003083047152732979222) (lf 16711622825) (lf 16711622825)) (lf 122610245066907) (lf 140204713140411)) (node (node (lf 102815008776331) (lf 7822338300747308433424) (lf 102815008776331) (lf 102815008776331)) (node (lf 1468220762757849154) (lf 115459861659686) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 15906709733) (lf 3162383)) (node (node (lf 1384489) (lf 84671522357256) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 135253218738246) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007368016167084) (lf 3293523))) (node (node (node (lf 9887652997286160605194) (lf 900827138058944536) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16308986039) (lf 9224434964440348983310) (lf 16308986039) (lf 16308986039)) (lf 135804250415255) (lf 69827109511255)) (node (node (lf 151738242007064) (lf 1144009971319988270) (lf 151738242007064) (lf 151738242007064)) (node (lf 8389107741) (lf 129752707727386) (lf 8389107741) (lf 8389107741)) (lf 8389369947) (lf 14020088513050675216444)) (node (node (lf 103364630364300) (lf 7822338307344378200092) (lf 103364630364300) (lf 103364630364300)) (node (lf 119310502125705) (lf 1720402) (lf 119310502125705) (lf 119310502125705)) (lf 136905372803301) (lf 3293467)) (node (node (lf 97318121808009) (lf 108860778528776) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717199) (lf 130857453863016) (lf 131405532717199) (lf 131405532717199)) (lf 132507192090831) (lf 3309923)))) (node (node (node (node (lf 106662426919044) (lf 3252619) (lf 106662426919044) (lf 106662426919044)) (node (lf 130303739076749) (lf 91268860657676) (lf 130303739076749) (lf 130303739076749)) (lf 16174948557) (lf 132507192107185)) (node (node (lf 25840603750411) (lf 783713201077731358) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 108861718052886) (lf 65424633159703) (lf 65424633159703)) (lf 14564384981) (lf 1144050111280234678)) (node (node (lf 963857191877664914) (lf 1144026463994478659) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325087) (lf 108862657576996) (lf 12819325087) (lf 12819325087)) (lf 8523604047) (lf 140204578889919)) (node (node (lf 303139) (lf 8043591159733843034158) (lf 303139) (lf 303139)) (node (lf 129207314784459) (lf 135253487173706) (lf 129207314784459) (lf 129207314784459)) (lf 7449960523) (lf 3506487))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105872015) (lf 9224047654872394416142) (lf 105015105872015) (lf 105015105872015)) (lf 8929206034056162730178) (lf 16577880275)) (node (node (lf 927837191354318991) (lf 1116985074618007587) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968320663) (lf 135249997512726) (lf 135801968320663) (lf 135801968320663)) (lf 50033349713947) (lf 69827377979499)) (node (node (lf 50029859676187) (lf 1117024657037197347) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466222612656) (lf 1359910) (lf 104466222612656) (lf 104466222612656)) (lf 1810641) (lf 3260675)) (node (node (lf 1026919682362613892) (lf 8043744303011894837332) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121509793849485) (lf 137454792163436) (lf 121509793849485) (lf 121509793849485)) (lf 13429734148749316948012) (lf 3490121))) (node (node (node (lf 5033385995) (lf 1116971880478433296) (lf 5033385995) (lf 5033385995)) (node (lf 11879686313) (lf 111060204470286) (lf 11879686313) (lf 11879686313)) (lf 134155184308437) (lf 136905641074869)) (node (node (lf 936845489248239752) (lf 918829986596020270) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1414197357364871227) (lf 6125057707475405668378) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 138003407855819) (lf 140204578791611)) (node (node (lf 8043492070650799079562) (lf 7895963151853741735960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661167575234) (lf 134151559610406) (lf 117661167575234) (lf 117661167575234)) (lf 15906676901) (lf 3490065)) (node (node (lf 57727112241161) (lf 91268592222216) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 129755928952906) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007367613317292) (lf 3359067))) (node (node (node (lf 86321394720901) (lf 1080947480969109528) (lf 86321394720901) (lf 86321394720901)) (node (lf 133053390684306) (lf 9224470993237368012814) (lf 133053390684306) (lf 133053390684306)) (lf 135804116164807) (lf 1684415537923154006)) (node (node (lf 30238650343447) (lf 1080971125167358006) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 137449289236506) (lf 16980091067) (lf 16980091067)) (lf 8389369885) (lf 139105067180253)) (node (node (lf 120958896808076) (lf 8855220868584682405918) (lf 120958896808076) (lf 120958896808076)) (node (lf 1044953874766045382) (lf 1998964) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 136904835899561) (lf 3178789)) (node (node (lf 128104447385737) (lf 129751499767816) (lf 128104447385737) (lf 128104447385737)) (node (lf 131406606491791) (lf 134156257230956) (lf 131406606491791) (lf 131406606491791)) (lf 132507191861423) (lf 3309929)))) (node (node (node (node (lf 90169349832837) (lf 3449251) (lf 90169349832837) (lf 90169349832837)) (node (lf 1062946280693858444) (lf 111060070252556) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16174948497) (lf 132507057856689)) (node (node (lf 9961448981879765196810) (lf 927828389891956766) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16577405111) (lf 129752439291926) (lf 16577405111) (lf 16577405111)) (lf 14564368585) (lf 66528440393785)) (node (node (lf 1253401) (lf 1135020368882270286) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 129753378816036) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 140204310388959)) (node (node (lf 1315079681179164706) (lf 8043618184630142189620) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8634058124478226456770) (lf 130855977467986) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 15906726091) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 878285499884830736) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 91268994875406) (lf 855780697969049742) (lf 855780697969049742)) (lf 8929206034056095482002) (lf 1990867)) (node (node (lf 10035389090457605750792) (lf 783720897659125804) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416639157) (lf 8781559988681230073878) (lf 12416639157) (lf 12416639157)) (lf 121510733439179) (lf 68727731871803)) (node (node (lf 10404224882845128286218) (lf 1144046255204073539) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 680003) (lf 127554489745446) (lf 680003) (lf 680003)) (lf 194620672196642) (lf 3350935)) (node (node (lf 1324083581899038754) (lf 78074452492296) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1062970472298815690) (lf 135256305746036) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 132507057823949) (lf 3260747))) (node (node (node (lf 10403045515) (lf 702645107102547992) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 130851414065166) (lf 16174686377) (lf 16174686377)) (lf 65426781003799) (lf 134705544077493)) (node (node (lf 1269907) (lf 963865983540813870) (lf 1269907) (lf 1269907)) (node (lf 12819325083) (lf 9002749782979330211866) (lf 12819325083) (lf 12819325083)) (lf 9224371956933029675210) (lf 9372081034555501134010)) (node (node (lf 8043618172539877081226) (lf 8043591147639215128600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57730333745223) (lf 8781541983078813581350) (lf 57730333745223) (lf 57730333745223)) (lf 66528037642313) (lf 3326229)) (node (node (lf 101716168335525) (lf 111059801817096) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967751) (lf 137452510462026) (lf 131405666967751) (lf 131405666967751)) (lf 69826572574767) (lf 3440993))) (node (node (node (lf 112710479093893) (lf 1143997876691820568) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074917) (lf 9076491721079005593622) (lf 4094074917) (lf 4094074917)) (lf 135804116066455) (lf 140204444672243)) (node (node (lf 1252030385236410391) (lf 1144016568389754938) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 127553684439066) (lf 12684992669) (lf 12684992669)) (lf 14832853149) (lf 139104664395965)) (node (node (lf 87421577519247) (lf 7379517371482252951582) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044953874766045320) (lf 115462009143366) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132506789159081) (lf 3326245)) (node (node (lf 8560118005452542083208) (lf 137448081276936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297806) (lf 135256305746036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144046262788374734) (lf 3244399)))) (node (node (node (node (lf 40134926082057) (lf 3277179) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 135249326424076) (lf 26941189316623) (lf 26941189316623)) (lf 1522263958689046594) (lf 1085498367919390896)) (node (node (lf 96216999387275) (lf 1116979577060089886) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 137449020801046) (lf 12819292327) (lf 12819292327)) (lf 14564270233) (lf 136905775325369)) (node (node (lf 119309428007049) (lf 981901273039798307) (lf 119309428007049) (lf 119309428007049)) (node (lf 9371806279240076607646) (lf 137449960325156) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114587343) (lf 1148555360443547838)) (node (node (lf 99517145063557) (lf 8043744285419708792884) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634058124478159274122) (lf 129757942218856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1126030764565946570) (lf 3162439))) (node (node (node (lf 900812294652502148) (lf 774698303698001936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 115458251046926) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852433491) (lf 66528305913909)) (node (node (lf 97316511015049) (lf 1080958476085461027) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 9076743922658138800150) (lf 12416622761) (lf 12416622761)) (lf 121510733373595) (lf 13946306040904549089338)) (node (node (lf 102815008792731) (lf 1144052852273938499) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 135251071254566) (lf 1630279) (lf 1630279)) (lf 1990891) (lf 3211529)) (node (node (lf 100067236446375) (lf 9076437670186895654920) (lf 100067236446375) (lf 100067236446375)) (node (lf 1062970472298815628) (lf 115462009143366) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139104127590605) (lf 3162451))) (node (node (node (lf 24740957921293) (lf 810731499300347928) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953269) (lf 7748542316153569624078) (lf 16308953269) (lf 16308953269)) (lf 135804250415315) (lf 9150688575524852891828)) (node (node (lf 5704491033) (lf 1080971124630487086) (lf 5704491033) (lf 5704491033)) (node (lf 1126004373065261210) (lf 108861986488346) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9224362949183415074970) (lf 9372076526007534436538)) (node (node (lf 10478164998020038606860) (lf 7822194192156302082076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12101532535098593320968) (lf 9076743931454231822374) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1621361844068098120) (lf 3293463)) (node (node (lf 128104984289447) (lf 130851011411976) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405532717255) (lf 134154512400466) (lf 131405532717255) (lf 131405532717255)) (lf 13503584177088541573166) (lf 3162467))) (node (node (node (lf 7527046280383705464964) (lf 900827138327379996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443187381) (lf 7453223278585886048278) (lf 16443187381) (lf 16443187381)) (lf 9076770979996205891734) (lf 136905775308983)) (node (node (lf 118207768879251) (lf 963880284506996808) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 135250265948186) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 1139548160517701820)) (node (node (lf 122606218076303) (lf 9371873817837565493278) (lf 122606218076303) (lf 122606218076303)) (node (lf 58829174300683) (lf 134153707094086) (lf 58829174300683) (lf 58829174300683)) (lf 1080992018976014504) (lf 3260711)) (node (node (lf 59926403915789) (lf 9224416946743304585224) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 9076707920249398837318) (lf 5436465225) (lf 5436465225)) (lf 1144045712696787118) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c3ab47438f2e1d0a3afc7d10ebd1d563e887548e831f443a047bd8ffe1ef23c5c7ff0f151e1e3ff87868f9b205c3e6479390521e4a3e7c8310f9d1fae3fc88048ecb1fe43b247538ff21d4a3f3c80f0fe51d1640787448fb3206c3f6473f90361cfa3ebc81910051f5640c87ea8a6f1f9c29b45258fb214923cec7d70a491cd63ea852486431e7419040018e6a000220fc337083d108e19b8422837306440dc41b7832206da1a3c333068d30562c68c149a1f14746874caf8a2632ba681c33d1a0533de19d8cf699cf0bac6594cc18026339a65ec18f19810e6e19d839a88670cf42194431867a10c2217c33d085d0d3e19c834e869b0ce41a64435867a10d221bc33d086d0e5e19d8396873f0cec1cf439986760e621cec33b0739305e06a8c168f3713dc65e478586421e6c40b87848f331e641904d4582ee02aa6a1c3ed06a1350602880b900fd34fe06881770f8931060c88c4098a716442c48b88985b02e40544c158b0e2eba3fbc05718590fee199845318a50fd629b8c150fed08fe1fd852b07e908ee11d8327047d34f611183cf0e5531a62c68c689a730ccc69c4d3b983a1dc269cc1910f05314e2568c52903b1634382881c9a6f0044676434398420d0a69ac28b08a231823a6c7d10e991dbe0c7876e9a6711641a3472b80961caa698c6930ce534be268839e90231fe44084199831e066240fc7f9103d1e8640d87a1199b0ccc1a1476f833214dc666876e9a5b161c61e47a39a4e1e8a695c04f0e5d31861998c61182131961998c65182134a669287a29a4f203c3fb4c1b8e0a1afa40ec6bf183620720ddc333032206ea692c80f0fee1792691c2a50229348635f8c730845347e06881770229308e1998c228fcb1f942114d1d988a06e2634c7050bc930b60bb80b08feb206c3fa47e98fd214da3f1c7e318591d2e0c88c688e5705cc04e80010e561d2a323c6470ca2151268dc251019534663dc87fa9a2f14543914d158a3611e2689c2a104e20c3c0864375882e0964066437386e614c41ba4caf880a32ba688c40d09e614ca687c1030319343620a80ca9a17195427d86fc9a130b0c32486a69a0f094410c4d05865e09f41094d038c62036c21b4d018c5a321a67fc1050576200267ec4910a3233ee203853299f301e417b8cb298c70004631813699ef01541cc4801892a04923c1c78303711d3e40087dd0e9d33d6312882d8a9215123b5c82d0fba1daa679c6250a8933c62cb83be99df15342e34cdd80ae3372676c0d119d7014c007478d90621e32674c059001d1db6418876c901b206c4064ce783b21ff2672c5510cb501b6036800e8ffb15440d747df80a61eb606d800e8e731f7c29b45cf8e721ff22e5c5cf0a72172a331c7ff0f591976331853b0cb9338e00a800e99c300440074cdf8026003a66ec0d1001d336e02d800e904f20a44134cd98c6e151266bc54d19ab18a42a24cd38a9a33463158544999f035c0074ccd90321f7a665c63505ba035c1384cc9866a01341c147c580ae055a397c0010f8a1fe43974c5f82ee053a39ec8190e7906ee62281ba8f071e0c62f8344998f11c41a84cc581b2330e02b800e998309ec0cc4cbf8a3e14ca1a8c33906a132ae2068370905f101c65583708fa70bcc0b547098a4a1c2441787d2997b0bcc0a1816a997713dc0a94cb985da32de185832e996b189c2a24cb3848e08620a9c5130a6505460a9800902a132c62098622995f0e241f94cad8c061782655c339001d32a62cf8544994f014c03d47db8c5a1a1a3e5c8290f951cee39d87db0a49329629483f2905f20c44174ca3871213623adc81b0eb51d8e4078762994314b41bb4c9f85b218d414f826a993b16542e64c9b85b20a7c64cc63504e1325e2bc86aa992b16542e44c93849e0bc40cd8212992318b42a24c8f8a8e1512646c2f1049e0cba645c54f076d322624b840d06ed321e2ca8544990b13fc3804c4f989e1d6a641c4f9089d320618682de98ff0c3c0c2477b989e1dea63ec7b50f851d9e3b387d1104131ee60987b298f3203c3a54c778e161a3a3c8c8310f2131d62cc854486970ce41a54c738f8631c6407881c98df15442a24c6d8c621512635c00b06a11fc640c87f098d331140db47e18fc214da633c77f0ebb1fe43ae4c6598b20d0a3d3c7d10f4d318e39587628e6f1cdc3c14c618f060d1c62fc7370f511ca639483330f420d1a62ec33718a51d2640d874898b711c408a4c598f4e1f443c04c578e5e000262ac33708a6314e1a3842318a31e84627c81b0f811ed640787b48e4b1c9400047778e6e1dda626c6350a89108619b84209853000461481988ea320643a84c4b808e056c09d4c438322310a3e3c7d10f8d1f963f28536989314dc21087e58fca311e3fc87c4988b14dc3bd881b0fc1310e11181ba9883072c0dc4c3f82b603aa61ec7e50a6d30ee40c876e8e57203c3954c39817230de02880ac986730cc1c347b98fa21ee2396c3850f6a1cb461ac72b000130ce60d87b4986330743d94c2f81b609c2616c3350a6d307e60f877a8e6714dc3f387318e661cc40004c2b81a6003a614c76f10321c92613c0110a823096028800e98470d1c610c7a1183f1ca4393c7270001307640d87a098371cb460cc7e30a6d305e2a0853f08e210da60ac80f0fc5304e40d877a982306440dd441d866e1072607c1bd03e5) (ReplayFast.packedGroup 6 0x1c2c3434d5b8bf217fc6ad81c09d9b001460e873f18260d1401381b908a2045c14581109d97133c1ce4ec98c6a09ba763c30f0a2e052c0c44c33866a30ca762cc13183a0d1433581b89d870a141354ec18c6a09b275fc051017200446a0807d1d7b0bdc0b54ebb80b216741ce4eb98cfe36fa75bc4930d513ad62cc8d909d670bc41758db908f93ac606a84730c5e10ca64bc2c7192d3ab628d8eac9d5f02bc056851d02160c5402b81889d5b0c5c342871e8b870be42e186fe9d57128416481289d5309640674ea78c560a0c1354ea589420492751c5710a8916ce2d985e90c3d3a8623b83509d3f12843554e9d8a9606aa74dc53d0af93a662678633073a002421a4e978c163a5418d85f69d2b182c2fd4e9389e613e421a4e918c161722747c7490eb602746aa80fc9d1b165464741e383c60a6c0e14e8b8cda1792744c0450e613a1e32284211d0b1f1c4034e83878233326bfc5631afe16ba740c1d9038539fe1f0839e9cfb1f843ec8d989cf702e401d4e79838e159273bc7d9101a15946be86729a3b064468e4e758f8e10823c1c19108b20a3c3c14e7380ae3512721c04b1c8539c6238843681371d2404d47b18fe21ec2667c057199d35060088d409cdf30ec0cb4e6d895e1082718c04f070d0fd61fa8c688cdf38c43374e6b924235da734c171043a02c2733c603038e3832732c0590161348e0698d22988b06446228c429cc71c143f947e588ae1f923a6c74d0139398602d84d10739397e03880ce999300e42b8803a8fc7162c3f147a187921e846644e5d8c6a39726a9c04f0b16354a72ec33918e9396e00981d9007d395e0098e569b5700443ef466f8e0a19ba2d8cdab0b6139660e581b69caf07640d64e5584f6065a729c5591351394622b8d309c9f0cd43964e4d8a9a1512725c28b04e609b2724c5930a89391e6b983469c8b1a4c3374e4382e60272720c7a7199938fe19c85449c7b207c35f4e3b844606da71cc04b0e6138de06d8436820f041c0c448278a9e15120d2c005034a09ba39ac8270e6938d602b814d00de02a2719c4ad084538c64088c3c9c5f064460c4069808a01a2716c1951c571dc460981b88f671f642b247a18f421eca714c7430f51389e0ec81c09c4b165c02a83b10735388e2c985f69c4317d43914e1f857a1aa270ec0030196032412a803e9c3713c426e4e1983c6070a70bc24d0c3d385611d823d0492070a709c319031500de01b82c50251384624b848f0695383e31984d301b210d2706c6930ac1382e1a9857e9c1302c40558e078496033a702c25d0351355e10e8d569c07034c1374383878e0e0a700c453068d37fe0868dfd892a04a26fdc457083d01ae0ad806b0e8a30d26fcc28f037137de26980d91b5135fe0fe8d7e9beb093c10c47df867a1f7a662c33d198937ce0c480b09be30bc4123832e9b831b7c36b84f51b8137be31386550db9190634986409bdb103c3114d698c6a0a046b44deb893604926f4c2530c3d379e408877e9bcb0a2c0dc46db88ae1b6a6f1c45306893786204834c9bbf076c0e04ddd81a62aaa6edc2bf03f13766142826c9baf35543ff4dd588a20d426e9c253035937462088d1a9b9f00546124dcd8a9607bc1b4857e9b970d4c228834e810b11c4663834f080e0d3c6d48365098902060428003010137263198435086611742624dc78dba1b5c18b8d169b8b1b7c36a82ef0e01370e0de85829b830bd43804dbf857a1a9a6dec3d71b770d841a64db981b609ba6dbc07d048e0bdc10a4db588d2111c2994db3851e073c0dc4db1894a11446d4435f86be198c29244c5897213142994daf858a07ca6d6c6dd0e020c8c3914dab8fe21ce26d4c633086d369e05d807a9b4b0f246d1c7a7068d368614c81c29b3f05840a647e387061ed43f14d9d895e30ca6cdc4090c3d366630185629b2f08ac6cac1df0381364e21f841e9b23189c4164d51895e354236dc28f01f91b6636d853f0db1363e0e481949b1b0f1c1a34d8b851e30426c4c7c10eb603f2618cc31070d361e41488129b0b15fc2bd82c70e77124c3534707894a108a184c6730cde0c2439d87069b0702e401e4d8186b20d126bfc1c7035935f614581c7038535ee0ec81a89af31a4c3214d77905214da6baccc103b20a1c0e081c306260cba6b9cc51083d35c608c80fb0eba315a6b7c0571adb05dc0544d6985a609ba16ac2d51ad135ae20880cc9ad30b6c1974d678a060bec0b74d658e2217da6b1c22b1ac307540e04d5f862a06326aec3c91845356e20482570c4535660e881949aaf0a2c0e24d5588a20f041a84d53895e0d341a783c108a235461c38c7d0ffd353e0e381c09a9b1f1c3ba4d4b846607026a4c6270dda1b72034c0b5186a1d140344d47854a0712697c63501a60a941384d21854a332a689c1c71a0b08740e04ced901a19ca419c2eb04311cee39d8832991b0a144184c6f866e0002407c339101d20c631a82dd01ae09ba414c7c7083d206e3938c1d068920663138c6e902f0e941c1480f802a33b2402c7030cdd200e31a80d304e11ffe25784228ff30f241a346078c0e173c29247f3866e34823f6c2f11a091f7602d8d2e8fa3034c68947af857e32320cac18f03290d161998344832f063c0cb4383866a0e0a1c2c33507090e0619a8380870f0cd41c347978fba1eba000c79700011d863cb87608eaf)) (q (ReplayFast.packedGroup 6 0xf3c1118c6089c3034c13644df89c2149c26f501b887e312280cc4590689405e15781c4a02b18c4154826ca02718ac32f4c0f86520cac6075011848e08da807c015041e06b2806c249062606f411b500b8da2402628a8720a00f11dc1a75005837a08e2801c6330a8940062f783f69fff164c7264ffd987e1d443924965825a25927fdc7d70c893fe602a839c9cef1a4c73b4ff78a8e16543058c8f1fe61b042e24ff5878230ca7f9c5930c1617e27f8c62f08de10da7f7c593191d3d861f38fae8c0f091420186068f9f1c1433a47698b2e01541d8839c8d6f1f3c3b444b589ce1adc25a4d0383de06b264fc5490d3215f22efc7f50bbd16c62c485b08f9b162c399479d8c62036c13886851a05116e3ce87cd08b515be15386310b321c2c3448fef0ade327c0e281c304561926163832e8adf18c415385990e163fbc3448c77058615bc16c81c504560cba2b7c2a70c621a24249826b04e230bc36b86df1a5e00343248fd9038615142b78f609fdf0b4c7c782f504d53fb615b82b09fd7114c6c9442f801216742678ecb085e13e47f4cf650a653f9e252839e9a9313cc6a44fe589ee05aa7f1c43f16553af627b8ebc9fc3034c06b852103120c8c1928315061e3f7e144826a8e5f1cbc2104fdd81ae0b441374fdb86ee104c20685ca911b3f244464fd98a2211ea7ebc76302713f56160849b02513f4e085851d03113f46161864f0d553f3e12880ce9f9b012c0004fcb832200026a8c04f1aa13f261a7840706a1168e0c78cbd04f614dc2d186449a37346c20584170bf939363128e4c9f8f0be412382129f8b0e74202839e9f87165431386eb0db9343e687849502060c940924fc1810213cc1db4fbf8f760e1a62fc0050006317a7dec5230e3d3eee142862b0cc13ee619d80d90fba13447dbc53f086d3ed606b826f056e09c27d9c59d1b891ff618581b11df21ff2769c4050c663a4c3198da91da610d27d8c5870e713ebe2cd839e9f5b0b641518c2e9f571d4c3b94fa980223092639c42118e61af237cc4ff0df13e9e14b827f04d53e9660c8d271959312619b8c489f470b7406b814c8e531ca43e04fa183fe06527cfc34718a210727cec70b0bed3e6e14287fc99a315246684e638b1a398a7ccc61f0b053e5e1f080aa9f2b1a6432d45b18dc616c2373c2e70dcd3e4e315826c9f231b3c3904f8f8c6a0b4c36b4f3f857e3cfa7c6c015041e06c27c5c4b108453e26168832e9f0f015c0bb8d3f01a23e160a68f8389ee05ba7c0c3690699086e01c803f082a346a10bc2170656086a7bfc32d06520adc0d781a90a9e08627bec03f00723dee24884150a650e0e2c783829ef309241268e9a8c130914201860889070ce419d85eb08120fc223fc4830a5211fa7bbc3390676101c1f94f75857209240de81f89ee7148c0c64f71866a2ef27b7c0db0c6e3dc41388c7f061e062c2368f6e9ee318dc06d83151dee062c7b7c517086d3db625884209ed714fc7b4c1c5038609b4138830d04920afc7b3c283065d3d9624b848f069d3d8e23483509ec31a3c34484630d55098e29d826303613d7e293852f07ed3d7627b84da9eb70834103832e9eb30814105832e9eaf0c5c28d86850e45342e17a8d0a9eab01641f0839a9ea70d442fd85fd0b323ab27a8cf191bc218827a7ccb11bc2188a7a6c24d1dc23c641a64f4b849a07027a4c3a507093d1e2cd83e707353d1624986a29e871cf40124f4188aa107a79fc2b70385234600981d91cae389c6b181af046223446f84f3d8a260fe279dc2ab03893ce60ec80130a96377c0d78e571df7070c18982b71be11d363a687fa91a3004c4688ca18576070a468c0391a1a396a455c34d06a2124423e48958df61c0429384f50e461b7a446c377069d213618e85230315212627a86fe908b067c0e04841881a32841df483d909a3bec4554835816a20d4422801f107920e64208895111a20e2420c8d11082025442448d1811222344684f3783b60af40e14f358a2a1b4438f4e2186363882799c51f1e630c5c38f4f2f8bee3cb62ff8f2b849a188a794c34d06a234462888d108b5f180c2d7488d811a022c4464f2785d20cba792c4ad08413c8e280816e9e4313f40b74e859d0a35e278fc01303d606ba428c48f090120fe41f88510b4e213278dc34d06a2103478d4f1d869a0d4478dc49106ed3c6620986209e2f004c0ec8d7a9e2b08cc0e24d7b835a0bc40d7490b88ee0442483c1c7037d22fe0ed81c2877b10141fb43bb877a14bc1dd48b9917e241c45c85a7121523160098d7a917f22fc2d485a5118922fe45f85ab12613c4e344868f1e23124c3554f0f8a3e1c82710c51f1c413c36162810c9e171a4c08c88709e1304640134f078d263b7c2b24c7d895a31f201bc49f006d3c162898519086d3c0e2298d509dab133c6d447859daa03ea0e9c78503a53c060f281c09a2312446884eff87960e1a63ec38718fa108a33cc2bd1c3e1aac33c8e4c9dfb13cc1dc4efb803621ba77cc2b91de53bde18a810b0a3a063277ac5210a4617fa779c24f05d60cba778c1db0b013bbe2108eed8eae1f22775c1191dd302d441a4ee782b6046442b4ee588aa3172771c63708651e0e19987829dc310242f7824d0c413b7e3d387ee9dbb103c3104edb8826186a76cc51d030d3b5e07e83471dab1d843d44ed3891e3b4628c85329d9f) (ReplayFast.packedGroup 6 0x1e9462387ff1621409e8748552981f39ec813803c8b83151c1d780d701a60014004853b017202a487585c1076a431403d832905e6428c1358c0f21c543ae05c80051a823afc296852f21ce0dbc11a8e7b007a0b1410850e9800a002405c80a91b6e10141db852d21ce1404116807b042a0ca40928cc89b6f02e400280091b6e3502873c5270a5e0fc2872c1bd21c7432c01c50db8012436a1d7c3af21c3036c5b350dd8d161a1c1518f0e875f0ebc5b150db8172435428b80aa9783092c19743af875e2f0458650d580124352823c2a70d153cb629c870b1e5a3e72696c35903a23c2265ec455068d2f062a680d3178232f4546853900120e7c252833708aa108c6238b6b1a5a2db265ec5490a9a2f040c780d3197a2a32819c6230bf532f629c8009073e129419b845508461f046238c1d187a433c5b4835916d600241cf80d701a616245b984c913aa02e461c80ab046a06225e0c3c107ce2db42a68549066e063c0698bc1154e2aa43018fb10b0e1f543f08c1d0fea177438183470a7611442298aaf0d0e1a3c34882a70ac2072c5424bc18a9a0cdc22a8347183a1f842c38b6a875f2c341d78bc120662f1429c8cbca0670ec42a94cbd887e3fe425284210f7e1d4461d8bc3800a002413d8cbc97830ebc58680d70a8e2f045e28af1087e40cc5e183e721b940ce21f827b066e063c69685870ea6436c80d43af961a0ebc06990e120660f042a98aad0ed2115482350e181a610fc29c855307623e7c54643af875e151c86e90df887e2dba86ec53900120e7c252833708421efc3e38c3b0fae2dbc2d18b6a875f035c0698009031e151c1f383af078209ec21f90dc875f0cdc5f78aad075e2fc286ec337031e1ca453a8aa9155634b42c387531892436e39990d9826203aa394c4550e523d021d7c455075d435e06d8b12a1ab02e461c80ab21a70c640c44f9f88aa3e7a868c0d314f5225644a8dc6883b12bc82c87c90839158e2d48562a19f11541a250cd85260712865c121024a127c01e50c9891e1122863c5270a5a11ea862c07b00fe14040b550c3876a14ca860c5131c3542fe0278a30a0fb3e040f281c103863ae483e50bd88e20d3a85dc055075614cc1e8839aa1730e7c1cd851109e6136a85bc3dd075535ae03d8d6b010542d60028369007d42ce16186aa824f0b0424a812694cf299c51e50b185d230ba857c48f089d42b61cd851309b542ae0e38196a15328f42c58a42a14f1b8c35e50a18552332a3cdc79b010541ae29c83d70c1a17dc36285caa08b1ea41a24f638b1641aa1d7c5390b0e41121d5c3ab075d265e1ee8f6292e707940e149658616425a4b1c53b214125764b1896512ba04cc4ba4965826a25924b1c963132e04bc4b950a586ce0d3a851c2ed02d5353e6a78196a13f1b3484f50a188ba3d94219509f85de1bf284ec4591a61426e51e90998b1e2912768c39f1f8a3b42786c2991e1a070a84bc30d038942562938529089d424e2978531089d424638586d48b6b14ec29c85f70b6a1b52847c517030d423629c860f045617ea845c6fd0b95422615d8124a10710cc8418436a10f0c640c6508587ae18347a9507d869241f41a48583081217bc30f508389e2113a840c45d06ca0d3a83fc31b0e4141f61268582a0f708f40e050798a5e14ac26e421184220824197507581b641d283bce170b0541d6153826ca0e70a942704c7389621b8c63950718ada1a2a837c2a701ae09b2836c363069941ae0278732a0d3036c1365067859636e2832c4531aed11961b28465069d418e3ba8196a0c313c427c839ca0bf072c82a505da0b21f243ff505b89e23fa282cc04f0001415e14584e0a0ab0a3c0dc8de71a61414e1ef8350a0a30f7c827c39f1e520e6a826c05507a60eac1cd504b822e009a824c4610865411e2528c5ca08b30f429b8c470f4e410e1a3904187821c1c1cf503f8a7a338281ec01118553e7e02a8ff9073612941e08f9e9da7133c7658ed3073d40ee27885328e5b0da41a7444d895e013c396444b889a14b4225481b809e206a3b9c7730c8940e681687e894cf164452547738fd61dca530ca670b2216245304a6794c6162c5335037895a164462443af875e14ca81acd11073d40ce7128552a0631f247b64cbd81d632f40ac81fd01053e962c38fa49aef0cdc6bb466f8b1a19ba7c4c30b1f1135760268d5c9cfb161c73e4f03809e3c0a3fec5510ff934b60c78d2ca05f063c398502d86663f2a7bfc2b91efd40ae2cc8c909cf7004473d4d33866634ca373c4ef0dcd3eee2a88fba83ef18dc71b41f583ee0cb40fa4f9d8b323e72131c00504c53e5e02c8f969ce303547384fa78c563e9a7d6c62f1f593a562c98e948b67091c2d94e978b263a5a765c59d1d953bc62a58ef09d33167474c4c778c5a31da767c62d1d9d3b0e3158ec28fbb0cf43ee501581a64052807c54f201d402e188900a9fa70c547e94fd189323f42241c51f09053e362a78f8c9f7b0c747de4f73863a3dca7b8c3331ee1325e24e8c969d3f0b2474f4eb989263ae2754c4171d513b8e06d8ee29d4b0b247524f3586223cd22e1c4ff0b8530be31b8c2e9b7318dc6dc4ec59d8a15926b9cde308a635ca814c4a508a210da813c2c50249409620580caa0470be4810c4fb0dfd407e305857ca03b0a9480e8f3f09c1407615280d309c209c4174828898c3))) (q (q (ReplayFast.packedGroup 6 0xdfe1bf872f14e3036c880472f86fe063c3da861b0666034c88c8aa30e5e36721bfc18f0f6a0ccc886837f01b6035c8818a710a8e2f6457a804f20b21c9440a8c3b1caa071c0e58b4703860a2c153909d17c129c63da837f01b62f6a1bfd10d031e1ed4199837f01ae29c488a437f866610fc875837d0e521f241bf800094e334ac88947cd81ae40ca3dac61b067e1f3406d80d301ae1ed45408a7f14e212bc2c5804f22460e1c1c283c9074a05d450351238f6e311c87a8f49887e10823dac7cd21ae448c892804f0b161f3419f8455095e30c40ba84230f861ed47a48a0aa24b035c3e68ad0a2471f3430d8b109f7f013c1e48cc91f7d448606d8b92a0bb0af435547cd8c36417488f87cd1b39447e0698aa2a0bb036c5b3845501ae44340c7833320ba2b723e6c18f0f9930c61e48c310ff10df622a837ca23b035c5794cb1961a153c5b54be59f3a3cb43098cb086fb0ccc29b87a70f8e32f4211837d0e651db63b6854b17c9446e5e7854f16451ef63de8524a2332aa42a68aaca22f2d2c2a68b4ea1d343a45b5511595fa153457c511388aa1ffa888c5871715443e19983c90e55443630d8b6498ff423c63f8f730dbd441e886854f220d443658b85511755442e2a3854d17453a0e5cf8549175530861998c21219d1f3602787cc944f3a0c61c47cd86661f32506ca0d0a9e289a884cad30a9e2be2594cb29220f153459551058a9615445d14a8181a62a027f0c1731fc143de08b90f6a2072f6c2a68bdea203034c549461b81b6186a87fc1c720c543f62908188a1f7011c56e461b8c362d9a87ccbdf0a922f6287bc353007d43d653e8551155943be0698a8c93e71c2c36f461b81a62a3487a861b01ae43bc29c845501da106419f90f71ec627cc225815b087e246c44190c702d143de87a8b6e93e71154199800913e543d62a88b0d0a7243bc06b8455066600240c78add13e7011c4f94d4d9a9a1a3a7fec047031e09ec7fe4d9d81a636720a1c14302d143ce8678c511e81409612a9024a1e300e4686803ea1df186c50950ed84a6188a5f2c76d0a9e2f92875c43f1e8143a62a68b6ea1cf10fc61f50db862617e204cc7490131435606b8ae2a0c70a9c0e1461b81b6186c5b3504d8012436c1cf503395ca151c573502783f206a269ec3331a793f8622c80fc9f571e046084f9f8b0e1cca75fc4d5073d39ae0e48e2b9c56065a71cc04b0e6536be1998e388c37034c30d4ad78396065a30dcebf0a9e152c2a88ad7151a206c20c844b066614e422a8b6d16d62da45b78603087e39ac7cf840f0c35367606b8a7495af2a3475f8539209a36bc7d585510a96153c1998d9d10262b5a7d5c54b0a9e14e40c88b2f147208cc6b183e7206536be5468539209a3afc2a8854b0a9e0ccc22a8d9d102636bc56bc53715ae2daa6d7c0870832112c5b780d7087e2b7448d81731db2226a56bc4550b122da45b78b73087e2b5c6d7481b90362daa75fc33f02ea2a34586853908aa063c75f8f6381ae2b72776c54716d53afe0048cc913dd36de2a48b6e9b5f15544e28f2d0e0639145b84d9d88aa00243d387c7208232f26acc25511f9353638185e499930ccc7e64c0f854e3a02601c0b900f52c160ec8d4a95af0f043944ad584e6065a4f9c00113df1ea43e49042938b14e4797456388aa158c86745679f3a159c76748fd8382071415c81fa90cb0d645b4481b8b0e2db23b6cb270a8e2ca22e0c2af0385158e6288422839b09ec21f81cc889b0014664417582ea2d8a1d7d02f20c509d66a68e54839b03a47d58e5482eb438406980d714720ebc2e08b0502ea15242a6837304ea1db40e689c5031e0ccc53a8aa71552013c0e883590b161cc422687750fde158c6ac41cd81a6035c2a4876d1036152406b8865039a2bda432c455031e27ca40dc18f0a9a0ccc4e48f6313dd1db654889e9039a2f3213acb2314fa115419989cd02322b4c59383591036219460788fc82eb035c0ba82750eda09d406b80d3031e29d4199872f15591db63b68eed08aa063c199905d15f92b3e22a89f3866641723b6c455031e0ccc8734279887e27ca13ac0d31522275c7768bd2839b0d646968e29219d05d606b80d301b6272c5888a7b08aa002408c8c03078a0f1c6ce8ad715aa10fc20f87c10f7e1cfc3ad875101f203ec0748171060e0a2c13a8279015605d478a80b30eda2b3c01081cd0f31367608c84550666112c7f1841d10d2246c607c4950245300e6db90eb15ad2c1686a85270a5614a475f8b0506de151c1db4b058172001460745c1a1c20f041d780d701a614ec8748c030a9a151c7f085c11b3a2c145464c03a1d2063c1e08333075e035c0698c030a9236bc6ce9027154e29d45518359009e0d0a813d0ed179a36dc57b4d9d938a27a46db89c8980743a41e083af01a614ec7f090271b392c1677690ed180636dc58250ed9a5a38a465e4db788aa36da875c43f0e5136760c7833301ae034c8758d9d155a29d4551872f895e013c21f872e9b3b063c1998d9d1ddb04647764d9d97de2f4c2c58afd009e3672776c43f04f63d0477680e8a1d727140c7833308aa27a4873c9f3139210fc20e4db7895e31726d7c005001202e46d780a90a4206241918327042a43126d7c0b9000a36dc20283b70a5a439c1b78233045a39ec6d7803ca1d30f041d780d701a629ec5688455197a) (ReplayFast.packedGroup 6 0x15128b3c54d22cd47560e381aaa3a701dc7914069831e01a28d2c01523494576203915ca2470cd4891508580b642126bac5511ae930c60268c30a14b0cd4852442f885e3b523e1c0550f8534f60c88d3ca28b0ccc3985059866a416271ac0051c69400e19d9002a21b0cec8a24b03a21a2c0a769c59d1da531be0c88c6ea36f152c8db4f958a923e528cec549233941d63179074a17f013485f501f8a8e407a84ec05b21393afe02d8ebe9b0700446c145a3900e168a361c5490d85474639689de984b0ce461251cf80aa41425edd12d1a962f6c8e6c2571e9d472e31385950a9a38fa10cc24f05f208628e4c52909b1471e37586d4a38b0efc1cc51c3809628da8e0c3690b0146fe2098de8a37b46f42a491be9df7152c77d51bf9ab2151c8decf810e5a0da40f285190b02124c23e51bb8eb61f0421151b983de004c0d751b7800e3bea8dacc6b1f5d46ce19d8ce8a3630f841a8437f80b20dfa7cac6251f2945f68be8e0a993b1bac64e51af8c1615ea559c0d3156546b60698ab48f370014004879aa357034c54751678b3a189c8b351a9822e044a705cc1d1826333470581b6a13b167484e4ebf8b3a3afa855c2732155469e3488580a34b06bc0d881d71eb1468e156822f038946862c082570c3d467e229841e94c729b42c78a6299e7166c6794e6388a6398a8cec6250d321962853c589214d466e34d8580a333165c2cd861ea32f2e0c2c88b74a32b2e0c2c68b7c98bb115425683c718b9464e1e383faa3230a147cd81b103d63d6416c82a31d8538c62578e30a31f0124504518d9bce1f3a3cdc7690762083c3cd8f8ca317095406651718a361c6a842c59722e1375e25787c90f76375c7184bdb87da350c78a823317b60d34248908506ed46262c78a98a30f0a147c651858b222a7a8c1c60b0afd459e37591669c17071c70551818b1e2e5a8bfc31d0e45459e330865b20c2459a60dc58d183532d60068cb4a2c716348b1517d8c021782695cd2b0c1644b289cc6eb22723f0a1b3c367069545ee3758660983f307c62151438b3a2062747c1731d1d42d608c80fa81ff450c39681ef01fe42d27fac5370f8e3fd28bcc1db03593fd63ff84af009e3fd26eac58d13c91de63128dd48ea31d443bc5177973a16345cb4a5f809e012c52f5175970a16445ce517389ea1712605cb910b1a2e2a603cc53175d301660285910b1e302a602cc070b1a30128b8c3d107ba14cc1d684bf07393fd62288ff506a145be1868f26a2db0034680516b89fa1122750c0d11d4145a62c68a9e957b2af42c8858d156d2af655e858f1595459e24c8448a2ab1c8c36a5125a24a065a7aec51b0e4130262c38c089bab1a648aa865b09f611226bfcf8b16530f846ea491f809605cc8b28c5691e70d94350857a8fb7012c0b98b2918ad1b0e29f86990fb61b0c32d41358b0e35fa096c89b11e604d4096891f1eba220a8b2c75d01f9458e61e88110f9d45862ce839ea2bf1a64344515d8a5e14ac20684db0731456e0268a369aff180c6bf4cb58b3232d28acc62522a9455e2c48bb4a2ab1a6432f5153884612941cc515181ae2baa074c11904e603a28a7c3531e11453634c8686a29718d463a514383de0da48a190b4821304240e15135800a076c89a51498d3206c4811c65f2046196a8a3c3610c3d45162ce8c4ca2873a942c051419e2e389c0ec8e57038606bc1238313227f3cfc197442d885a151289ec3ed1f013bee6ef81db035e3bec0d6513b9e7e37c289cc6d5226f0c443915135835e09740e1512d87da08cc7a98f14a24f198432c901785863ada6c3c59d1b0d38e60c88e389d43449c80b912d1d42148470950518b364142899c58b1721400e2ce9002a2631b847dd4d759cae389c1238d74a25f09ec6bc512d9d42449c0539016a1af063c0e590d6a25714ec23b868a9e1f0c6c2fa8f0ea2532e4c06a8a94a24f0abc23b9007038600dc0894f2d844602720b3c2ed02cd27164e28f2d0a3611f2656c5871959430e1d990c2a24b09cc1354b03a1762c0a891c58f0fd1442e08c80e89d07442c74151138b1e2ec2888c04f171942de85b8b88a21b013c5c451038b16444283ed07d16f5435e60f8e3aa1a30fac1ec8532885f0d447e4853b07ba10ba863c51d015542ee0278ae6a16f163c5d450a58b1e14da84ec4d50739178e38185e297870ec45e143f58b1a0fd283ec54d16fd40d63c081b88ca7194c36b503385f21b5a794c53900120dfa3a6c5870e993abe05c807c9b0f1f0c26484bd21751d363a68cac9ab341f43964d2b9a860fb41198f151a962f6c6ac8eae97b7350c1f682331e2a352c757803506992ca63b2813c95030f0404e4a7f9b0e34c2506c7c710251f0e1cf90b70739118e23190a48f7f115c6bb47b58012350c1198f1507da3f4c058472f87123ca230dc36508c60d3a034c1ff00d10dfe7aa83e1069a40d41a8413981a62aa2073d0ef21c2039c2a78b6b0832039c2a8844b01ae1154076861b067e04e421f910d0b1635dc48d90c715ba12bc48f851109b104e6073855116dd039e073837f21a1039e1bf90d706fe1ed430d833f0a76001422a80d70eda2ca488d91090aaa013c2578ee50ac61ffc1e4835306b21f043e187bf02ea273440687630ea2283421f815b187e312c09c80e704e60b2c077811704d634c401d803f057209540f982a71639)) (q (ReplayFast.packedGroup 6 0x49942a592610382070c77d8313054e0054171832f050236e491381aa85c7152c12682470afe15f490882b5893a36fa00dcb6700364992063c51503ed006e06381d50036074e12381c08037031c0ea9259003503360fb921b091e1464240401b818e075406681ad1ac600540d58e57242249847888d6124fa2dc412083271e76199493181c11c2a0a9412d883f107a21c446188af11ea006c49d82b505c60c0c0e9483f953628745238eeb13c120f63498b6890731a4c33489db24162a52066c0c703aa3d2c06648359492278c41a8a1e834f292457681731539006e438884f003622ba066c0c703aa070441c80c706560754908854f0df63cac0d380db049620f429880cd0a9e0cf41df9243191520f641c80c706560754908854f0df649847888f3b0c6e036c841844f243614442998b6b117220fc2068e5b117a22944978931107a18ec4f048a59162169c46188a50c76156488248b190e624e445885590036276a45ec8bd1242169c49248a79246229c2ac89209073031c19581d52422153c37d863701b63a4c0e0824d11723cac0d3854f018e075490892611e223cec93981c1054a0a9c12580391e151bee37d8701097220e2795c54f0a72031c0ea9211065649847888f3b0c6e036c6dc907520e623140d48003002a0704785904f049a22e437d87010d9a20e627d921a818f49847888f3b0c6e036c7e892831b7241a4839830b1f120cbc6b482ef05d6339446280c7037a06ac0d485390a9e000c00a88391e16413c45c8ee11e560e6c83c504f9d260efc1dd852b0a62101482792178902420a785c9dd173e2eb454b8f0b175520e60fb921b23d6424c1dd8f2b0199031e0e0924f002a000c94190691b724984185832f05d6031c4628f110c6e0bbc67280db1ad241cc7c4833d0346151490b81f7243620e47e9848f2126165c2c9844f019e02a47af52179d8e144c90b839309ba14bc06780a907ee164c2f380cca49f4a0c8348db924c20c2c19782eb018e3c4431b82ef19ca036c6b48fd11f1206c429c854f10723cd428992171ab6187406648398c6e036c0fb921b091e424c22786231d26033645c8b6a818f4a0c6dc926120d20c2c19782eb118a3c4431b82ef19ca036c6b48cb920e63f447c48f3b018e07dc90d8fd3091e493c41c80cd0a5610541a68480a49f02bc05880512126033a063c63719ca36e47639285018e02bc058805120f2033a063c839019a031c297852b249d4a166dc8ec70c6e339425b84c31cca20e4063924f802a493c6b54839907228a452089b714923c2c5235283a4c20a04197829f24ed3f469308637054e41d43448c2f05020c441974f118c6e036c75b90751fa20a147888ee2a5030a9c83a927d24ed3ade3548eb724ff1264219527d854e49ca93dc3cf0bc949e61529277a4c230bc8b781c4a12f30bc84b8c2f05d2498493ac32f24e7070c12481c4a4e316546e3526f83ba49b611481c0a4d708ac0e082571ea549a637d8849246a1bfa933c5f907d21c7a932c18f1619498e3918d170a3607da930c29320d20afc0e14f3b9e760a4c92fc2c120d1496e186832e9e7718dc06d925d0252036c31b925d024a0a94617907305d2496c0ee8f3b065d497624a849b0865496e0e182a51bd633fc771525984960702903c31b038942ce3188689240e124c8594f3b861a3cea92bd0971de5495612a80ce833b066c0ce86609a07152c6815253891e13ec29952518b2a16646cd524f80a6015426e524d86260c3419283230512492e3158270a4930c540888186a48f0bd437e5201a40204440c45245880a0ee41dd84ff0b8d3b261698ec899b70cec66d524380aa003a920c24f042548fe1898bc0a47b0944109523b86160ac2065c417019540d674490348ffb18ac14287fca4730bcc0b7523785e63c8291ac44723e548ce0e783590f0532de15b8cb6a4630cdc3984f698c5600347b44d6184523582777c43f1dde30fa917c6eb0b2a3f0c36b851509e21362916c2311e7548ae006854304da09bc15c8cb8a45318ac13752279eb6339a074c0db0c6e35c462b828b0ea603a41365225a44a489c25784b117ad489e5f184b3179548965808af5095a2bca911c29f054a06227f4cfe907f1488631b80db086e42bc90d521f886e11b423582b0a43b00140d8521b8c6e486606d8434a3d741848f54e17881217bc70b521789e60e2426e521584fa0a5c83452138a9e171a908c2850aa206aa907c0db08e6483615481149e1b034c786520b823221da904c5bd1bd1481e31882a70d1d3fb66178fed1b7146ee8dd80fc969f2d1c21f8b4ea40b0a54160810ca40711fc23e84910699480606b80d3031147fe18a82708f271e4c16750fd815243f405650698c6e41a28fec4170c4147ee31882708a0706ac0d4853b000a09b20b6c50302d947e631886350e3905ae27e816aa3ef0a940df41d3831e06440e940cb84b2032a8fac189015d1ff63fe826ea3e718a421a51f18626093419751ef99ce09ba2d9c1db0a9606ac2d98ddea3db076c0d582531bbe070c2f783131eb6366a6b2c3e91ac946be2a391aea3d7123c76850918b3242421a1c359068547a6278848f23cf144429951e5992615fa8f1c4130b8947867e28cbf073d477e15b82bd0cb5477620c844a9bc30d846f0857aa3b72db41118b2ea3b30b2c1384c1f8322011460f51d78a96) (ReplayFast.packedGroup 6 0x36be2c58c049aef30ec72a4d71808e14d26aec04b1f9533260e481969983304462c834499170f2c639c58f1c61257e29a8780928724943c0406192be01844a14c3d866e30f2631cc471071315e29a8faa989330743ed4c3d9846108a61acc4b0ec620fa619c54b22f130661998c18985307241d74c2380021f22369c6d31b2130860258534983300048224b1b83b6418a4d2c62d126125de58d89a501e225da58dc0f301de25e2567c4590f0d29fe69889cb902220e249dcccd00021ea249cc593104d24c62ca8826925f001c2a2401b803640d2494c01b1d11249600d923081d3006c074434380360d0a491c01b20c9248600d9162923f006c81c491b80363fd247ac01b206d1efe00d87be91d7006c89147e580361f92474c01b123d230e00d8f9e917b006c85248b980363efa1bec01b06f922c600d8fcc915f006c61448a78036443a452c01b1b5d226e00d8cc89107006c61048778036451220ec01b083921ce00d905890e3006c567486f8036406a2d8c01b0b611cce00d873290db006c6ae486b80363122434c01b1f61218e00d8fa490c3006c61947e380361f8a42fc01b1cf9216600d8d7687eb006c1fa466f803619ba42bc01b1c9d207600d881c908b006c6b8472780361c9a392c01b0e4920fe00d8c34907b006c62b47e980361fa241cc01b18791ce600d87388fc3006c60c4537803614da3edc01b0fc1000600d80008e57006c39547878036308a398c01b18c519ae1e7834680d7006c035463d80361f6a2bac62d212114d600d87308407152c8dc41a78c6209b20c8c24f03f1063e34486cf06220b7a096c62b1bb1006e0c88b2f025a006c315926510b20a142a88ec3038609b400280dda4ae06c200dc18f161a04b400d883f10b215d406e90df025a3a04140812d10b2069c41e80d3025a37fc69141a7924604b442c812110d2080c0d3863104c7481c3444203825a21641409274834f04b447581a70cd2481c49441a7953a04644f140dd907e080c474812d10b215d449188eb034e09a429a8631038607640ea8787038a03741868129092a0cbc48d82ef0cd6249431e8bb68407437c00d41a78a6a14ec09681c303b2075442c883f0036034c1318121034e0cbc8d282f701ba10fc54d89e122a23b9c50e40dd90d223a406e8882834f04b442c81c303b2034c0908535038a035c31881db0aea20fc00d831b045e0c64101843f11d6248c44d8839034d080e5db8a9b13c204641014535825a070c0ea885904d609b400280d712ca0b2c00d8535065e3bcc16981b10a9e2dbc56e8b7316d610fc6394575825a070c422812d0036076c0ec8c970d4a1aac74f8631202a41bc296849304d6428c1a78a8d13aa15d45b14845825a0a0442281db03aa1a948599207065d211609681c2907f477400d457588aa15d2096c2a5151a499409682a7054a0a7c149828b003620fc31582851982154437491a519ca048421c84fb108a107c3e0875b01f604644ea48458036114422b84551702278c50f83511f923d9408c90d101923ba4524483f854e0a94149801b083220fc422845108ae11545d28bb7170210fc42b812113c60464225886890af0d4441f9265025a006c20c81d91c4e112c77088a6908b20fc93282a70516006c4228b6f087e107c3e0875b01f6045c72d835316d239dc5b84845907e0a9c1458b6f003610fc20f87c10eb603ec08c89e310be276a41fd265025a0a9414f82930036106479c81db0a963bc4090857d082621148d28e9d1d52112c7ad8de91bbe32cc11982f9107e10fc42b892290bf006c21f8a7e906b0d3c1a6851908f904b60c78b0d054e0a7c149812d0c560a142a8883503b60754354832f0932198417782f9243a48a241ac29f025a154414291a50c560a4c7cd921110be0692096c2a51d4a0a9c14f82930036106475c86a50d4e46dc79c81db0a9614b429885290932127489a857f108a469474e81af23da16cc7e78f5b04a6000c2a283bf0c3e377c31a8267073608cc26b883f031a20d40ab843f123604b422b8a72908b0a7c149828123e20cbc4228dd290bf489c0e0485b852621660eb81c290af249431e88e8909f0d642b28edf068920f693981c506320cba3c3c26905da496c0e246e9850a1544809432181b60b8a181c63701b60c3c8ff42e3a4ba0492101c86110e219a443b415d868a1e943ae90b48037006c0c88b2e80372d9c930801b05c6077c0ae832f053e49dc834415d831e0b8c0ed815d161e077c1818a7b03ca272c9308f3b107a2c7422c8203064236e48348cb90aeb0464435885710be123c07188688643063c17a82831636046443588730926123c438863b10d1080e0c782e303b6057458781df060629ec41e8b1d08b207944e58f3b023221ac24085110a3621b443b820301b6063c6dc8ec905de2c7c358887282bb0b8c0ef9261064205741974321853e08064b28c2e82bb063c17181db03be0c0c53d81e51396046484092611e7618dc170883d040636e48348fdd10be32e417782eb037a2b4442b887310b2216c0ad815d048608043c3882b064218e42a4865b0dd215d42d3886e8643063c58d86a70c7a21c2101c18f107a2c7417092611e760ba417a82f1050649dc431887310b22c6c35381bd10e2216c34b824306020c843cc87870f22080c37182ce907b0a9c8589074860718dc93c907285c7)))) (q (q (q (ReplayFast.packedGroup 6 0x388412f839f000606a2702ce0505ee0c6c94b927d0e46388428d92989c0b0bdc18d9297049a345c36786c7242647e48db8229043a38123d1c7a3068d38161998e0514ae29545278a53078e218a702c33316da2da494d8b6a85ef0c6c10e885b05ee47e468b8e0505020a141978249049a08a47d78271054e1c8c38e8e21252a14a428d910d035a1a9c1a88f71000e15f44988b6d16d22dac51c929b96ca0f2c4314faf84ba49ca702c26b04de06f470242f78636216c115832f05024a6c18d885b04560cbc14085f30bea0bdc1358ead06a24a7217bc31b10b608ac19782811b7217cc11985f50a7618c48d28fbd0e3e149c295851b0a2a0d4469182f7037a09a40048faf1ee2035c94f42f790b608ac1978d2306a20a048d28db9046606ac7ad82f7077e05441cb8f71253f2b74509922514722a3482cc04520b14a76137800d208a2d8a94dc5f30bea36e438586351ad234bc388800d208a480c94cc35116c5345e18d885b048e0cbc17c8f5b1eb2339c6f891f9034a09ac15381bd1a2e1c746bd85390db94a5e169832f10b608e294ac5390a9e2252702c0051c0932962988ca49c27145c70984db09be016405384f307353bfe026858f1dfd4a4e12382151c4a084a709c5171c254a4602280b501321c9a73fc0591cfd367e028817701a24a4419782d51b3d4a46028822d017602a2947c005251b11bc945c43720b710cc7c8c3511f92144c82d45f18a7e0d44347851f062217c47c852898b1a14da943c62f08de420a942c5310a5a0ee26c3c0551b0d32de1748cb6a507144c2028532a4f3127435351478b02451c2be5277866e1c9a932c6990c4a456427d865aa36f152c8db8544a4c301547694ef9861606c477c81aea4b7126476752599846107a853c4af0842013c19b8c229bdb0c8c1958236903f162441c881f214d1c5e29c839b073e37b427985f71e6a1c5c36884daa4af14742908fb8a49f055c0a782ed1e4538a6205853290af092411b832503f11ece34987b30fb5097e12d825f1b8d12ce2c884b310ad184e38585991f3a3cbc3098dec804f38a401346af807e00e420a836e8c8319043578e449303053c4c08154a49317ec8a285f6a46316445dc522382e2053a905c53b09a2482c21b520d88e21fba321c6430faf1f5c39c520b8a7614e4268805b23d610d23f7c53b0fde10da903c4cf0869194e29d853904b6194a8ffc1f723d6486a2d8c335074a16c28fdc0d704de3ed46f8496d863a25b28f6c25705720cba8eec70b0b3217e28dcc5231f7a20c4911518385b21b7c18b827089df13bc173815ea2f30c8c195823ca2c732cc12383230479454628983f6a28b0c6c38f4fc78b8a3f1c2e45063809e011c50b4d65a0c641423a7c3df073e0e5c83183ad075216dc1a8834d1aca1244299460986163bca05bc6090e9e02da6a2c00b1a891ff63fe812ca26714f42bf857b0492192278cc2570aee3c62891c6a10a65446e28b818a9c07380c1584981861e0632080c10112db148c0c4496b854e3cd24a7cc5f19b9252e27c8949881a14ca164c4a105921a9a077c94901de253c07a894a81df03bc0788980929325b44a480f312d502de20180b6a21f2c3c5bd81ff142944161118a4a93670a942a4862b1ed63da42a249ad8c6239224c6cbbd22363d3c37189b3131a16a44d65103862644ea86fc60b1c45361629c8d84a1830ccc6248de2a16f102c92a50b19f8a11c482883e107ba10c48308fe89c7b38f441c4cfb8a8e460a5b0c49d19f52c2e5b081d116152a2e0bb810c9513072c4e74a87950e2a2c2298a88a14b226c52450a387ae14ca848c3350e6541fe924818a9fc73f8c592507996de41d621f8b6697df10fc5f7476b848e08e2373c76b0dcd09160978af8816f091405b506f85820482832c51306a1418e0058c74a0b3056c7444fb1821e045424d8fb0a0ab05dc087504fa41e11cc7e7814b03ed41160738544a077331c7388471010a119428990391f9212ec2994f0f8a2e14740fb4e4f9822319c07e4031855e11dc0184c458b1a3112018c33906a20d3c0e281c3001e00c481d888d0af2393c787868ca07714a424e8e4f0d1a17d483f45df8c06177c3ed41e183ba078419749f38c5a16644f950398866430421b5037867a18cc746406d86720044681854b03de03fc036903586d200f2629c4ad10c1301e6299133180d406e2ce837e9feb06dc62ccc59068d3f5e20384131f3939e6138826d12ca3c9a698c04d00011fbe1a885131f9210cc4b1903a853b192c24c8e9f0d560a7408845d390261fbc3498e790ba638342af81c706a6070c1a7828b08a234c273cc69310261fbc722867108a20a2c1a781c306a639e27e8c3dd07be14cc27d85c50b9a094c78c4e698db639a46c54fcf855247ea7b0c0591ec133ae02b817f1c1113c60088cea82a713c4224846f1f92054c1a84fcd81a648327e5c4af10ad3efe0878fb1857604a27d5c58f10c10df62c5837c9f4b388436a4f9fa20642da7a5cc4919793d1e22c90549e77166c6364d038026340a795c5970a8e0cec6364f0b8b0e14da775c5890a6d3ba62a7910c9dcf11543c34c9d8a9a3272770c0591e8d3b7e22b8c3c9d5305cc38288a29d1305cc7eb883e98fb164463e4e7d88aa30f272dc54d1c91395e3bb87e89c9f18b43454dd998261f6a40bc0490b16205a6e9c45513dd) (ReplayFast.packedGroup 6 0x1b746a483b90a66136402e84850942127409581410e6a13bc49380df10e91cd64428889110e21fc44084eb0dca14241ff8734920301cc64e8c8706760cf4488831d0a4616542a686eb0b8e24043138659081e0ce4476800d000e45ec16182e9065e185c307825704b223648bf803d0cfa4872488c5950dd6189c36b91c709e6145c0a584d8920301cc2ca86eb0c4e240436b8ec7238d24068bd80730c4e153437586590b2a171c4b68ccb0b2a1bac313825b062a1b7436b85150cfa24448bf40738c4e15343758659193a16542e3840f190e0ce419e88ed001a45ec480807304b61b7436b8515062e19f439189118c1e37ba480c5950dd6189c08a810f09424ae418b867d1c3e4adc305872291db124c38691c70cf719ec68a470d89e6479a039d17b0c4e15343758659058632742ca85c7190e01cc433870c80e70cf419c833b081e1654375862711da01cc36b89010a26328c1f8860f05a9240600580b10156092c8b74073881e0cec27983b9067a003400584830a2a1b4405584d900e60532476c00b238e3f0c24182e9062202c45e080aa90cf0cf419c847f09263f6433d91c68e1b321c19c833b193a16542a686eb0b8e103c38683f310cd236624e836e90cf321c19e800d0672001c005833b193a16542a686eb0b8e103c8bd86270cb20a0c7dd8ccb04e20b647b48ea51bde185c12b824d04b2431401c83b906e613cc41b80ef154a219c454841ba546106c48948a991b223b40da88a888370ce4951841b1221219e47f88fb08362402077c007007203bc94d929e906f0ce4003803906e62a0c0778977106e219a4bbc33906e625dc00f929f15122742386cc9d0b2a153437585c7081e189c32c917b05861c3430b8f270a2a1b5c16c8dee8e1b14a4386868f0d513c9e8e38fc30e2a3c9a3f2c3370fc91c36294870c994713cc2898ca2a577128475281150a2e14ca643c6270a9a321a95bc5950dd6189c95b85152573096c36b52b784b63f0a624c3cf0b1a31241a3500b88de0d2a2d7c5870b5d3d9e06d82a91f9e11cc80586370d1d17c628884810a5a1372156c339055218c47e785f10a890a6e156829b065d37be13f8f66984b0044612479d89a6383c41882dd199619546f786d9062e16643ce9262a56b167426783969d1f012c74752b388de0f745b0834ea413103c90452b180b241426f5c2c11bd53f2e0278fca8f37015400a879b001d4abe1978f5903ce06a2797c52b0b363cba956c051017243f24c6c28b13194016124831320091e1622c811906b21e1480c52ab89a2016c73083990a7e0f741e88435086e260424784fd0a651e8e3d18c6898c311641478c60a5530eec67d901f081a12741b8434386660d0a677c6eb19dd4a9e1998732a1a702ac86980aca54b2ab421f8aa4a5470d0455052a1800600ea41bd29f106e2a244f64837803a007c41b470d8e1a1c44354832d0c411b1e33e86c704e1274e4e9929e9e5f0f8c797529f939a2c9c0e78b08a53b40643d390a2a53707240e589da961707244ea49d3a5362c2c4e9529b8392072c4fd52998b1e0f2c4304e5f805a397a8e9c6cd10911b9e17991d289df1b9c277529781ae1ff294ac0d50c6e0a9484bd09704d949fe0249090a2f7189c2a6917a9c57072c7154679867a3b3c7ff8e490cf231da93ac0030a26145c058521d9d5604428f4c3370e7147861118862a38f189c2ca91c6a38b0e5c8f483509e970cdc7a5513fa12e41a2678c05b098614ac29387dd19e20e62881c4c30a56149c8ff81f70b2e14648e250a3866614da843c12d1c3e1ba26eacdd513bd344e68988628cf3151c29e853b0a723ae493f8678a08f1a2c34483111eb940f6174896524e644fa7d7c32d0e7614e46c282570b013af602c8ed29af3036c2388fb11dc51f5e3eb8d78986b011c61a407d80fa3af403f4f71854e332a79ac407082a02aa285cf0b079e368a254c4a90a16108a710c4a510d5193629d868b0c9a09b2702c36913a9029e29080a7210d369e02a833d207935ae2488ee285db253c69f82ed02dd314e2c88c529367034c4d943e987d2428a084c109069d1f8e1d287e29a2f16441e48c5298eb071c715498d84e63e4a3acc73d0eb125ae4eb88218b1627723f9c53b038606bc0e0910303591c868d19274846308c46ad831703891c760288da68e2f036c3fe46cf865e3d642f9c1e90359140e319833d18e90bde15881d5065d099e193829f03f1068e381885b06360bdc16586cf0bea17b411985f304560cbc8b782d105a60bac17792130346099c153826512d606f475691b70e3e10dc90881a906a2149c294800323c21c720d1c6cf0bda0bdc18d885b04560cbc17585f305de484c8b788c505da0b4c16882330bea0b2c381819320d222fc0d181b10a7614f42a8826d001241146b58717244a301c26f83bb16c60d44228850316e61afc4c68821066a42fc29a450397f21fcc5ef41a390b60bdc367822b22de0c6c19782eb0a0622fc83485ed0be60bbc909823305a2231416985f505961c0c0018005000e068c0968c6d0e3e3cd4295839f1e3a1c7638e90bf16c91c765b18c070e3a21dc5dd8b9d174e2ee440984531c891c767b892250d7e14d441046cf9a2e0c6c8fc885b0d9e1c847ae871d0a520a9c82388bf0d561544142921d02591b3e17b900b1a2e0c6c94b86cf0d8e0924702927d0386)) (q (ReplayFast.packedGroup 6 0x39c29d8539001a071c7518e55069a2f12448c54901ce14ec29c800d066e2d7c13d818503863a8c1a680db177d061612e8891062a06123a3c04b02e6021c076812b0a921cac04e83370e8e2d7c61d827b1caa071c0e181c10626061412e88909343310c111828b1a99266619a858b0fd118ee4d0863b133133ce0738b6299d707fc4574cbf801202e4956830f861e02a265bc8731bad318e0258c62995720f43a9910a98c73a3c3934c49866a013c29a4bcd809a14d25e0c21d0e552d7e06d8bde96b30d3429c800906a20e7c688839a863b12b418e4b5580120d4486390d28af746842bd4b23a3b628e2582c4b70a652a9621c803b20f12a2634c88ad0d160c5c8044a878672189c72d465b8cb6198424c8e1e948740f413849d386b2073c3ec8ec493a318442be4977850e07b40f4832e92db00240884107862a041a0f8c249037a07c2390c22905361c824a5c26f1df2069a49dc6990a92327c2c0893588260dc2493c1d1032d247e06a90b0922f0ccc49d491380963a22488d22f00751de62a4877892070364955490186663122363c6770d8d142e199850a8967013c25942f785720bda3a7c59d0e9d23fe2958cea91f70a9c859467b8aa219ea156c0d30559099e192826691f30a9c8dc48f38c6a460a477c0d5207500c6750803091db0ccc78548e5867633ca46fc0d32409236642d8f1091a30c3491348cd960a23423cdc33b0f3522ce2068e5e915b18948a648a98a924992444c633240d221e069904e910b034482a4881801a411243fc33b1e7521d61bc8dae90cf004c8a040ff8a9603fa429c54b2269211e2a488f2906f15248ac408581aa0212304c2b90c110fb61f6834c90570bbc8e948258c5e4a3a3c6c4f325051cfe06c920a8e6b03549064715892e252a372c4f5213d1aa60698fce8cfb148c8bf45a38eea168a33dc01523211886199891e8c0f1a6431285490cb20bd48ac46058d16146c3444287850e1bd47ca45cf882a00d48c545099e9a0702013c359039e009c6c044ef8c6a460c8aa44eb866e4962250c005168a2c8c77d8bcc890f046439f875b1e1235f407d448383fe363a0fdc1fb03ea0ae40e2441b86320c4c086431d98c6108a18dc1ff14850c46086848085b7146428d85f6856710242ff42518e163c4a120c3b300fd082612a832e81df02ac1f780ee833b09648fe419b865608e2080ca8702022d6422a8b5e8203115c22c8b5481df0f6c29940df8a2e0c3c0a5818a816f146c89b4073861a37c201dcc8722f601cc17886270a9a1bac32c82c30b2a168419d800b000e0ce4006833d01be00ec0cd819d016e1144120832704a608241038247049e09442e281c1007a096c0808eab238e04444b690fd106e4a143548575047e03bc2508aa50836121a120c2c30c4e0cbc65b8311238e1a3c354852d239106762ca86dd0dae145426c852d0a5e13cc35485c50e16094c310419b91b210348f140b78c4e1bac8bd854d0cb20b0c03980df067a0ce4003833b05e2165405b830f1eb61ebc108832f247a094c12d803d0b8a3aac48885232402124c33d40b78076189c375917b0a9a1964161807301be0bc42ca80b70b8a094c16c832e816f0b0c05b8c93067a0034003833b05e204048e3831b062207047ad825b247a00f4755810d10ce22a441b410189e6136429583b8816f0b64108403b8c4e1bac8bd854d0cb20b0c03982f10076094c19782d90076189c375860b233a00342ca8dc704e100ee31386eb22f6153432c82c300e60cec2ca85c5007606747ad900f0afe10341dc84f31a920c448e3403b8dd616542a685c50c4e1964350919d01be0cec039917b058602dc080803b0afe0dac0cd82110772149c27991388337189c2a686eb0cb216542e2833d067245ec16180730d42040401d857f06d623b4006800705e20c9c10983b500ea430c01c8f270e2a1b5c65b92ba807701cc37585950a9a171431386590d420cf40068339000e45ec1618579049e324c1da83b300ea430c476803b1e4e4adc95d41018b2a1714080857f0f5e093c64981f12186259438a86d682030ce465540b78dd616542a685c506720cec1788101247a324c05b92a88203084410490c31d2e144c79340b78032174437585950a9a1554003800b05e2168431c86ad0426324c1938241048e15fc01c85f91d2a101c3888f77197e021c05490fd09c602dc08080ed0dca2094415878d0b9e181447788ad11be0acc0da83050521037e8bd807305e2189c2a686eb0cb20b0c2ca80df0b8a120c16d8079063902de49a80b710a501e617887af033601e218dc31b1be10c76313854d0dd619648bd82c300e60bc42ca80df0b8a120c16d831d067601e410883b905ba352218ec00d00163d6c8078f2306220c740a64079801a002c1938311063a084c03c814c85b70cec2ca86eb0c4e1b5c8e382db09e608441dc44838dd616542a686270cb245ec161807305e2037c24182dd0dad120e2ca85c5081a0ecc29882c309061ebc2bf86a90cfa332a243c8ff11f623e446688471206142424384eb0bb2181a250c1c1126a245c47288b30bb2274a241c2c30e1e479435440df8b2a1bac313825305aa0cbc36e86d70e261c5438784c101be14c430a86a881bf448c31040738c4e153437586590b2a168431c86ad193a171c2078c8706760ce419e88ed00e6244424185231202) (ReplayFast.packedGroup 6 0x2d948288b6c806300c406b8b670942162c3da8a39009a0cdc00087c90bca441c0ba91088bcb14d43ba81cb1caa43a2250c7b5147201345b383370e6500c601880d715b62d9c0738b43001203cc5a69051168a12bc3da8a39066e22c43e48f49222e162c6eb413981e6039c0048aa1155641445514031827200c46798b6701a62a3406b80f30f6a28e456e817316da0f7c5b284a1043a071414582a716e2115c6c487fe8ab3162c7184139878200c62aa8b67006204e43da8a3919e62d645b2804d06a20d340768337184612442288423083e12b45b98aa5138a14ac7eb9202827303cc5b6403196ce33cc1a6835116b20d4c2288b6519e60cdc0048a8d01a200c456e8b710ffe1f0448d8e770b1643a2079d0e11ec603cc07081390ab22dbc2a88b0c8ab333cc0798139087e1bcc65844a1866e1caa09cc5e5094215540798cf30832174409c80d30a9a446422592a50eda09ec88f8747038e070c284829304ba0a9c4cd86a50ab11d1e13d8e5504ea1dd425287550ed230fc50345e58942064c3da8a3901e633cc19b85d10a7617943958c6307820f2c1458b59038a38545e79179064a0c342a68fde8bcb1284079821d038243a4098c1c70261128667983370f6a28e425085e50e8e447c5ac83c110c51d1e1e58c8b1a3232b22f2c4a10f6a28e467983370e560f041e58b5916c9128606980f3066e1ed451c821d038a2a3414582a711d2115c5b840f3866e1ed451c80d701e6128488b8adb0096230a250c0f312ae1ed451c8f630096088c07980d701a633cc19b85d10aaa435c88390f50b42180c0b9823b0e9a0f041a683511db63b644b740f381ae034c21f895d0bca1d1c53a910915f203cc2504747887e17943da8a3904460cdc2e8804b0e8e2da486b8cb08e8f1ed451c804b066e14e42a381391c721d1c7cf45e58f6a28e411180d719e60cdc29d85871c5e21643f48d2708a21cdc1a88c4307820a2c2f287030cda1a3c6ae8afe92bb25745a587b51472035c56d804b13130cdc461495d8f6a28e406b8adb009610fc67983370a9e2c243b68ffd124a20f45a28a110eea1d4c5e149579b6e2da2448c4af10dd1f362a385491ab115662ac899c8f6b1f3467980db01ae22443da8b6715ba1db45b647cd965e43846798891066a1f342c5891b1ec520a619a858b0fd21ddc21f8e5510b207242288e05069d1f364ab895d0f9a3674079c1cb01ae445421f8e5504f607343ba8e2b01e620a24aec95d1dda2da24aec957039625724bac9431cb1257644884af21d209d613a8f4892af32c44ab8f6292b3039c55080d115e1255e448858b066a039c4ab855112362c822f0c7f50bc1255e44884af10de0cd4073891b178925562c583a51f9522464488cf292a312947b048919e522d923b6c3370b1e246a3a3c00900021cac3e483c11fce3d22379c3370b0e21a442c87d508a20d3c1a883530782344c6cc45718b1615b602790908943151c5b4444d866a14d445e40e196d2152c58680e121dd0fae5b28175895e3d22070d0e116d2152407080f784f62dba070cb690a922dbc07683eb025610645b48549089603842a38131087e071c0e181c104ba0a4c10e80f702ea35640908955023227c43da89b887d703845b481851b3a035c2a4854701ce00245788afd15f6356413d80db20a21ed44e48af515e642fc19b843f195503860708d9d01c206145b485490a8e039c06b80db15e22be457a8afd1ab2161c21f89c90f7e046457f90ff039906165b4854b01ae2b4a070d0ef16d215242a581b301ce03843b68b210b0e036c5928fe3066e1efc8538b2d09420a9c5ac8f29038a0f045e08a3481c32da42a480e1043a07040e3818504cb04c45b7418581c208740e081c716d23c040e2854916be0fac72a877504f603b4095826502e6061461043eb81c208740e081c716d215245af8e550ee21d6c29d800d0a723a8c0e2825d05163c040438175069e114406d90b513d503865b4854901c2070c0e38b6f21c204c613d8e550eea1d543e3843f1e9203ac098892484cb26e452c811901b6073452840e196d203dc2e885490a8e11340708a5514b2161c06d82a714a2296c21f87be81c32da407b854904ba05d41f583d901c214cc1b2834f1d7215b2070c0ed16d2151c2a48d591e520a4c090829f054e036c095810704ba14b441a847d0ae2070411480e116d2152406d82a704ca0a4c19786f3244a137c3a3827b12ae03c44ba4747a1f2115c5fb46f38a7614e437940e1825614ec29c80db054e0994149844b065e0384379c6f31b8d038691284df12b2267c07089ae8adb0f641f58f290a8e152412e80ed025614ec29c834919fe3d5c06d82a704ca112c23e852d09b21b7c912856d132a2544070898e8adb06f483b444d96d2151c2a4825d02ea3564145812b00120d341a88b590ada11447e98747089a02c23a3ca4f137218ee19a804f1089113618985d11eae2da42a4825d01da04ac2a3853b0a7208a440d80db054e099490185110dbe489422690f90fca2fda226c27b02563f4c29d853901b60a9c13282930896480c197851112ba1b7c17d92250c76268a0bac5490a8e152c0738bc502ea09ec06d821708962efc887843f131103de076812b01ce021c0b9804b0e8e0f0444887270e4a1d243ad8c3b012e02cc68a81c30516318c07b8117023211344f34d158a92))) (q (q (ReplayFast.packedGroup 6 0xa464a4833705220c1e2378b6685232f942cb833717c22fa464184270856486a081c94917ca01a42cb8841066e19948b88a53195a2f745f18bd917be1474382854708ea21e4655853b020a040c34a8697121e23c4451830714a206cc6a381c3117e0a443c7879706b624141a485771c4a3f1a1adc33308020d6a528c3370b2e0dfc528806917ba2d1c111823b11cd32b6529894917ca165c2388aa70c6e320a655c879059224f2529c0ed14a61472650cafd17e22fe47548a588a3b25245f280690cca45c42cb8841066e2f745f18bd908fa1c141ee851d150e228c1bf8e251f0224640648a5101162152529c0ed12922f94034866522e2165c42084690a763d547308ed90c6e320c5f38beb14a63aa457b4c838a8e318e19885448f7b422492f8124874f1ef41d34c578e0a313e2aa86930d4624f25f2c33516c92c1623780b6950f144428c8396944b3d6c4b385cd05ea06c2420c841129126d619b8b6692930ccc5b148ed8c52396a420c33708ba2d9a40cc58b21211d3e47683cf1c811a0e85a8c4f1b2501a6958836500d22dcc3418add0962414402a905308a228e4509804518791a0e02d90508d0328444da81cf144913e63418f30889313e4224455f8aee47321efc27105d209b21c8c4c316090d961b28b6700d20f7c2cd834d20a6124423784690a760e5c25b83910a6514ee1d683a90a650d965b3806907be166c1b2839b072e015426184b7069a414c248846f09920e46209924886cb414c1ef834d08d2344438a921a80d70a3c6c58de70ce901a61ef834d067601a4543859b239e2064829849120a2010c4a48ebf06ca0d8c26484bd246a0e5c1d08b6716d60cdc5868a1315ba07fc035436587be0d3419d80691d6a2a1c2cd91cf20a61144828804310824ad41cb84a5187a2d9a034d2b10b360f7c4a491cf20a60e441b2868111120d342488dbd099212f41cb83a1221a3e042a58b6b16ce0cdc03444c98a660efc288839687230f7c1a69053092225241c8888919064ad21c8c3df069a443429d833b072224c45f2905308a2166c5b88b67069a0d4c5b78d930f822da440687d90d2639142af87030c0217da1c8d10d0a760f7c1a69053092241444a4859b0aa61d3c2648391097a14cc209906b0bf64a4c1788ec89293002482845f38be60cba034cb0d142628e403489d48637280c18d8a328d830d341a8847512911a061ef859b06ca36f48e284f9077d0d961ef859b0a8e3a5486f860b18ae1a048a28d650d8217141d483ad069a0d94299468187be437c2a3833b20a61a047244c5787be166c16d85152369259e0ea81d7065d251e14990e492831ecc6e58a7e8c9315243158f6b1b2e0a4c14f832f1bde09bc177866080cb093c3244063802606b202fc05f1282018c4b3405f80be01944a3418380b23b847b083e709e61fdc058818309b5308e06d8ebc8ca714e431a82d9185e36e418b86531b81302622987f8980b21d4602858918113086018853b1e092f3e83084970a652f36018853b11d240a431e4bc380964a9a09cc70502712f0624c8ee296bf14640554ad38eda0a4c4ce80310a762bcc71381d900262b4c5af8281247e432a5afd1ef11892006725819685770d8c1a6840b00820aec4004b5984e60a2c83446098c12172a1dcc40507712d364008040969716443f44b2580621fba590cdf915ea1e02485c2a912152be63788f8e924f249c69d8d80909f07444274af5866a2f3248bc3c9122d2bce018853d19bd2b4e71381d9013d242e018890b1d3e44aa554cdef0e8d027e001803f0072027c1258d0c954318d413886dd0db216647ab4a5581b60c8c19582d30d4a1b642cc92628df7036c37d82f51d91290e4f9857505a61bea373c00500060b74418909d09aa1b9c0aa4a3588a6281e85187c71f15279e75689e693d714e4197926b045607048f6926693cf3ccc1a849cba43603646dc923702a9271639f887e9373114c21f84ea87f70f241fd49af88a627ba4d1c45501f9267e0088094933b0a943b6416982d213dc91a499b81b618dc21990690cba0af433f8eb6932b290c13642bf857e45ba019c033021901d603a8dd0931f015c058496f805a1054067495d85720afc83441f1857207c2064c411019111ee248847a89430c9c25049598b26151c748495787623b8248dc1e103810aee018853b05760b0413648eb8aa2335204ac33b2485024619980911c9e03f476b875d012620f2048c33311d61ea41a380950122315a475c737205a023c60848638a7614e46e24829854e1db23dac693139619c23b6d273006214ec73c8f3f04d91d361e78d328e8f3b247608293065d1bce1e38d328d4b18d413886dd04de0bd415b832e8bcb3f141ce83ad0a6510761f28532830b0cdc20e4121830a04822efc3e30a65128612a90fc830b0b1465041398b0e177a079cd3111d503860238cea8063036c5b3803101c22da42a480f3001233cc5b6905116ca039e83c90a681c300c407080e70d4a2da42a384a112b206142a485e501a22ab441481388bcb00c40c280e701c21a945b48547094225642a480f300122bec57e905110522bca073c185066e2da42a480f30f6a28e407380d715e22bf42f2843f04f60134655800113921f2439684511b251a9654280d115b5128657c80d1155100c601884a119e51796004911d20a22bea250c0f30012) (ReplayFast.packedGroup 6 0x16745b1838f0ba20f848d891710d2d0c1e5f2833712920c1c8d844ab9eaa2d8a1c7c335071e2d92221c63701b64a2a201c0d518b50ff61f091b1198e0c6a1c7c3fd16d90e3624b8d6a87133b2c0048ed486df166c1cd839d07a60e421aecfbf02290cc655d8ab50d262ae200ec335003a2d92067c255082201c401580ce85cf0c0c0c44253866e0ccc5268a5d06ca402c52b871b14b61c144734133985e0f7c640401d826600741a88948848b10dc21886292129057e31792b321b904ce1c489b503ee007619b894906ca2db400e84ab02661c145b9413392920cdc5b3846f16e1049e206836e803b0ccc00e8b6309560cdc1b2830722e100763ac81270956040c1988337066623242e1893f003a24dc20790ed04a648248cc836517922efc3718bc500eb18a4416401d86662d8c39781330956049c46485c3127e080445a875902060cdc1998e7f125a01d427388550806057c1a4838d120a47ac00e855b12560d7424487ab0cc61f2c29284430a0e1b8c45189f71a1e01020afce7f066e0d941cf805522c6070459188e682670cdc1b282010956049c46481030a7214fc1c5838f123224b42828133048a2db2099c92d0b8624fc19a8cf9048e222c2ea805d026623dc18682eb0472085489d91a482670b9c2738133096a1adc0af45d5842e32cc67381a51af5049e19b894906ca1be41c78759024e0cdc5b38a1308d21c52093c53903fa0804255833703fe2dcc5b68b67161a305c23781ab00c62a348b88b7113aa049c38285d48eb3040c5b546f982062dac19b894906ca12ac08183310eb207fc5b98b6d16ce2c34237917116e21c144758b6f0dc61be449f475982062524216833716ce284c38ac45d07551c36382806a8ddb14fc21a45d5823221e2122c5d504891a562d288c08ca3093c419450f84ae143a100c33716ce08044a484711519176602c83910a660e641d58e9301b20d6a28ec015012908064a48337060e2dc42558b7301da2f94081820104ae14742ec84810a4e14ac288851923323b4402a84c88bb303b4100851d08fe095c5f281030a624664311856b0662336228ec25717ca040c19b83650a1f3c646cd834c840308044da442d8a4e14ac29485110a321f0c26442458bb2239a100c9490956143c8b880ed17ca11a4100824509a20e4c25b842c848b14fc23480ed17ca091406c84350a3a0e2c2e7c3e11205147602d839908eb1c541a6424588d203b45f282450a5e0f44216c5cf063701648698f7b06990916234845d01da2f94299824500b20f848698399069a095401a83ab019d091606d80ed1db212ac0819235086a328492984fd0d2a1c14451892d127e222c37182448403143c4a4846908ba12ac8b880ed17ca0cc41bf865107a214cc1c887c3085a409423a8201063511d602d851d1cc10c6e5f283910a6648d4255917101da040c76c8ca10d2a1c1423a88a310aa239c5b48b230112076c18d821711911a560768ed902062fb457d8a570dc605cc90d9253114119465f2837f01da1f742e7ced9040219442e7834c84030924802823d040208ea328c6510d2a1c1434bc9370bb2246234acafb011a295a328c8d31086239c44787050116295a216c0310859147628089808a1f0ff45f244e9a16a1d6478444bd90261d7c85a44ab85222f92245c413069902360b9889710760234447442b85861cea213c42b1b890a464a4842702060cdc2ce8365052226d4319846908de133c7d9842b816e36b2148c337052218cc5b342919292167425e82910daa0cdc36e848d16cd0a4619b84ff09f60a42213cbe5066e1674213805b09aa47ac7078b66884f1674213862702060cdc199848b006215444da84cf11124984328821702d21b742468af11446443c215448d86ca2c12245c59d0c4e318a213c9b5084e2f949308031200510ae0ad887a884f2f944da86270662167426786d5084e191c74c4427936a167426786270daa1bb40818333077e3f1400488890ca238fc5b143fd86660e9e0348b6286b7434c0678e07064e37ca081cbe502060e9c1ad803b238e133c25e90c8874f040c4a48be500d2165c420851b0a7626d423792b50c66133c74c80b707a2494c36e435b908225245f2833706b614ec2348b6686b70d6c5f28597150e040c4a4844b256a18cc26783d124a61b521adcbe502060cdc148ce9916cd040e420894917ca0d6c03485970b42040c4da847108d211bc29d91711eaa3b641488397084a0e441fe842b0a9a109c2aa86a3074e12aa215c84117ca25244da859708d214ec14883970856318a1d3c5550d460e9c2458aab02e6295a245cb7108eb1c146278ca115590e9e19a88931146227c44b889d0a1e122c27483a6852321044a48be506b626d42348291001211c42cb853b1eaa3b64034846f22e2040c2aa85a107a20d241ca853309c648d43518427095611d45f98aab14ae12345f844ab97f62fe45588a5d091b1a4c0b9889e88eb11d43828b7088eb0cd44878905125a24f420084ab091a0e9a213caff16022bec62b8afc852314ec2cb85e505220e6a1adc05b06b6106e2cb805b210a0e6a1adc597075a0ea43868ed0820726d4081854d12922f942cb86291c7d040e5f28597020618dc6418b6885230f441c841038522040c08b894917ca01a433291710b2e0cdc5ee8be30a3a1c141bf8a511a8e034c152841b1c29)) (q (ReplayFast.packedGroup 6 0x11bc221464d88ee0aa432682ac803b00745a548c9803a25023ebc01d0fad04e600e8138918f00745e643af803a0eba3dac01d0f69230e00e91e081c3007407048c1803a3762079c01d01e522ee00e8a7e916f007461a48b5803a4a2240fc01d103d22c600e92908f6700743d948af803a38f2451c01d1889228600e9058913f0074775489d803a244a44bc01d1ae1006e00e801a81d300740744893803a24a231ec01d0c79223e00e8c1e911b0074490488b803a435a43ec01d11d121ee00e8e3890f300744614869803a22c242fc01d115d168e00e85a290bb00744344855803a217a1fac01d07e919be00e866e903b007440e4849803a40ba422c01d10891c9e00e87268e4b0074392483f803a20fa41ec01d10791fa600e87e89073007441c4739803a1ce23f0c01d0fc114de00e85368fb700743ed4001803a0002395c01d0e551dbe00e876e8e630074398412f88e604ba421c031100921063fa917c9077071c8d34833839e177a416c453187920a600e8c28900b00743f4877703922004376431d803a164418e47cb9d2a3ccc7f947c38c56396a18ec453063914d600e85348f2f0f7c3cb47ab85d21e5e16f832505111e3e13990668edb10e4252921a85f70bec1a7475f8b162b9a3acc595007609fc6f7864f0c2e33bc74d821119251d2e2388e7101aa416a399c28f0bbd1cbe0e585de8e2b0ce437cc6351d191bb60e485de8d9b09cc73546bb8eda3132088c111038e412a35bc85b1eb6484225ec4bd0f9d1ac664d8aa8853720a463642638536098c19746978c620a9c4ca46958c5648a4136865b05961b8435d4687803a07040e1821d05160fd46aa8920856b33ec15a901e8ccf37bc914466388aa009a321c47712160ab230dc45306b23c1c6c0448388ae0a3c85a8c671bf1028600e8e57090501b600981ef1f0201b46e690350142032a143c28712ee0cbc30b8c9e8bbf007468e45db8c361de22ebc01d03921f6c39c8c13187606e44c68cc88bab18dc2a88285025a36e432d830b10561b342e7c6f505bd170e0ed885b050a1c5c9088db9002a23446ef412f83ee3b8c7b382a9241e31dc09744ed8c52449c21a803b09d9009e08c80268b57007432145a99ad20cba2d2c01d12be310a17dc2fb069915ce06d863708e2416c73845258c6e425a286d0951c3513b627a84dc891741a477c8db884cf0a142a8862b025a196c13382a505ee0bbc13744858c5e4a32214c5491c7d105e6c683c71a5110068d790df0d2220121fec4b924690f5629983e920d902363858ecf093202321cad03d04d90e4e6aa8c3c83bf0cbc0ef82b08713030c0ee8038866f11c406a843081230a3c048433582fe02aa199c01d0e950c1e7c2815685f7117486842f998b206e2148cda32145094e83f810e84030074399418786c614ca0b6cb1314f639c4587401d866a00745b24123a4ba048a097cf0f1c350236343905d0d1d022e17d816c803b0cdc5b3801d1292022c081808d05220e22081d1b107c201642128398811b02340458d0b003a25242558db920d20bbc18582de811b0c1c0c38949066e0d9400e84ab0116238c04683d107ba040c46b88cf09da07dc7b784b7072a0e4c1c8888f02be2f3c24284990936143438d88cb11c2217420088e682070c1c2378471084a3b6438d88db1fd2223c47384fd0d6221f40978b00811b0c1c0c388e3011600744a484ab066e0d94081820108de11a423884251db21c6c1298cf711b6239c46e85250d62032c52e808d160108060818307030e238c4a4833706ca007418388cf04a6237410088b70b562daa129c01d060e233c2d28b6a840346fc1a5410392920074081859718d60e6a0c3c949030e040c1a881870b2e040c045833712920d9400e83d107ba08ec8bc834f164a3d947c88bcf1fa217342e287c30006185c77d8212830f061c70b8b6b0666091c0458949066e0d9411d917907aa08f410a83131eca005428e8efb038610a40ec888c830f022c00e8949066e0d9411d8351040210940e18cf70626458c11e824d06662daa045c01d129212ac19b83651d32486c26184b707fa0be42cb839316d6122c045823b06a20d34100845d038614cc1898413047a091c199408b866e25241b2801d09563a6490d84b709860ff417c859709160e4c6638b6b030e0c1c46788d3111e238c2d585a5116e23746f484170826210c0458252891720ac42482f51b710be600e921b096e252425584c307fa3a6419b8365060e15cc1cd805518d6040c5b5848b07aa21248bc82f9119e22dc2d488dc87ab0c1c00e833322c60f52245c949003a486c25b84c30ae60e6c635845d091614ca2b9d21b12920f441c8845d1dc514965558ab10e0a2aba283c6ed1cc1066e186819b05bd139e02a807c896b03647db8e6088b70f4c2ef441d85de4082200c66701e2100422d4333803a0ccc20e85a70b56242220ec01d121a16a449943d5919e238c2d288dc871f0f5420e4333803a231c34a88ba860f0ccc5b1830717ca0e3c2e8821d003a12d459180591eaa0f848d885390b2e0d3405682011db609642b99146896b0c1c1c785d1043a07041008f19069d12ae02d84d11cc20e6460b85ce860f2f941c785d1043a0c1c2eb85db122a25241f084ab16450c1e1c785d1043a0c1c591894909570704100844313690c1e5f2801d066612ac1838be50666) (q (ReplayFast.packedGroup 6 0x2c4e00d8b6515532a948534975839625d253fcdc104dd25d60dc8aa9075d249e4458b869223189c48848d38b2a2c4c5b6484390221002213c451150e2c721b2c6330b3a0cec1b28d911c7e40dc01884268da30d643684771816a0d640e78f430e491b9e66e8077129d1b460e788548d9b18d4421914a879b2b7c0348ae880370f3400d833b0dce333a309c8310d9a332a216c05b01ae10b228fc04514710f361e6801b00b6135475f859d01ae18d416e84e70a3e1b7a273cccb05ba357c0ab401b80362b72216c33b0dce003a1e6c01b079a016c56e43cd803603b419d8d9d001e1b9c56e43aba1460be63e387a708a6410a00dc01b1619009e147845905f1006e00d8027085a167402a83cc85871da41d884e681c329fc54c4027803610b409580e105860eac22a80ed0b3a0cec5b486350396009c4ea8fa90c260f0465e82f91fea1e7c145821d187632fc8924613867641347d443ab80360154216833b0755168e5f486d1155d0eae54690ef16d230ac7d4863503962754493835908a63b345b8877111a50b0e070801b085a167419d82c3075610645b88c9119ea151c83c8b6f16d643ac3e385a28757115402a89af051e1d8439b80fd182242d44ea8171043a30b2161c0e1003610b41d582c28c0b072472a8bf68587167419d8b71151a33d416143ab80aa167419d89af0eee1cdc54690ef1f5218d44ea81c903720a2c56a84e081c3006c216859d179a0eac07086051472115402a81b30b3a012c69e8787078238941cd8613164625d45f340e18756038451c46d181a62c12070c04b01c10eae2ce842d00362f3419d83ab0c0a33d451c8b6f10d21f24875460588aa015485289ee8757006c216859d06762f7c67a8a8d00360b0e316859d202a1aa415482d305120b0c30286890d161b4423383ab1ff12f7e2ce8b71179b01544d7889b1471159e0b88112894f3b841f386128037006c50943cd96ce18cc4408ed2813b32445cd401b8036308c5b3804700360164216859d205a02746e9804701c32da48778b04813b167402c8047205a26bc31a833b16e23a342ce833b192240b402c862113de206c22883e70acd019e08b80670166010200dca39013a2efc2168a1316d2072c0708b6700362d641d740e196d2072c2ce833b205a2f3400d83af051609cc7608009006226bc8158b70813b28e404e8bbf01c210b21e1c51b1f65038631a833b16ce133c06d81f7243611443c383c1079e4ad45b68e931d6a42ba04ec42d177e28e431a859d067602744408e8d14262dac0708273034e40541458a8d08aa21f204ec635067602741e18a12813b40b45ef809d1766034c69e8a9c878740b43e487a9124a204c35685d11d6a3fbc5b58b7116de03842298e01105a378c8cf83c3079a129c244863f06110276816809d17bf1ea470083cf16d91d2622c8a8685930b242c1409d8e4e1d2481687a9176634f41e789f9044602741a34bdd93f22e82554c2731551027604e828b08a205c408a8a9c9563012c558442d96c601a480d8bcd16c6406c2168d8700d22f7451c8bc580962f125eec4650e5a118c2288a39179f2dc45438a8c979b2db451c8a7f16d110b65b1901b177e01a42168bc593aa2db455a8a38885b10b45b18bcd203601a45df8bc4979b2da4396833b0b3a364480d8bbf107a311c228841917932dbc83a841e978b06cc4928781164639625dfc0470096280a5a5c5870fd12c4e30585471f8e3fda582c1cb124a0ebc578c781157309cc0dc8aa985163b0253fc04b111527e602585a492930a2c424c8cf037110be0258878885b2d9c19d859d085a10ba213c8891daa18cc267859d084d10be2178a7f16ee443480d8a3f0096088c5548055129227e472c88490f0127e602589f9156b0724558c8cf1c752aa61118b931cb21e044498a1894ff174453f85bfa00600c476a8469099e3fc4444859d067613bc32386fb24a616fc1e892b494ff400c0188ed300863af451d888b16f110be217848d96ee01a45cb442f86761674217842d9b22133c3199037200600c476a888916c601a4213c42d1fe2109c27d86dd091a1b52217ca7f00d22e5c80d8069099e24b48018031085e3fc42288a4517662a64543c28f10f929fe53f8b77200600c49308a15150e225c3ba4a8783963e840cb827b20f929fe5bc80691741249e0e58359124e392c69c4a5d852a09b252bc58f11b5294e83990ab23ed294617a8288931b163c4c64a4d84e60a2c71549d393a61c9a4dac58f1369288e1118c68936b114c489498d878e24524bbc591121d257e3538dbf058609b24a4c031207d25060698696925324a4211493f9b4a428a49ec459108924de21f87d68acb1a4c0e8856492673ebc928492d8c661d2a495c273075d24a66238838924308a46ca4393809a0e4c430455f87da44b42af8d4a92331a6414449158f0e36c4430491391c636321cac0d30c6a0a941ca8d2e921f0134100490d87d249aa485c3c106a61002484c1e5238119266de89052102036c2218db50c9124163148428920733b43ed48f788a223c6145888c91d314cc1b082fa8c9710cc3258ece91cf010c10048df91be0a22471cc1d0fb5238614585de8d9b0a2c36648dd8b0a080246dc3c71e95235e318904704e1234e56a90148c9b034c3264477809a345a156c631055211dc80390710559233e29a87809197) (ReplayFast.packedGroup 6 0x2bc44ea43bb803602745b2833d1f52013c000898d0c660cf430083bb1332234a300cfef16d9178e10f85e315ba2f7c5e79037009e2084100421f843e2d9a2f1c21f013a2d8c89e8f8106d21cb45b383d987b218cc17d846f1b9212e491a84fb016e24cc6c240b78daa02dc36e45a38c224772260c45308aa2aba231c0bf0071087e10f8bdf15ba118c4388a8c88c72b74257846316c613040e4827516dd130638a87fa88c72b745b183391b221614231421f97be2b74257821f0982151c2a48b6316de1fec0e482748983006c56e821f09822d8a10fc63515ba12bc027902d105a1f243dd8f49149e2dc41548b6d043e2dba260c7151cba3e7c231c04f18de375a226c04d170903860268b64813b038456e80d7013910a60228a1685cb1e2c3ca42cf9286362a04ec09d01c22b74665828b106209cc7158b68856b1bac378828882a71664316870b2066226a04ecbdf1472038456e828d05ba0ad404e8b670792013477381530d522a320a9cb6b0b162dc44718c08813b006c0708add05ba332c4188635036602747f7860b059e054c15189f323ba3e742668ded1eee44ca04ec0e100362b7415a833f051a06cc11d823f05ca151c2ca83c9172e088c30288d501390b962a385950792013456e82dd1dce0b943548c911532088c46a42e59062332c16e82e5056e18d4528927085cb165431a86eb059e33d46e342b581c2006c56e883119960b7415a82e50c6a16640708add05ba20c42148dc10e261c44385883119960adc0d982b10b320b74144832b0d4a13045b184651b7a14ca214c42916c50b9600d8f9f121d0ad60d987150a8e0ad48a5860b059e054c15189f31f3a47748088caf12b1054e38a81530d1d0b3e2ca86350eb21bac18b86d6856b1c541458b7d0b1e2304621428d9bee134c3ce883119960b7455082b705121bc437d421f8e16457a0a9d00d056903860a980db08c6054c00d85e3043e0382110c3c71f55087e1108a3f10e2087a110c031001a180411091010e922e5c8158b9a84431804027902d0f5200c400684af12be30246ee902b0b45038600d815308c6178c070844d006228ec72e8a44843f034c51440e18036054c23185e3006218040708b771cba2e5a070c15308c6006c2f18601009e2bd43c086ad095e038476f889d0c7a0b9436d8e591882088410f828d059e1e443cc46db88c6054c018800d0db640ac72e8c008db7118c5f340e18062038472e91aa81c3034c0704601809e00043dd8c8b11160f2c111872b2251178e2f18a3d006200343008b8b01a640ac48a4601809634f444591ac8bc728f4018800d00961c9c3ad85e30c0205cc5c58e5d20562ff436d8bfe8c03034c0188ab31cba2ada2f1c04b124d1136027844c88c7054c06d81530036118c30085e3147e013c00087bb00620034257882d1332293c532902b14b529960188a6b22da2992527c3c718e5180651e85e3801a00c48a580d3009600043d487bb1502178c60484af1626257c6458a4f1591178e00680312296034c31a8b9700961c9c69e858f0bc6180455f4a81801a00c48a5911f1a7a2f42527c5851921118e51c81530036293c00680312296034c02781b3107e31e45918462949f293c0258a81156a00c4006914b17a12a06018800d2296012c41f8c79009627a45de911f17a23e040b982231501213e349884e979f013c578c1c90a6a2bc44144bc5a13608024bac04f12e92c2e4678df882a7054c51c4ab98f4e3602302c58f0c021f6a2accfb10865054e0258727182615640a98605009625d44ed47ef9cba18cc237864b17c915663f785588c0b072455c88288ab32f3c5b1804b0a6a1dd42ac8153067a2c2c5e28eb517ca18144fa4be58c6611bc943925b08652f762378ff1250e10cc29891511c212c2e02587271826054c5468b0b1bf12f3e00d85590c6623bc5b142b38b321c2c15991dc81c3038454a48d391a62daa52fc451251524565488749171d0a7619e902b08e63ac414e8ece82a7012c0a9897516d1054e0a987ef80961564319833d00362d941e487ef1fde2dac2c589148fdf0f240258915206e3e7a231ca8d16da0f2c721415394be2f3c2ac863302a6012c0958f6f12ea2f743f741539fe211bc231815308652f7639a8c5b1cba0a2c5ee4be3988631ec77f47ef952a2e94543828f08a22f743f78e5c92c739744b187ef08d20f525e7ca5f009625d45bc4a5f8ab2006c3198b6311de1cb4228846f179d22b634c88ad1a6a1a224afc3c91dc9226e385862d0b3227cc380c6d709ea1c023fdce051aa62daa2acc55916cd1a3e31a8fef1fe63a543888ca51eee257c8d7460184460f2460e8c130fea1fe47458c428ab31564300801b0d1e28f4027902d0f9221c43ff862108a2426452f8a288d1f28f402784af105a2922300c5590036226a2f1c8a50ff6012c39383cf044627e43c38e0b0516114430085e30d1d2c4e25788b890830f3c11188409137226c3dd87a916ca21b46048c8b08a211545b68b71151a297e1548c768ab3156452f8a3e92eb14d44ba4a5f8036156452f8b1300362e1440c8b949627006c2ac8b1314be006c5c28b9315ea25d63c0897496271c545bb46cda15208022acca391626156402589250f0225d45b4455996c62f7c02580010f76322c19c8b6b0ab2162c5b683c11f021b344ea4bdf80362d925e6c33919c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27221eacb2f0c6e036c4ca84850422256485f828b088611441ea496394b622ec52c495f865e08ac48d49598c6e2cbc06d8995090a0a2c2218451128608444a383d4929f2abc4a5c8bb1559251e0268a3887ab00041bc8c0716e222ec00e8bf884ef110c234845d0ae636ac1ea824b0a5e09dc70e92a092870a4c14f8d631f1224ce197828104dd1fbe3f780db0c6e2f723f7c0db0fdd1d261bc87488b8b036c31b828d1bee24c42e249279efe0ac21a7c34f069a11741f4491f893e094a48ac1c503820a2c0e388c892271c143da490592ee2dca477c0150fbd23b61bc8c070a6d1bf62c88ba6811b18bc815808d006210ca182c591168102160428305165d171664684d305ba1bec55045938c16164c2a589590b8a083437e43058a960ce40ed9081117e070477d88250c6e170c42d8545060a37842be85b3050247c207fc0150ff901b607f8339002601b400740858aaa084459788ed010a2a32476c28d15ba28e4475c443227e1144145887c91d30fa42fb45d581b617520c7c53f031d099e0ed826682bf01a40af46798c4a19e213bc52704ed234e06d89628ee301143b8429d81aa0a72046c62d0119077e15c81de91870ce435d46a591e61a92250c249094122f6318894a8d47247c66345698a4e15a2182c3050d4522d603485be913b153c56945e58b2e17923a3cc9b0e8d222e2049000910f1444832428d81ae0a321b2c41906c9217e027918e825f221c09744b589a212d21c4c0110711193619e88ec8c87193432147ad867a1eb2410c33d11d51b562ca8cee828713dc0a142bf84920afa04ec193013919e62a591488c9318bc33c460588ba18122d8c1ff0b6108461088b688a4b290443e8a948423084451b89771681084606d84850a4a279c1a4821101b6121429289e706920a2c2218451163e2c644468b1c8693036c2929081090a110c31b8649060a0d22108c21115ba208452580db0a4a0a2c2218451090a1b52410c44308a2036c292828b10fa12141bc863711de179a108c0db0a4a110c1458451090a08443fdca4b0dab29242f4c88d1489084606d8525053e0a4c2218469210212141bc863711de0134108834d0bd20fdc2048905060a160c0e381df12563f72108c0db0a4a0a7c149844308d2420424283790c6e23bc19e83610a66090c7498569060a08442cf8ea316e6036c2428b6d0d0e2dc230bc88d145917a61a683f708121b546c245e7953e2a644468a9c8aef15dc617906905ae37ba2bbcef71f121e2213bc0db097609dc90d4211842215dc30b907a8423151c2e5857d1d66084492041fb83f645e411e8247211507ee0e081fb0656093c845456b84263a4c2b485ca86ef0ddc3ad42139d6608441098247123515a627a925324350dde1bb852f0ad607040fd824f065615a22b5c3770a5e45e411e82470ad31bf47ed43498ad20d242b585ef1b8515ae1a481c10bd215ac2f38e3e8bd336142fc4569869a1fec2b485771c7e17a40e047fb9ea617dc0de85390af91e66565887d14d91e4e42289be8f1727c44228aaa8dab0a7c14986d48f1318dc06d826f24720b8c950814c8ef70a7c14982d103c22d320e9c29f0eb6074c13792470b9644ec3d781c08ecb1d943bd888d158a21144ff477b958621144fe4765958221144fd44fd954e21144f6424b81b6149414f829308863bdc234845d252a0d8c29984bb243613f40a8898105a23e24001891b0496251a0e9c29305a23e2437e85cb049e074a3adc5530b3e38fa36ac5490afe077c1418fdc860b1a9c6df8e1884870364121427789fa2602121c4bb2469089629a88b4830b18d453f413b8796230a07ac09d1619039e08c8020813b006c07a80d715ba036c018800d02760274073912103962e1402785350f0237e45cd902b117a2e5a09eca131f52275209dc09d14e203d607a875b00360a3456e897516c903d604e8b6681c72304608409d8f162f7c04e875b1ec6072c02784af075e49dc41e863504e6304c3b28c41051609ac165813b027a038c07a8184832b115c6fc877b0ffd027604e80e70f162f7c3cc80870d5a072c36a8535107a0ebc3ba8781117a1d9413b81951cb206e46ce8243060a12bc853822501c61e243c9813a8f7700c465a479981a62a9a3cac3391c911e4600880b921c51e2e5ef875b0f16013c582478b95ba20c45268cca8eb7039c5b4475995ae2a523a4cf9f04011cae2c78b6c81fb013c95340e781ce438407e468f878e12bc027886081cf1a3c07e8bdf01ce3d8a36dc4570ffe35443e083c10eb6304c73440e78832039a347c68f01fa003475a8bdf21de295c5b646d5809e3672347c0fd001a2f7c5b18d910b0a184e65b8f628c0b11a447443d98b1e244a176c94f09fa0bb210fd13d1f020da41ec40fd843e0a3407e821f0c262752300c273106103f604e821f17be1a3c30080fd19960a2c41882730c0a284a07ecb670092332c1458a8d08aa21dc77392770f020f043ad8c1101fa08740b8898e8d1f2f7c10f868f013a284c6128b628c03332c41882b700ae05dc15085e31b3e13c405c8601200a02a2347c049106209cc42f8b6303fe1c545b5460589e231d4300c0b90022332c41882b705ba015c6c190e306da0dac0bb8d3f1a8a32ec7d145e385ba20c402b81771f0e0bcc7d143bb999620c415b82a11b3d087e10f85e315ba0eec00d8b65009e) (ReplayFast.packedGroup 6 0x214487863301e60de419c89311f3d0d3e92e844e832306bc0c881b0810b084c31980f3010a06cc19c8503127224b42e286531fda0b2c487858b0ebe2eb41fb8a9681bf18dc73880df1af1084e1a782128807036c31b84711dc6420c24b90bc87fb2dac44f8b72869f0ce4079863712720d3a15dce11250d05b60ee820081e70214079809d14660aec04280f308120ff4079828d1ede021404e863308320cfc53d816d080612941458be287fb0214079828d15ba05cc026883f18f20ff415d8409813a2c621fec04d07963cb215dc0f3010a0aec04e8a32857703cc04282bb081224b404e8a7b051a2b7404e842707f9102628180310c660ce4237864b01190ff65928502857703cc4968503010a02740d99037051a194c56e82bb1fda0b2c5968a7d07ef0a3c46342bb867216646c8850300622f92079c8cb01e507762c88b7281e728e407981dd04270d8c48741dd86721f0c1a740f383ba03cc487858f0b223032079c085042607741b180f301b618dc15d828b051e09b4138827307ee1fa43bb875881e72c640798b1e87ef39c406f840286c7163c2c88bb485771f6c2ef8c130396310c5d0423d8aa632a20eec23d03b909de2c88bba847b2dc41098085047a09dc2b98a8c84ef18dc06d82770b222e9c52f905e84ef0a3c2ef824b83962da211ec5730c6e0ce411e85a10f2a3a0c55681cb164108f62a985450b0a08f41478a9a847b177c0e58ba284270ce41098637121e1614647887484270ce431b8fef069d074e1bc81d283bb243c2c88b1e83a7164453140f38796088c1fa40c590e60072042c0850c6e036c59784850886265422e829f0526387c07980c510420a148438d751b72339413386cb0d6e1072062cb2f088611742b9808501b6121407987bd04ee18dc4ca828b08a20de40e98213018a08f42f340c5888611a422e80db0d620ff40ee853306c603140204213888611742b980db090a1ef431b899505260a7c234854d0426092c27684470a660d8c1a683bd081610242e580410dea0782125c4430c6e036c4ca8ef7052611a422e8573048636ac1258533069a102c3bd8788847b074c59780f304ee18dc06d89950516110c228848506f2167c71f823d15ba23ac3fd423d8c6e036c4ca8293088611a422e8573048636ac1258533069a0aec20581dd0aed074e59780f301b6121413b8637132a0a2c22184510ae608f48e581d287af2a7c4468a9887131e4c42289c1111a26ea1bbc4bd13a908f613b8339047a171485f8748847b2cbc06d848504ee110c31b8995051611442b981d38bce2cbc221863701b626542428277051611442b981d3149218dc59780db090a15cc2218451132a0a2c13b81d30bd2292a0e9cb71009a182442289f681e703cc13b8b2f088611a422e85730c6e036c4ca8485047a165471f81d303f6077415d84c50a6615a427741fb85260a7c3a3832f05ea097a0e9cb2f0c6e036c2428277132a0a2c22184510ae6074c0fd8a9d2312252a0fdc1d3165e110c31b80db132a03cc24283390b8a0de456e804f04ee0a2c22888eb213607ec42289bc847b03cc19c8b2f0b8a0de456e82770c6e036c4ca828b088611442b984851f3e23140e941fb917629220e9cb2f01e6110c06d83390b8a2b7431b8995051611442b980850a4903ce13b8b2f0c6e036c4ca829f0516110c2288573090a021419c80f303a6209c2a7858510ce07ec108d00f1f1a0a044b341d383a609dc597863701b62654145844308a215cc242821115ba0ddc1c488eb04790e261eb8a4886ef163c2c8879883a703cc13b8b2f0c6e036c4ca828b088611442b98485010a0de419c81d3104e153c477858510ce07ee1f4876503f608f62d48a9c83f70fa40fd884513e907ee45d81fb111a2fe20fdc8451401074e221863701b6265423481fb04960d341fb83bd1ebe10240e941fb888618dc06d8995053e11a422e81fb06ee0d320fdc3f7077a3d7c20481fa81e7021406d8b2f090a15cc22184510c6e265414582770cba0a7c27e90bf06f2167c71f845d0f7a08f43b28c0512c603cc3c5423d913a389c1c4823c8cbb2cbc2b9844308a218dc06d8995051609dc27e88ef06f2167c71f889d010a12141f4876516e20fa41bc8c0511762ee4304c88d0f1516a645d8ac7111a2b3227ec2770c6e02141bc875a87d301240268a0287af22ec534888d14dd0d3e57a88ec84ef2cbc221845d0c6e036c4ca808504ee0d3c35883fd12190d3e19c87c301b6121431b89950886117470f8293053e279c1a7832b05063d3c6dc82ef0cb6197429c844711d10d3e2429269065e27ac32c926b088e0fa213bcb2f0c6e036c4ca8293053e110c234845d0ae61214042833904ee16648a583d50aa60f5c19582d31d661bc435284b911a60d3a1ebc63701b62654149829f088611741978289211a183c1158db907ae0fa40e085691d2618221eacd630b5109de597863701b62654145844308a215cc242808506720f5449c821104ee2b7427e88c592c623ac4a744fd965e15cc1bc859114ce23ac54f434f9fb60d3a13bc57301b6121431b844308d2265422e829f05261e544f58eb31dee3f7416887bd05ea0bcc13b8fdb02a212ec1a743d58c6e2cbc06d8995090a0a4c14f828b088611a422e84510ae602141bc8c0712b242fc1ea8d63065e0a0475988c509fa258c4a788eb108a)) (q (ReplayFast.packedGroup 6 0xa3c25e4085869218dc06d810f043e021407a8b65161a27540ee88048693087c07a8360843f2cbc042821f071218dc06d928b08a2265414589e706920dda0b2c0db00ae12ec168816502a90e2e31b8549088e0a0c330437796e62db41bb8a8c871301ac31b80db25161814297856909722a8452a82d9165e265414981df24da0cba1b3c229063712840e0423d80d6265c1f0844307163c74297831a843f02140358b2f151a2754221913f17b611441458b6d111a2dcc45a828d15ba18ec5b24085810a08f439680db00d6087c228913d16da2dcc5468365851e223215dc2bb00d508f6042823d06c32da45b98a8d161a072c14785df03ba16345b2835b80d22db211ec0f5010b08f459783691f021cb4035913f03ca3c0467f8084857701642cb82ba847b08f459780db0c6e01ac221913f1a5649bc7a880a508ba11a4149829f0a5e15aa11ecb2f01b618dc035823d014a01641f084b71d260e6211ec0db0c6e01ac19c8443227e49bc5ed80a505260a7c2978569065e0d6c11e84b914a90d6e6f78447133508963f48737051e37e441d890282bf08940af42bb80d60f843ee82ba869f3a548a290de866f15b456e43338dfa2e1a17dd23117190aee1cd8e7f1c4a0ea4261839106b611741b3422584860364314806b09a212ac05282fb191247ca0c3c1e700c5057e314806b00b20f841bf91b10a7211a418d84b7088e0e6427f9126826f1f34484410fa10201ac1f0837f23620f447c0853f08d21762052c0a5251503c62cb837e814b11a422e806b030e0bea042c0a5008101ae1b080850c6e036c078815f00d611c4286810e80d701ac09b8085067e0f741e6406b826e0f74518822507ba04dc53984fd02be04dc042806901e22bbc0638ad900d62bb2112c13702be13f404280db06c2110c89f83dd0a3a11441458427044a29e44468a76844b2bbc57684bd138d04de0af808501e2036c31b8361025604dc238810f866e39c40878ee30baa12dc1a7413782be02140348137148a057c09b808500d22a641b0804b0c6e0894042806902be04dc15d8333009614d43c08b3b17662e846d989de8667057c09b808500d22a64042806909fa057c09b82bb06c2036c4cf8bb500261c5c0368869102a05cc0258b3b14362ecc5d08bb102b60a3c34988a10e621ae433842bb82be04dc27e808501b601a41b08443227e1474228828b084e2efc15d838914550aee43e8a9882bf13f404280db06c211bc4128ff11dc61c5c25b815f057504de51c804b06c218dc09b82258a960d9209bc137009613f41128a9e826f121409b8b2f13f20a3c5588ba5039e278a09bc085090a13f41b080db133e18dc06d80130e2e04dc09584ef051609b41ef827104fa0b7c171832721e2071c1998b2e89df228c2c68b37167e244c59e4137809620fc3b18137059609c414585a5168104de0b9804b026e056c5104485810a036c03483610b7e110c89f84850a3a2efc228828b084e13bc2d48617145d16a6034838889df0214034844301b612142df913f0516114447585e6866f0214286873501aa11c41b0806d08ca13bc7e490bd132e0e4412983371faa00dc0d7450d89a2016c60b86a2892f011450443dd810a01a406c805b07b9048e06d8637024510be022820087af004c38b43d590b60f521b2c8dd1c7d0d861b0836501b61214524436586c228cc042836106ca0f5c217838b010910be0348a450c6e036c2c68805146226dc4cf8bbf04010f5e1b084fd14950d96042836106ca01a452280db0c6e28dc22188f713290d9603485bf14950d861b08b0c80d7163403540f18c6e3dbc181925709a239c40c6406b851e03b40d980db0c6e088c3828c4300d61df42288c7103ee3b8c25286bf059609bc6f5823b12a603c44b843618c6e0214286838b06ca0d842b980db07ae10bc54e8069153e2a642c6822307ea20141e08f81138510be2bb8069092e2bb45d9842f175915de2cb85471c7d125e1478069067e15dc24b83cd00962a1c5858451039247422bbcaef13f22ed21c5c0db0c6e0e2a1ebc0850a1a0d941eb436186ca036c2378ff11dc612dc0af900b1c220d821e8c3d11b750f5e1eb8b2e818f45c4063871a8a4b134402d91fe8a1b143427e808500d22c8c5b98b2f16da2da472c858d1181143627e808507af036c31b838b252a4a041eb8aff11d62aba1ebc63701b62654145844308a24a5403483d70c6e036c4ca828b088611441c5806911d62bec4468b0089fb22d4042c08516c911d60348b908667088c2c6833287bb1344255838b0a7e1f747e283dd08e913be002800308e21d2c7e490bd198e14fc1ee86a309a2247c1c84475930214047f4853308ba10c21c5c73f095613449458e3f086a11a41c5847486c30d841c844ed8c5e1512273d2790af9125e14788a2889f163443487e8881310241384427913a219a204cef702a1100e3cb826c84272bf457b8aff051e22ea0e9c1f70a1a3b8a079ced9211e36a206fc58b16d5021606d80f3010a100c3fe82850026037c6dc4085810a036c0e982130086013c51884d31bee11a4273421386f202145e2837901e618dc042833912721b320e9c947042602140e9820087ef036c31b812d050a15446dc830b05620ca493491de8427251c079808506f20ce431b893914c20802042c0f306f2084c042882501b61ff43f740858426) (ReplayFast.packedGroup 6 0x2df48d980cf232a2e0c56f8b810e0a12c445787e510de0b2c5478b7f054a492a25fcb672366033c5b68b710c9601dc56e8a3516e511e62f087da80ef2d8c5b391b3019e2db434b8479236601dc02c84bf133e2a34325853e897f005c71287690782129477291691dca20e4623842308a62aba03bcb672366033c23c8059097e19745558077133e14fa03bcaab00ee005a25fd1b308f2016425f86a28a7f115441c8f4b0ce21d7462383c10a7e108c4ca84a505160e64340924e897f305434b84bf24de18ac4ca829f05261982351cc15002e2a3403bc45510723d2c338875d188e0f0429f8423132a12941458399134601dc911468182e2268a338c45510723d2c623904088f31a5c02c91b3054a05dc23c84ee8cc33e24333465da2ae2ea225fc5370f8e12fa273c4e70afd12fe83c89231e822a72067c05907ce08cc0678ee08977152425d43e587ca0e3c25f85e486d714c41b580c121120102329d1690a6d192e2c68b728c8711548dd40cf815a033c0e045c98a9e3d6c2e4463b82ae32e40a7461789b6016429583e51c1105ae0b5921a8c13463460845e9839e120a265c86920610a6e19c829a80df115c0378f8a855b0ab43214367996e2b72017c339199e035c27782a502ee00bc0e14269854a351c70a8965249a09a201ac3e1069a0dfc29f91b1054e468c0e18f5d006a1a242f48699192d043e34b91b306fe46c41f080590a7e0d344ca8491054a3f4c23e83671f2e1444459839880df28343e7402d81ae1a5c02b8339199e0dfc8d883e10a7e0d340878995092200b4152847d099605fc47f806f029d18162ca863519960b744188293056a371a284c50904ae3d422f4c34d22ba3c722f3cc4b0ece306a1e8c3d10fed176619e80d519d11756026886d20522182239cc11115a11cc3be4467800226ba1b2c45906c9047608e84671109026e022809a8b9f012c27f45c1808e00022dfc4591201141e01480a8896b0cf467484b50a0d16ce31485a9888a41222b9c4590f4515ae90d885103ed14662688435086e123c240851919e10bb619e82ed086915a68f584368a0f016419e84d102ee493c1768506896b0cf42688c5f0dce058c25a8cf708c20e3a2afcdef1f2514360bb847889ff0f3c3c34479821a045408e802916be11e227ec5971c9900be017810c855f016c84e84d5249d044615781110b810b9e001927505ce02c227bc4110f1a39ca10fc459043d13be15281771a3e3c346ff409b816a026c39344e98092282a25dc6a10af512ae2588c4a890b114c3e744738e063492201c40304e111c62588e7c88df1a648234469879e288a231cb1f15a2225c44f445d879e3802221c1cf0c350fde023883c86930a5c1a443ed879e3d2a1eec455140d0f467038e72871311441548d1e85230e641e0829086ef165c02c838f0a760e6a1b0c35918310d4606d863708e63d9c21b434b86b21d3a15dc59113c908965b78c8716d5084e8ba820082cb34ac2af415f8672269209bc72d12e619fc09b410f80ae01ac7398351015605fc9014103962e02745d740e98012004c05c820f1f1a350403d83b50fa5031602884f309ee3aba052c58b172901ae2b988cb00d62dc2042c353044901b60248a0e80d70214052806b01b60ce46e7863725161814228810f00da2d9406280570976059490d8f21029e05c4546823d051e459441e40c5810a02940878b6500d6036c19c8dcf0a9618dc2a2858510be0802052c0a5018a03a408181f709a22d92081cb6508d2117431b806b07c2057c2ec84d12126486a074c0c500d6036c19c80851b9e03a4052806d0366084c0818451151a2d940348360820701ac0fb8ee303a612dc081909305760efa109c0db0c6e0a141fb812d0aa236e432d830b0b9d03a605288b516c90316052806b01b6021400991b316c90296546806b01b60ce40428dcf01d2084c11e81dd00ae18dc052845103ee129425d888710c203141e09083071a0d2a11ec0491425031677181f700d60a142228db921a214cc7638f3506950296036828f010a01ac06d83391b9e03a40d980a5047a0d841f68353018a13a4024868086c30a3c1bb423d814a2752109c08506f203a411e845104262a3211ec1f70baa074a109c06b01b60ce40428dcf10be0294062806c81d301ac06d8339010a373c31b83d110be03a46a181f7094a1754841838d06960f04395886081d3021403580db0672373c1e8885f014a01b42288a8d018b0a3c42289d4814b0de403681b300d602140098cc50e2e02940e98451151a077410981dd051e03145f588bb17f10296035801301b60ce46e78d690e2e18dc94580a51262117425c86fb0f7a2a8416c892704da09f419781e708c501b603580db067202146e78637047a4204087854b00da4a2c71f84510c0a14bc1b089cf150a28440748049168903a606d863701d2211421c828b243609c425284bb059622dc56d43618a96216c0ed8ddf1ac2170c353857d045e0cbc14085b2847b01ac06d808507120d841ee8b2f01b618dc035844317b608f44ca845117ae2a8c5e889e9084f0a2c25e43dd8672373c213801323662d121b0c0db00d622d41b08b44871301ac06d80850c6e0e24597885b132a35847c4829f12650f4619c85c48713021403580db0672373c42f816d00d6036c59783619ad2216c64d8d61065d0d2613f826c843f))) (q (q (ReplayFast.packedGroup 6 0xa6c461839516e20a2c546865988ae21f21c9c70b0c660e4c21a46438b5e0802303cb110b162c5a302ca170b1e286a078c0f116cd178693c857e8bab11542298aba8ba7012c026804515ba36ac50b40a5814a2e121becb8d06fa2e3a06fc0df16c916be0258adc8ad32efc5184565977e125a29fc3c90ba90f661ec90290441143619e85450b2e2daa277c6990c5219643039268890f1cfc18e447d88a638044858de287bb2dcc2c48b6a872715d427d886287070d642b2437d906e2e1a1a1c34316d10da60178200863b0cec18dc59b0a890c061e78ee683a30d640e8885485cb1344314856923e504de25685910725042603581370e5a1f340f2897306d246f40848105008215fc4cf80ca85c3115c33a42658ba614da03ac33d00e907860bb814c82cf45a454c4165977216345d84143867a335a067c45911e101be067806e8257305432e4121896a1462016c02d0242406c0b2812b0b2a050c31a829b0e2a230c71f828b006207ec11481c1038e2e148c0816717c223245ec4167824200b409591cb1732050e016812b0b2a04848e581650c6a0a6c38a88c31c7e00c40fd8229028607040e3872b02ce32dc3f48add0eee2b544184167964e2cac48a8b2c82572d9c586812102ce468c016862d067207840188c911ee249f41538add0256070c13581c71bde09920f0c69702cf2d9c0908143005a406c0b28f9f02ce43bc5b887e501ae12bc56e4167824200b480d81651f3e0e540b3926f0d6241e45b887bf1519059e090802d02ca406c7cf8635132a0a2c1ca8b7113aa2a343f484570ec242d20a1c02d0242406c5b240bb81764312045c08b02ce050c36e412182422d9a0a2c031001a452a090cb63005a048400680312296048406b80d30062003401681e11a020b84113814485c32b748778aa509821ca427583c1008e389450941e1824207847cf814483c300b42ce800921de206c338414596da43bc46d8b6482570a9c0e281c305a6063c163872082432c340168c9b0d2e04841198f151a9605140ef812b16e105160908b0d005a05142cc82331ab60e54037869702562eb45c7837d153904ae3818d4b038e3c5414584530cea202c61d8ad50e063c5414582331a961d1c47c8255015e0f040954145805a2c340a2812083bf16642fc8af923d905166a581c7072a166478a8697193624840ef874705a609cc35284a5032e1dd43e384c1084504ae22986751b46204a090c69716e200b40a28b0d03c2048409542278e562d92095c22715ba04ac5b28871231104ae22985370f8e1ffc5b241218b2a016417c86970b2a18d43ba812105ca08a4095412182421d1a0f0c3950059051634b802d028a3e7c0f08bb3171e14dc46d87b9153a293c6908adc83c300b458681451f3e0b8439c8c3b0a6e1f1c22981e115ba1ffc491843f17190b8639c8c3b19361ac4114892105c21ce461d85370f8e1e9c229830115ba1ffc5c38d8113ae08049569062860320c4172c2731a9d0b8635882290c6a294a0a2c697161a00b45b8881b02890b365d0836113bd0516229859d028a01642168697193618d433885370e721e9c3e38c3b059a1ac43a381fb04e60f7c0cb81c7037e108c2528ebb22c232147d242cd8452294c54a90fd1b0202fc4e142278d2e18120f0cc9b199620c416e8057052609cc0cb81c7038208a419782f30e0e05520a2c6970c6a2484095c1fb1329048602c842d04520e5418d410f8b5e1ec41c14107878e205a078cc5516e100d64ee858713bd00b65b3810702ca043c0168add005e32dc5b2402d821e041c0b2802d00120dfc07883e1236216141a6845109220d4c8ae80d316aa00d423e85270a220e641df80b916e604847c587c1151a121c4ea412194ea272424387da821f035c016410796c600b408380d715ba43bc4388b64820f00b45b98b63019e2db406b858d15ba0f7487740cf84663c547b083e70b3639940a28ef5020d01de54887e5171d01be06791b2805f0d8c605402d96ce01dc016802f15ba0594087869718162e2c5c78b91096221bc5c6862b132a0a2c152806f152100be03b802f02ca04841b18b73095a2a343f2869716e104860168b64821f0d8c65b402d805a043a03bcb630d2e048403b812b22ea2b742b68b848257048403b8add03c23c545b2812b10e2089a0f0c1e1171e2e446058a34844f0a9454e41e186c604ac3478bb2825712bc027882c82431a5c09080770a1a11fc5b3812b010e06cc18e85d104663c546a590cd24de3e2414f81e10cce0b8483c844b16ca13bc22a89a713260c0411382e5059913be54e918512450c762f08b6516e6317418e8bb2897b114c5b841218d2e048403b8b671e2a0a7c1458233219a352c02b84bd0d0213bc256853f0c8513be22a829f05162eec4f286830f0a2ee42778ba68d03115414f828b171e275c3418785171a2e1c277c9210cc112f62778a8c82431a5c03b84ef08fe04848bb8b8517362e5c5ce89d91526116438284bd1aae105a090c5e102422dcc62e8b6c8243178422a8b8b171e2e444eb8705097a04641458121038a26544ad822f23f117865488a9d153e464c54c453f82e2263c05490b7017614fa286c05709de0a942868ccf0a863da480e453f85263e24197816102aa053425281710c8513f605c8011007101de34b8076897f0cec27e407780ee12fc5bb91b3019e) (ReplayFast.packedGroup 6 0x1ac2b5417180a23aba0a5c6f7071501b60368b32819b01ac066413981a212d2099c6250691045e0258496818b00440624097867a1712047c193011d00b60168092808b115c386402585ba0612011cc6f0f923d22010c45105161c9439e883f18f202d40108341004a008c0da81170ace025a010c28b008a1c9439e80b5013622c40da817123520082098c3e30c16151c2cd901f19f612745b0853b22e61792042c459010a4a7207cc33d2056166426788890726191c2ba40f38b361492076d0a308b22ae205bc4591861024e586808f9472024c9408093011e4a5415d863701b602dc146848701da08ac29f8a9081db0aec07980ed057624fc04780b7012618dc2438b6481db023c05b80930c6e121c14682bb067a084c60384590c9a3fbc17d8333109e1a4c09885d3227e0a2c3398877102502de05b8093252a2a3205bc0b70576024c0768add01f2114422c81f7094a2e3c10988b881f321b45b240ed816e023c15d80930c6e0c74076845108b23b8c0fb8aed177610e425288690c7a229440482cb1b7209cc32b8bb70c8a1ad429b40ed812602dc56e804b01d902de049808f252a0aec54680b701e711645b840b790da0b845b2408f81260aec04780b7051a03cc07c802f0266114449f813882670a9461781f70296348a07cc08f1532023c15d8093016e0a340798abd01f211440fb84a51522013411040f389a207dc94a8a9908a219ac3d38652816f024c94080931ede023c15d863701b602dc56e80f302664a5455b8abd0a7d04ce04982bb011e3dbc05b8add01e618dc06d8133054a348c61783df08a219ac3cf8c3b1902294a099cabd178503e6471866a81e703e402580f31a4611440c640f381b6263454840b781263dbc04780f308a2348c54c808f01263dbc07984511a4602dc539844f153d03ce04982bb011e03cc07cd295153103ce05b863701b619ac3cf87a71876194c152813314a502de31b80db099e22242ce8ed5016e0b3454640ed8c6e036c43e828b20d230bc1ef827305be0ebc1868906811f024c9408b710576024c22c808f06f20f243fc87a50eba03b422c8363127d03b6035823f08b203b406d833d051a326c0798add24c605cc7f0897f12f60a2c3349069185e25f480b842b0c9e1b4c90d408f86d20c0414d82bb08b2024c5c58b91079e1d342b987a5159e1d7404785d301f204644eb436986020a6c15d8093051a2b74025845903190a6e15d8459012618dc14d83690e7e14321b4c45906d216fc5b643699602173c5fa429b81b63b4c021829a86030aec22c850b16d90b862cc8503252a036c03584cf1112498476a856b019a123c293852b0e2216d426442cd89f641cc32a90ae8577024c13bc06b16c505b6029883102c20bd47d18f731f1d04e65c88901171503c60e3892a81272d9c51c80f1012604e40b680e10ade25045b283c9151a115463e8b7282db04e40788093128203840b683c91dce2a320b6cbd106022a8a09cc09301e204e4070816d042608020b6c16d07f62d920b6c0e102da2f5a09cc395098204e44368bd48273038493b8c1d18122d92078cb67147203c404981390b3618c444086968273024c0788941027209a45b683ed151904e64a0842d0b5e2db41808a8c81e3024c078813904ee016c2cd833b057633445b8859b08a60be4409907907fa107c628847c85772dc419d859b07560be41ee88070f862da483c912f16dd09de2d7820106760f743e18b710b5e114c83c84ea8273166c21683950676196435d40f1857603c4049833b04d20b3406b84f104ee04e410042cd84d2190a15dc42d012616bc25e829b89fe2db2078c09301e209a45b8827796da238c22e42698c962db2078c0930676167407886f9072a099640d81e3826e2a32078c42d012612f432180f10aca078a078c81b1c4a1da41e084a501e1098e22c884e84574614548421384ee2e3a0f1c4ff0599063643684ff171504e60228a1e826f239c33841318576275a049c0931471042628b818c81272d8c0498109026201a422682128213042409b809300d22d92084c0930262241423a409396c6024c09880e106d1024e0988093027204245b341398c620a9c0f1927d038a38548bc896504c624641354109821215dc315813916e2115c5b78b7316da16348f486870cde1efc61d81c70c7e065a084c10902562dc44ea8b7316da1fa434387430eee071c287819704f62dbc4d98847151a453c41a40938456024c5b3422b8c620a9c34b81c50386385406b81c70b5e2594495826a812704c4049822b027304e4546422b96e22dcc5b6858d0fca080425280450ed2284a049c131012504e6069826881272dc45b9812b16da2da45b582010fb604e438286030fea024c2ee4131853604c45b18145072a16642b786350672230c1158eb50e2a365c07080df0e8e09cc12d8dc10d4a1c4425288ab078217d40e081c7032e1dd43dc8387179609d45e9422b872a2d9c546859911860a2c19c856f0c6a2d940268001102a08ac72d8b6916e239445b7422b8b32230c1458e5d028a15bc2a986b10456356c38182e116e104c614d813116c62d9402680010e2a26645b5413185362d8c5b3813123962d940268748826309947b882a715ba070c0988b6e84cb2d945b88b6f16d22db457a82648cb30a2c5b38add151a19645b8429b8b3a10b45b18b6715ba)) (q (ReplayFast.packedGroup 6 0x18dc00f80db0c7208240f5c03301b618dc0f582910c6e0cf449c429180660ff428f887684131494268805b0b0a07dc91084511d260a420fcc28f127907ae5b68b650a3e0f620e9c2811fb905ae57287d715d9023637185891ff61ce2033c50d07ed007e56e806b16c6007c1eb8b6f011a00cc00f83d70026036c31b8a130b5a2d9403383f7112e46cc5b487530fd6204451c80fd08a21e1c27f83c116da074c19e8b7307fa21ec2a789ad09162dc41398640811b00cc42f801f07ae036c5098b6f02b604bc1fb8067205a1d4c4088b690f5203f41ab835508a236343c38b6d078a07ac3568d69011a05ac5b88f450d260c242718441215e25a20f5c37909761fa20e9c4cf256a3a4c9104067840607bc681827300cd03961978f5b030d023619e8fad2056153c06d8d6907ae004c31b9215053a02342358a43065e0b8c25c81e71ef9019e0fe815b07ee04bc41f875306a61d1403380e4803f2b74035801f16c504be02383f7025e306200fc033003e284c2d689d516d20fdc1b0812f8ea6114407e401f803e00cc19e80bb01b6284c2d68b6d07ee1d4c4c680fd16ca114461184ff147103f60ad8ee303ee10e425280eb0f1e22da05dc54b2295007e56e806b16c600cc2d680331426007c44b827301761e046dc90690a9e0c2c16f828b05d647540dc401f81b618dc50985ad13aa0fdc44b815b0ea61e0407280eb0872486c77184a508a222dc60c91d9003e379205dc53507f900ce00a87df006502de4f089e313b625ac3eb40338bea02ec00a8717016e04bc07e854f201e3e3410781eb0502173c0b581f9006503f619e80bb01b63ea431b806b16c62d9406f84f0816f0cf405d80150e2e18dc05b80fd126217a20dbc8cf036d06865b18b71151a2dbc7a38b6881fb3e34140900f03d6079c19781ef002a1c5c7d685c4816f036c19e80bb1f52005438b806b01fa17742528b6316e22d9406f8a8d016e28e207ec0db017618dc90a82e3034218f205dc0db03a635a400a87170c6e0cf407e854f201e083c4ae80bb0b7e07e47b7832f04ae32541da83b3244213142308558817703f4807895d038e074c2ca820f0a9e02ec06d8d69002a1c5c31b85dd0f5a010c3938c1303720a2c13882d90dca0cbc12b85c683f3036c31b82a105b209c207ec06b16c62d9406f80fd15b9074e05d80150e2e074c2f4846d08c207e431b900f1f1a083c861895d050204a40b580810fa208220fcc0bb067a005438b85e90b7e036c31b8c0700d613dc5b140bb867a18dc0fc8931002a1c5c31f81f9036604bc03580db1ad248547d680bb1eb20fb45b18b6516462b7454688a7147107e690a80150e2e074c22f846b03f230bc6dc82a305023d64197816b0f5a13ec80790c304aa020227dcc0711cd07e600a863f242a06cc27d832703f2403c31e463f867a005431b91d70b0a239c3d6463d96ca2b7462483fc8c4f46642bf45f581b6147227dc2df050213ea019c0db067a3ea47b781d30bd211b423082a10066430c04041a1a42a005406d806b1ad23eb495785cf065e17d40d080c30c4e0e340204627802a4abc2e781a10d5d0fb644d825107da096c0d445f5802a152c245827d0d9d17ce0e3884882d73f940b545e98bba01ac2f881d28bbb486c84a818c89333b8c24c85808ba701ac90b45c583a6036c31b806b064a17742f882a30b8a117c2e945dd864a036c31b921b212a123c2ee818c8177014400a8f5901760cba2eec2a30b8a174e35588d68b9f0cbc7ac81868b8b0a8c38c8f128b7f014461542d785ae09c21d5c3ab0a6d16d66488b708b5b43ec509457796ce2aa456e45759a0e438a2b9c057015205dc87143ab8c420eaa2b5cb630a3e18822b4c0310a7a330a2b3c2e120590b9602d82e48acb107c1004561839e0d643d943d19442011c57741b587ce3b847b081b507a1147e11e8b64806f3aac8d78037203d0c6603483e11f2e02b418c876a89232e1454885e9170d0aee19d914284432dac5b2823d1031067e3128699033e14b429882bb09220efc11090dd0731067e3bc819f12750b962cb82e48a37189c2ca892e88cb000c0028ed288934a14224441b88ca106c84283ad0d81143e17082008a1b1d4c61f44fb86560bac81344f796ca13c629f8a3889db0f047dc444d83de1132264c33d09d912f62688f60897707745b242138426080225ace750f01125e0d98b23008b2dc45468b73008a2db2243ca4717622edc6308a9a88fb1e6c1ee447593ca16244ee43118a362134188445d827a28e2227c713070d0f1e5b283c716d9113667d9279203d10ae5b88a8d0db62b72214ca1316d6255456e441f8a3e284a20bcf590359103e5b2806910f22db21f4c58710ba180c3ea87f107d10946316825087db07e442b825723b90fa62d685610dc21a4467242b3a3ba0acc87643ab942a224c51d4393970e162c5cf438b96d228e4509877113a90e1e38086de82a71c2c31685991b82054c0d8436996f6162c5ba413b96f62df451d813b16f10d8e5048ae7020e2ba21a4cf5b0be506de0dc81b70516087418f4341809e2c42180c5f90bfe103c1f942fb808e1882176c26d247609ba170d06310be2b82166c3e9085228f2012c0d700490aee29884ba85370344176408d867a0232133c58f082d08ae0ec8266844318945444213822e15a20f0c0d103c106d629884f6831b) (q (ReplayFast.packedGroup 6 0xe9408740b581923e7c143809504fa0a041398023021602d45c68b87126e2e3a05ac0c9016907e67cf850e82d70ab4871410b9996004c85082a3065e079c2ba818681930a1c13e828104e6008c72e80b702160b840d280c905c205ac28740c9943e2bb40648bb68217008c140827d016e166472e8287012a004c0d98ccb004a1c4c19782b103ce061c2f18d07059a00f41a9810b034b2e345c789b916e9042e166810b059a08040b5c3690b1626e45d5410b9702245c52440fb8c6a0a8c07d409582160254143827d0502008c0b58f9f1cba02dc1b4819507262e3c0e7861b171906563af858b17de429a0b5c287021609cc0b58ae10fd208043ab911110de10fc86c416b82160cda09ac04f15b904ce575843f02d5042e0118ccb051602541108015050e09f414081b3021616147cf80251cba02dc38983691eb20ac40d68d9f038e42a4424804d170e2e3430d8b8e82170254110828704fa008c665828b00a6035c00a85df0a6e071c0e787c7035a2e8c7a482051eb2129418a863a812b025414389d712d614dc3e389e102ea271a07dc70f1e2502560118ccb051625ac1108015050e09cc04a820113ae27844ed89dd0216277c21f87e10e72177c1bd85ab0fce1f542ae8134819312bc77740b79136096c12840b59f3e026e11e8200812b008c16e8287050209cc44d8279016d01165cc8b930ac22e6a019c285245204b42a8862b0cb6107437f852d210d008e0118195003e00cc0098f9b252e071c022879b0b5a14d441f87810ec606e41458ec30596284c5b38b7309562b72022c0230aa20a140198013036207f47cd81c7040618ac0ca804516d62da45b183e906b5011601182850aa218ac0198013036207f47cd81c7252e080c0ca801f16ce01144728b6b16d20fa45b6404596e22dcc1ee8a3515b900ce011862b032a082401182850aa218ac0ca801f036600cc00a80951f3606c406981c720460b1c0c88679151a2d9c4ea848316e100ce04d81b3004600cc09582850c5606541bc801f16ce284c5b58b6d16c602d42ed804500b20f841a680c908721ba42bc92111f3606941758d07063103260648b66808b2db40d98a391646223c82b8044819321e442c8b29083d02d64ea8b69081e20cc2d6828b01ae04b204dc01f00460a14143833f006606545b58b7316da27543688b6901362dc4229821f21de2a34096922905160b2c24286091cc6204c10e84b10f4e2b741a383c10fee03ea04dc285026619e2019c1950046154419d862b0635008e01181950f3602d404d803302561fa4000801f006604ac29b87c70fd21cdc83c8023050e2dac5b78b7316da2d8c51c8f6d011a310c2d78f6304e60a2c40781a7092d02d604d8287003e41e4019812b10b211443f08d270fd21cdc011819516da07e451c83cf0c62268204dc01f006604ac29b9079004600541438195067616fc42c845123622d8c3e38f411519008e0ca801f00660a1c14e90790b2e008c1348a1316c60c2c2178a3880470a1c0ca801f00660a7422590790046004c134833f16e6026c8d9841f0755026e06b90ef1ec616b4238402384d20aa42cb81b314262dbc5b189d5061608ec51c8b23083e02d404d8023128a0f0425280c9072d0c2e7108e7e855309a415480fb0613248c100885916e20e242d642a98b2e078a07dca1316da275451c841f01f50a7600f8287006604ac14e8195003e41e45b1885908a246c42b2429da0f2248c42c8b6b16de2dcc5b88455011a18c454682730552138207dc5a5004213fa019c19500d22d8c14381950066166c14e80d3133e03ea14ec05508fa19c454640fb850e0654019801f20f203ec0fcc47d12462dc207dc1950b3618c419d91d710fe007c0199079032632c423e8b6f16e627545b4808d1c9620ca019c19500d2007c019803101a6035c43f80fb20f22d8c2d684c109d503ee018887f000a17442468a1921aa44045cd804707ee2c2c22c828f03f230643ae81c701f643dc4ec40338066004c0ca91b3050e01a414e854f10fe0bfe5b182e3883e2dbc4dc8b70853b0a1c14e819480670a1c0ca806916de2d8c4ea829d0a9e21fc5b889b9088616b420f8b6907ce00ca14ec06916c62dbc1ee886f0c4212947b0841e850f007c5b3419f84c2097418f4133800a04b414292290616004c0018133050e067a104c33b0b2e209a0c1c59b036a3d84770818309e6384c30b41f782f20c1a0cac01f16ce2dcc25d8b65095a08243158551050a07dc00a91870ffa3e6c94b81b116d6408c87781c715ba07f4105819500ca2dc417f867905462da476182cb07d223d42598537115e10f421d83a30f8e12a438441f784122d9400f8b670a3e07dc06b90ef15ba21c44398dd716c507de142801f16ce12b491482cb18de1f2441181f71e49082600f8b6720f223d45b241f7887244c435e41ed84fa3c7a0f5c54b04fa07b40d7410b90de2782019c057069e437c293817f0a2a493c2c9401f8c6e00cc00f81d30216036c31b82dd1c1e134c6fb89cb1e4207aa085c06b02162d8a072c54f01c907ae02b8408821718dc00f81d30066036c035820903d61494268805b0b2e07dc90d910324d23c840a7810b0a320a745b7410b89a2486c0fb85250b36016c06d863700d604e4085812d2442424c74983f907310a7609682850cfe3392148cb7116d22a3491989d48413) (ReplayFast.packedGroup 6 0x18c68d90e2816b008c01285950a9e007c05d80151f1a403c140827d038e0a1c83c80b703d20d2416c80c9016a2d92064c0d719961a9414584a5096a06e205bc287004a02ec7c68281041e403c00a81b31bb6095405b90c5008600043e48b6f07d62b7205bc025201e06cc7c68ddb04aa007c83c8023004a403c0e38f8d04e6083c00a80ea800f16542a7863523ae001c00680c91ad202dc1a440bb8176147c11382008177008c01285950a9e05ac00a8f8d050209f405d802502d6403c0e38f8d050209cc1078015004618d42a78795003e41e40d98ddb0c1e095412491dd16ce03ac8628043031d03ae6658ca7051605640dc875101d505ae011802502d618d42a78795003e41e40d98b6705fe0614170818f816a06920c2c0d7012902ee05d860b069200340c2418784fa29720c2c2d90e26436c64c416b8a9e18d44d6870b000e00346b480b701920d247ad8251035a3dd40ef4133970a2e6c5cc8b9323021f5a04ac2dd1ad23e1c02b809481f7153c0f680e51eb60b4c14086f105f9032613e8f7f04d901162a781ed1ad202dc07240258046009415d804480ef2bb40238a1e808b008c012859d00ee007c83c842d050e011440d886b094a39fc06440e395ba21ec51c40c9840216bc51c4077804a008c216859d008a007c83c8b6716da03ec064801500ee206c184821281930094011859d008a007c5b3842d01f62db407180c881f709945b140e380aa0cec61540c996ce01dc40d833b0426016461581e280ef2dec56f8a15008e2622022c023004a007c034804500ee032401880e3002646cc5b38b63133e0b8a064c077004601140128069085a007c0d9907901c607b40998273050203242e785ad01f620f46238421094a3d8417f40e396ce2dbc4ea8b6916e2110c5b140c98c6a032203bc023008a0094034859d0c6a21fc38584a7006206146b480b700ee09b414b80e30a3a04d61c58b6281f72b8c0338a18804b2d94012802301f6007c0528b671f3e32341b34025803e009407d8023191a02945b3813516ca2d8c7cf815396e22b741e38f02821f2e145cb8b9b16ee1bcc88040fb96ca0094011804501f60a1c00f9079021e3e7c29b87c71cda3d8c19c8af51472373c110410f9f3e14dc3e3810f171e2e347f58b74821f2dc45b689b516c503ee1438023004a2d940228f9f021e152c31a80d703a6332c05b8297065e026c0f48015082d02566b48ccb10620b74183827d062a0ac2039c635112a3262022c54b017603ec0038095008a07ac0398d02826b0a142a58f95106e22a404a864721921b0a07dc6350176001c00681eb1ad203ec064832e81f7152c0f489d10c221782039c54b02a60b640398f590b461fb205bc2d905463262022c54b0c6a02ec2cc870b0016001c00680951b8207ac6b482d904b60cbc63b868903d21844249857f105e17da012c025016e3e7c09a80130ffa3e6c0e3804521de1ccc5b84045826a00940098f9b038e0a142a881b103da008c64680fb0cf63bcc1708044826b02dc7cf8023004a0a1431a801f026a05ac5c78b8713ae124482b883282d7008c0128c8d050e05ac0118c8d0aa20a140d98f9b03220b1c3748439016904d65b28023004a3234143813502d70054214413580460a142a88095191a18d40d98f9b03220ca47d38297058e1ba4672818f0c8d02de0128023014b154431a85990f7624bc3fe404592923b0a012cb65003e0094011907916ce2da406f8b7116de043c30087d6804b2d940128f9f003e04d405b8013004a3e7c0228023199615a414580a4816f00947cf801f016e04d65b3810f96de224456e40b78046332c1458b6910662752012c045003e008c29c870b004a02dc5b240e3865e004c95781e70352234415940b7a0f22d9c05ad0a715b902960d98b2301c501de13e80b6808b008c31a81b300ee02d4022801303da04cc0d881af1f3e071c0b58f5905b2043a022c0b5004601dc418801f008a3e7c05287db0fb2061c5c78b8b17122e345c389d7039e04d20c3cf9f0fb61f643f481f918de0054581804f035e2bac5728ae91cce2bb209ac6031c1902965c28b950ae22b8a022c0b5004601dc418801f1cba01140528b8f171a2e1c4eb844316e902960ca87e9026a31ba022c0a516ee01144ec41338c6a004c0f681b1035e04cc0b5cdf50ca20c8c701826a82673d6410580c985b2032205ac0b516c9043e470826a816b008c03b809520563e7c14380fb106202d400981ed036222f40fe8f5905c2184c08740b5804601dc4188095205618d40d981f9002a06c40d78191041602d207dc63505b20a8c13540b5852e0b1c135818f0a890256003800d117901de011863504e60a0413e8095050e02d42e782d901f603247cf813b00ee2e345c785370f8e10fc2d58dfb066101de0118635050209f404a80b50b9e0b640648f9f00ee03ec1438273003e05d4099413b85b20a8440140c98b32113a03bc02304fa025414080b50b9e03ec193828701ae332c02982a1062a0c5c5e6863b004a12942c28599184e01dc09d886f090d02d61438273003e03247cf80b502d61fa43ab813302ea285c8738b8c82eb14dc3e390791cd905ae05a82e101923e7c1438095002609f4140802301f60cbc0f3818703fa341c0b5810f0c422dd2087c10f0a6e1ee43e3817506c62b7a087ca1d17622eac5d18b7f0217))))) (q (q (q (ReplayFast.packedGroup 6 0x2b642c383591676068407c8b351106158c4a891c281f303e4267818c811f064c0478c230059024622c809082031614233401b800e006a030c63300c2424c21a40618c6610d46d4909524a5017e02f8061131501f6225847f169e040448e4035806a01f40acc09d030d04c619e81a4808f17445bc8b81079a072c58580470096255c51d40f18b0a334c0b2407d897601f401a833b07ba2dcc1348b6700d22d8c0788add0962026402180591472132c4168b711ffe41e2078c05b013301a45b18b67000e2c3419d809916de41e40788b710256071c0e58b690a8e0c6c098901f0cee437a095c27b04ea3954359877281e3001c586815903022da204cc33b0f8501f613484bb006a27542c283dd0a4a2b74078801100aa255c71283b10ed2369c03e8a3907822a3405985af02e6026439340f1800e2c3419e85ad0c6e036c0c28fef049501ce06a85b2806b2cbc07881a9006a04ac037809300e6219c018899f113901ce01a81a908e900d64ea8585165e079c049803503523ce4433823100620f5201acb2f03ce06a407880350b0a024c0ec80130676303c7cd81e90012015464d8d6900e622740d7825b1d0107a60ec80131f361fcc579800f1e2e06bc12e8261037e068c1c341e7835203c419d8b2f00b201bc01a8c23005a004c0ec8af310b646cc6158d7b035a06bc12e8791196606fa0f1caf310cd06a60788b2f035200b40498c2301e22cbc0d4809300de09a20e9c0690a9e1e6c466831d03b633ec80f8f37093a49e41b8867707a6437a0d4cb2f03a6078c0d48dd483c7153c0788b2f0f3623344ea41d38a9e4434078cb2f16ca03c44ea81a90b222dcc2c78b6d005a036c19e80931f520a341708d4b24de071c3a38273039f0ebc5864145828a326c1ea41b99efe0aac7ad40f192d63e7c603858b028a18d464d899507aa0a4c303802d0126257c1468d4b1d9242ec07841b7a50200b20d4c54f10cd069631b8fee83431c44797419f80ae02b20cac02d160d056621f81588323001c04e8b14831f001c587809d1705056613d8e851fd5054e267863300d610dc444848f0902149c1e14137873a3cf41cd411ba15a0e72085c24f0f21012602481ff0215026e04d8187023604dc5b1863116ca21fc2cd803100aa0cec402867100ba05644ea8d37151904de5b1863116ca0cec43f859b006204dc07d8190826f001c04e8621026e107c0a98a8c8237026c0c3811b16ca2d9c43f80310676017431889c502b3038c402813c8237026c5b28b67138a16b4100409b830e026c08d8f6321de21c45b1411b831e18c404e8b7316c611dc29b880514721f1c4ea805102b202e4719828b08aa046c546418f86f215aa04dc187013643840c78b670c62006402e8b63067a14fc22e418f8c62063a0c8cb6923d230ec0ba418f900a27520c3c007161906164248e4b075d0606229919f1ae6391c3e0835307822034200417583962004397416b87be09c408a8d1f03020b7a08dc11b04e1031626f80c5016e135a08dc3df0235009e22c8df90f06009c3bf83530782210a0acc7db0bbe307460981c71822360c10e8353144d046e0ba8159023605aa0bac235061d05ae16f832f045a35b20acc7d115160b7a0a9d0150d521eac80a86a902ee0ba446f413380b20ddc25b85e4824b090c02b8629024903be19e8fa900a218a412181770ab211b42308533017a03ba092c29b02ee131c2d4810f8a66030407740fb8a920c6a075c27b011903a62cb85248193001c00b40bb90522d6442440b780a602e41f78334816b0b540fb4095858a06aa012c33d01aa373a011c0511805007e2ca833d0c66209a003c01f004600940038065850a01948b3800300121ff2032c635050a1bac672803b230e32342a7891105b20b4c2248c9d00ca146c7cd4047942a011c56f40078046001c774802480c7034c0c34045865e183c2e44007804600942ca854f003e06cc05a81ed20f2001c7c6900f04e60a040f381ef01ca0b640318045026602547b18b65044e05d204ac2730d4a3264252825f0dc202da022c04501ae03a2031c023004a153c05a8007201e07bc0e3808b0c6a1e5405d81a0800f008c01280b50116007c83c85950a9e018c04a800d01ae2a341708727000230743e480c90e2a001c2da8dfb021d032604a80d705c2008c01280b50116007c546800900c603240d98b6716ca089c5b8842b16460b3a04ac023004a02d40458063003e153c0f685950c6a06cc6b4804501ca0b64479826f19321294139825f0dc202dc38a809516ce2d94113815316c502de83c81331d0e21ac8898b8c8117153c0f680d3027635a40724063816e0b84012854f016a07b401180bb089a18d43ca80130b2a007c031808b01f60b6438986df0dae1bbc26c85290a2e049407586ae80c700942a780b503da008c31a8595003e35a407282d90e2623cc64c86d706260c5437784d90a2617f42dd806301d7071c0db40958a9e07b42268d031eb604ec10381ef201e080c009859501ae332c04a825f0b76438c10d8d0d059103a62a781ed1f1a0a04072813b0b2a18d4022870f01d208ec63f819e8193153c0f685950c6a011404580fb05b20a8c38786df0dae1bbc26c85290a221aac34640bb8a9e26b40068044816f008c01280b501ae011431a854f03da074c0728ccb062e04ec189828b0366025416685f30026) (ReplayFast.packedGroup 6 0xd6004856c804f0804004c00904ee00ec02380270b2200d45ce403b811e011c20c802d0a9e0024013837916c612ec72e8226806b009c0168145230100260238009011e168401a803b009601a401681310ade0cf42818b71044a32c4546826316d101a6023804b028a00ea025c72b004d00ee0ee8027804e00ec0258069165e025e037809280d309a4025803b008e00b4611809280cb18dc104404b811e153c01d910d00122a34134858500760cec047854f008e31b4025879b00d201bc3e1841f083220f46238bc908aa115c5e3404b84d200ec047854f063a18dc5b3403b8976002404780350076012c01681b700d640dc5488b11170e2dd45c78d2d06b21cf43cf9018809700d431a85850076023c2a78e3f028a2dd48db8b8706b2025c570804b170a036c0978c9b04221812025c09715c218d42c2803b011e153c71f8b75236e10640328035170e012c1ac90f3110610fc88840978c6a161401d808f0a9e38fc8db8009006a332c04b8f7116ea2e1c025828b170a17541ac815c8133014c67140958a9e06bc0d8820d12cd012e0048a90808f009c597403b9666009e0038b0d004e0024025809d02ce00ec19d80350392023c5498a9f008e1f0c54d404b804e2d9c01a81190392073401d833b013a023c0788035023207240e6848300760cec04780690f862dfc5db86631e562e8a023c43f025500ee04e84ba804f027425d85850a4a01ac04e8009011e00ec0139195151e04c40234027806a072404e8009011e00641488a8d04d2009c5b8403b806a072404e80070366023c00c8f2b03ea00ec05d8585008647fc2618525006a0064004812300d6023c5c18ba7153e012c1ac811902660e344a6403b8b1a2db42c280350a4a023c31b80db067a02740038fff08060a2c07b8e6a804310e401d8b4e801300240108b64805f063c5984021813201ac19e803501a60254004802f011e12ec56e8b630c66013c7f78b6906c211443248021165e26742814099801200bc0478577097502560048226806f4a540164021805e2b74027809d000e00d45878b1d13a60642004c0df001201a41344009811e025402c80090126153c06f800304d203441068281036100260b28b2f012a016458680350392015406f8043005e008404a8009006e130c2368244806f025402c809901be09a402a8009005e023c01a80190b0a14ec06485470c16132401b8fc70bf2094c3e583108193025402c8055006a006409a409981be09a404a805500b20024017808f006a0064294846104a600dc09a409581be023c01a801901f20254037895703062cbc06485d8812b023c04a80990752044c1c884611dc600bc04a81130986023c04c83a90722118406a81008227023c04c83ad005e03e404a80d50b0a0e7c1f1845b08c210c4080c49b04a5026601780f9012a0dbc23080d50b0a0e6c1f18253012a03e41b780d50201025604a8093165e037c04c80f8804328e45b98a1316c62b745b384b1187a0084424409581f2037c017808f006a00642c280070a9e0824597922d01a20ca4106811b075a02542e38d470bde0e7c85c911b09b614a4094835d0226001480687f2812b023c06f8007165e046c1d680f901a2083491682090a9e00bc01a80190b0a16e417a81b1035600140a3839f07c6062c04a900d09f217e20a3cca309b61454711411b81f2037c0178585073a046c27a814680972bbc0258a4a828f023c2c2802d01a2153c10685cc820318dc92e40f981be09a204ac10d022a37f4160809481bf0e5407c40d19ac648b4197829901a1018e31a813b00c63d6a068d22d12ce070a017c02f01a210b4134402f805e0344216805b0b0a037c0498525165e0266047809916e5037e04780350032255c0da40d1805e2c3425d809d1a422cba05ad15b166500be0178d2102c900be25d80df005e05940688cdb011e1e6c0a9854f0b0a135475f80b5055e3f140bb817b02f204041fc841b1c7e14242e38d670d920552080c08f0b0a358c16a832f0de2484c2f586d881bf03440b2802f011e1e6c01a858504d201a40378b63083e037c5b382e50fba074c1e0834281bf00d4047806916c61e6c037841f0b0a0404000872516e227bc39e84bf08a204440e98864816b00540688207041a02d47ad402f800e016c01780df0016023c2c28635104d00be152802f03aa000c77d805700b6010c0a9808f0a9e034401a80190b0a05cc4b6810d08a205240bd814702f23d6c4b381b105ea17342e38edd0c1a07142f6888b0db20ccc78e8361232d05ce017805300b6000c0a9808f0a9e034401a80190b0a04a49428495022a05e4512402f80a6016c005800302a6023c2a781ad0fe606e47ad8939037e0c34697802e82a7054c0eb8165800e2cba0a9c0071b422cba06fc3051665023e1ee8153011e206c06f858500de024c8db81650c660f720b2cb671036023c06f806f012616148db83dd0c5a059431c80691df6005417f4165811e037c40d83dd06763ad45b7408f9036037c1d383dd011e0e540a9c0df01f3006c597408f8c6a037c00d85851102023c07c8465161a1ff40a98697165d03e65b38a8d0b0a037c21686350036023c0ca8b2f10b622046b48c9b065e358463f803500320cfc1b984551472206c5b48add02e615bc1ac847f12f1023e2c286351102037c216801b006a023c59c8b371506)) (q (ReplayFast.packedGroup 6 0x14c42d8efb234a02541978ef30432196c753405381ba0a9c095404b800e2c3406b80e3013a2dcc06b8add01b62d9c0698a8d004e03dc025804f0f8e2d8c6bf8b64809711542588170808b249407b4021847a009a005c83119960adc21682dd0b2a0184022853d0a9a153c144802d056a0c8c17982f11f1e002c252802100a6012c2e583a100be07840ac80b51666018c59e405f874220c466582b705120cac1918061005a10b4158816d0e1608e46678071186e0f0407a802d166603e4062404b80a6151c4188ccb056e0b742db8083010200440ce83750e16078415840219062332c15b80450a9e0ad42ca854d05123e3c17882f306460184016844b0a8e0b74509804b0b6e017c02b81e105621c2c0ce8b0d013a008202fc15901960086010805e8097165403080450a9e00b400585471062332c15b854d05120cac0f982b505e2112c21685cb1dfa4a1420686ab005a2c3404e8021014e2d22022c59500c201140168b0d013a2cba022c0d70b2a011403d88f30422002a022c0d71ad23234003859500c220c466582b7085a0b74022804b0d523dc40af832f1eb62ccc0058b3d00da12942668f830112183c03e4089800e17241d0806280fb095c12682590c3206b41f88003015a026a031c10900c62d1a022c59501ae35a44188ccb056e18d40228c9b1eb6259c0444045808a3234003863500f9018e3db8c471e9101162ca8061191a035c6b480071062332c15b842d0c6a348409d80630bc6002c5998b3d00da0cbc51b84a50116011494c813f16b9022e1248089925e06b2022c32f0b2a0114307924502e901ee06b8d69000e13342ca883119960adc216863500a60054807820f01ca0544690880f0276022c197834923da3dd412a85c9242601ec6b685450d8a050451b8301077a02220a8d00f191a035c6b480070c6a332c17b8c9b00fb01f449840e5800e3dc4597400b8b2a01844188ccb056e18d416e80d71f861b7c36e88f30d4a112c37786f10512153c0728f5b001605bc0298015201e055c1a491ed0492095429185c90482430c0a886a90d8e1a140af906f06e6128a0a8c5231062332c15b842d0c6a19f4158879502ea0eec1f9400b85ba035c0aa81510016015c2918f7322961aa439140618c6a0b7406b879d09a6018436e418f9e6e15f20bfc28f02c505d62cc85fa81b30364263817f0f89002600481748317002493f40e38012038a0c2c00924f5021600480848307002429f4181801211e20bec0090ce105ee004847282f30024420417380121cba0b8c0091251059e004890282cb002434a416380121bb20b0c0090bad028600480a082bb0024402415380121f5a0a6c0090f69052600490c0828f002465b4145801221ea09fc00910dd049e004886a823f0024430411580122162087c0091071042e00487e0821300241c240c580120e02061c00d1a6d02e600487e8809718c4151804a816f00347d440a7814e261c4c285571305029e05389b10ab626aa053c55d1ca5026e0aa81090299022619c8541067617fc04d88d51096022444c400d801a001c19e8145165d026e04d8b5307962d5a04dc3cf07922d6a03ec33d067201f203fc0090c4100e600485de804700240dd400d801a2b7401a833b16c900360068a3906762d94004890e801b00e40058011017235b40548023065a003409f810b0e390036011832d0072002c05c80a902fa30e42908d6d0a860cf40a2800d06720cec008827104de0ac42b987af00fe10141f8833900f32cbc01ec0090135008e01c800b017202a40be800d0a86004401e826f1f6a0cbc0b082f1004500f601c800b017202a40be8c390a4235b42a18541067a0ce419d801105ba0b4409f832f02e2008c202821507e2430c2de85f9023e3ef473d82970d3e11ec34540398a86150419e8145001a002c19d8011028e00e419683291f6a08dc11c82dd016e03140618215007a05c40a790c30b7a05dc053811f0bee13f48a280790572069a01ec543028e0cf40a2832d046e08e405b8fb50016058c01e40c38a86051c19e8145065a08dc11c80b701723ed4005801100fe329c280803d827e043c08f84fd057e48aa01cc543028e0cf40a28011007208dc19782d102c247ec0114039843a150419e8145001a0ce429e800b06760044124824d0186091c01c803d00fe329c8658353093e0e8420681270a0245ac1db8f790a66171c0bd814904760b6c08a8fcd051636fc68486390daa054c19e8b6682a700242aa83390676054c0ae8cc108a629243d0837c82bb0ce45b14153946e2d145988b3f07f62d020a4c353043a0cf40a28e73078233f468f828b165e0ce46328b62828f0c4c02541458a7a219c01641358012159206ec85b0c620a9c0d381c304d6001401880dc825f14c43538ef0825722fc14288fb03460712076c00901d904a614281db10a6377c74e80ff19ce48a2091c29f1d85046e0028697025a08ac14f86b6823300243ed40eb887e03aa089c0090e7104063128f9511523f7441886fe81f31ee407bc0090a6d03c600482fa81bf3ce404940d589ce0344778838d1269034639d8bc10d4d032606d86290126170c05d8551025a0a1446c829f2452339480982df0dea107205dc629025a0a147ee85c3054e0a7c019822b0d6d023e152812c80d30b6416989668097035c16b404780121dba01dc009254d) (ReplayFast.packedGroup 6 0x19606886370012002c02a81f100ca05b42bd406580d60e341b88407082a14ac0cf91f480ab139c097858080930024005806b0a963ce40ed812901a9004e1c68370801309dc0048b0d000e2da40058b6b16da2cbc301801314720f3c077818103b23412009cb6d01ee0cf40538a1300162dac3d387b9020e2d9404d801313aa36041ac889708a233342768adc80132da4005833d03260024049928100aa2dac5b68b7100ca07445b9813d184601245b240558c6e064c005806b067a2dac5b68b7103a2275409e808b009207fc10b8b65184604840638b7315ba0394382815b12c1002602a8b2f16de18a40044055965e072c0254037800e002c081403583220372005c055006a09dc31b800b067a2cbc5b9928116e200dc5b6870500ce151c94a8f01151a151410e84590b2e099c5b24067806a2cbc9408b7100162dcc01b8b6d0e0a09dc02a863700ca15341eb80c9161a042c0898c7118760454139828304fe065c05d81c714a606fc0678a8c80cb2da43828b6f029a1a4c145866f20d2114413980731dc500de13b8035165e4a045b88637067a04c449c864d006e2da40868b6f151a1a4c145845902cd015601a82770c6e0cf402a8131165e27545b49281127200dc5b880ed1519015602a8035165d01564ea8b6d25022dc40058b7304ee18dc94a8a8d021a11642134035806a001c31b8009161900d60338b690516001c13b8131161a18dc07d8119182600d40328a3902ba310c02a4065806a01740038b0d0c6e03ec0924035851609dc0118039038e087409880b700ca01dc1a9803500770b8401d40358262151c0d9806b00ae00d4298852907e21fdc05883030932117c0448fec80ef09dc08c8c1d078e333201ac1b30a8e15fc30a8637006a025475c8580806b015c31b8035048614cc78784c701b202040c1816e80cb09dc098800b1e5601945b680771442023c50f40778b2e01648ff80e904ee046460e809b05ce0f0401380f1068e01dc22c8a72816f09dc011813103662c8a029cc43079e088c3be80531a4e11a45b8406780ce2da402e8277000e18dc19e854702622c3407d811916da05e40b0405593be2e2c008806b0b2e01541d88e2501d204dc20582c280cf019c5b4408f86ca2812033c131185e0b2c8348273000e18dc005808f02d601c45098b7316da2b745b880670eda179a047c63701d209dc0988b6d0a3e057c5b240899e1e3b1c0c640658b2e016403291fe803f147c013400585120012005c5950c660cf44138b0d013a2cbc9408093206e1684044800b0e06498c32685031a9608cc78a801f038e0a2c48d80b704e600c48838b27029a2cb2005c0930b2a0cf435d800b045208cc09f400b867a165435d86330a8a050c80e80890016024c611806b0382077c09f8255011e0624057816d07e1023e7878c21015d007e0448d4b04663c540ef8503003e0cf43198fef00161c44385808f006e025c049818d02f6352c11984b90d8a014447e908d049e095c1dc85ca811f023c59e8b5100d62c245a181190fb22d241c189ce811f006c04e8add0682009a001c0030a0d0196032808f08c2308c09c863702d20a2c1528b0d165e2b7407b875502c603f4092c33d027900be035802f13ca022c1e8902c81df2db44ea834b16d503360268b8e817708a4117832e80f701ec619408f898604ca042c013013501ce21c8152806b090c31480730fee35bc714846d098e38da00ec035003a001c0478b2e803b00d401b8b2f04ee2c34314809d16ca2dcc00e80fb02ba275451c8035010a022c2b34085867a33740778125002d00d605d803500d62c345978b63151a00f45b8828f02e62da42a480848177033401ac007006a2cbc2a88503017503360498233219a352c78a8035067a333c02b864d25020a7c0aa926f049e095400b819f01520f6c06681411f8100d65b2803515b9064603585f10199063e787818883070ca417482ef1f2a00120bdcf151a9608cc3d6829f094243f401588fc82eb0dac299838d2335002605c8777001104b614b869d025905c631b80fa82db14ac2988164825f104c30f40c5818a025203dc07b0a96076c27391bf025e37a203dc54b00f63cdc8df8ef0800b00141764099800a0262047c005011d02ee00280ba81df001407740ff800a03fa004c005001105ae002840282d300140b54125800a0492090c005024100ce002803282cb00142e94161800a11720afc00507b10576002818282af00142774155800a19820a8c0050ccd04460028110829f00142af413f800a07ea09ec005027904ee0028942825b001446b412b800a1ac2091c005133d04560028164821b00144ca4109800a058207dc00502b903e600283de81eb001428e40e5800a05a2071c0050e8d037e0028f9281bb001481c40db800a04b206bc0050ff9034e0029268818b001492e40b7800a3b2205ac005243d029e0028dce813700148d94095800a420a045c005016d02260028c9a81070014086400f800a003a040c005029d01f60028629088a197c249843280f7075c0c740718c4a11ba036c5390c4d018e0ac910480c30cec07d405f800a02dc06f40538c4a05ea025cd77022500c67378112800b00c406d802d00a643840698b71151a115c00290790229001606d8031005a00144b281228063012c597400581b600b40028f9b03aa00c414281b10c56))) (q (q (ReplayFast.packedGroup 6 0x2cbc013800900162dac3b484a5024e048c83c810913a9002e04e8b7301d62dbc084812313a9002604e8b7301721ddc07b81931426107c0058b6b014203ac7d081ff16de072c0cc8b69001209cc0808b708017016c07b859702fa0be45468b710136005c08e83e50015004e15288be8023000c79c802c801705dc3fb8e73043a00a4011828b0105002622987a70f8e378c1a3919f084612241ff850509ca0d7a002c003005a036c142862b000a32341538fdd025200ca002c11b01ad000e0018011000a051456e4003804e0044002800b000601340048013018618dc0798038802700440268277000a000c03580f3007a2a4404880cc8013002400180f3059900460048a388017004458640098012001400380130016282c00e8c230036118a00ec005000e00240058a0b03162c42005c005001601fc13b400b801216b400d800b000a0274009800914262dbc5b985b116c9002e31480050012000c005801d1ec23b8402c83e701e6018425b83bf082202b410e8235045a37bc0a8814f10560a2c4cd8c11084a1e043aa8a1301fa2b7200dc4bd000500260458009004a001431b803a8027002c5b540098012022c0088005161a2dc4546817f13a900460038005800a2cba004c005000601ac03c4005800618dc89f80050276000c002913f05264a54940833d0126352c1198057199e071c00480891b7209cc00880ad016600ac07b80310e8227340738a7c802300140019281252a44fc14980931a9608cc19e8ccf00123c3c0c68141094a0a7c0448db90f5e09cc0e380f300160f041ed80a31f8200c400884e91621004608f8b108013015c4c780a907b600ac12a92551f1238d2002d13f053e000c94a92810c6e002c0c78009012e024c6a582330022004c0578255000a014478086230bfa3ab438f85151c6d004e31b80348023000c19e914b0012024c6a581c7012e007456e800b0aa6365c0718273039e013c5b2400980064a5494080111b72002451c806f1a96007403485e88013000c0438009014a0322004c011252a4a0400980e30bd203d400440139ac6000a008d13f053e000c14982811ac60cba004c117004d0016297852b09ba0632001c005185e41a481e8637000a09dc001800919960564599801115b2013c0af40118012056459d400980122cbc00989d480132cbc035800b0c6e001407c80d3000609dc0038b0d16da002451c823b047e088c1e7899104ee0f3c002906904e618dc005815d008e06042d38b888013002c13b8019067a022c09e8b6b078e2d9428f87e280072db4597801b002200240028c2f00e2000c51c8b7304ee0f3c11183f516e1000e597801300062752009c00702e22c32001c059001200146178b2f00360044038863701f2002c035808b01360484881819b05be0c9c18180a91cca000c4b7802b0182366c0418583031a1a841c84011965e001c586801b0c6e01ac0098011006e00fc5dd80fb16962794020808b024200ba020c27702321fd401b8b4b0e6e28e4031850b188619b40c2403f8036001c02040118036001c31b800501f241a4004803f002209dc00d8013000e2c340028c2f059618dc5db80fb02320d9440e89e10fea2a6c2528469024628e414d816a802309dc00d80130016001c31b8005002204643fa8041175a0d942348a97147204e40b54041800a18dc07c9069001200fe09682888027002c5d48bb517620046002906904e630bc1658637011a207c21c84a52431001602480550082002c586828b16d6284c0ff8e2d03922754002804904ee0154586828b001601045b58a1303fe38b40e489d5038e2db404e8b73002618dc01f829700220a8c0328351001215240298157088e05d451c404180ba015402482770c6e2c34009828b004603ec020403f80aa012413b8b0d0c6e004c145802301f600fc02e8041867a04f4591403f809218dc13b80f70516008c008801300d62c8c5098121112e2b72008c013165e004431b805500772c3407d89d4807303ec4eb401180262cbc004800b00aa2c3404e859f00ea001613b828b001600e40e380f70f4e18dc0048067000a0a5c1a8803b06420042002c01300aa18dc0028009001600fc0b682b1065a0af47cc403f8c6e0024005829501a2017c008c583007e010400880cb017e030430f40678c6e0d4c1c6834508a20252032c4c301690016191832505420a8c002405f820a031202ac0070093004c597403b8c5e3ae434d809480270024005806b252a4a0414f82930092024c490832f002636e407180890076152403a8077029601f42cf809b00b20e3c00b80ab1cca02f40de837100d900ee00492952502004c6dc80890c6e0a7c1498049012624841978fdd01a2015401d81e503e2019c02883c104ee03dc54687a71a662dc201dc0090126248494092950c6e01cc0048093124209dc940929500be00ec29c86370012002c02c91ff02da02041c84013853e0a4c00492810092024c490832f161a4a5431b800b04e60a0c06885dd02da187c01881c70026160c1b681650a22025202ad2810526034400480490126248414f9295001601540f280648103187c1c6858280ef00240f28f0100be0a7c1498921065e4a5431b800b0a9201d46f7814b02560c841b5807d0b3e027c881853280e705b4009c009001601ac30f80130b05014605780b100a24952033c63702d9) (ReplayFast.packedGroup 3 0x2cba002c00516da000c01681db1a963bec005c015026900160018011005a1744005866513aa004c5468457001a22fc14588450d0616b40028b6e801b000c01681db002a03fc807807a8017000c0168b1b16e100260138003001a064c01680090016147a006c00316cd002e0018b670006064c0168b2f013a2dcc0018193005a01740878c4700160064006816100122d9407084771c66314c6aa8b628017000c0c9802d00162cba004c0b9165e002456e85c11426048c005c00b13a90026597800916c603dc29a800b13aa048c20f83e11f022da40e581730062012c145827301be2dba005c1c9009604245b740098006)) (q (ReplayFast.packedGroup 2 0x46c41f084511e36454a005c009161a0ce4010814701322b72000c00b017214f40008043001d002e006800900162c32006c00300122c342a88b6f0a9e32c429c8007165e00142aa8d61001a01bc042837f16da18744ea8b6306e6112c83a860306b226a2006c009161a14f4053801e800b2da40048005030e) (q (ReplayFast.packedGroup 1 0x245868007165e044c08c81490e7a30745b88345219e11440888a8c800300040048b0d000e2cbc002855510ce002c5b280f5021e311c0138043083e) (ReplayFast.packedGroup 0 0x316ce01140048b0d000e2cbc02181e313aa00045b1800506b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29794 : (runProg 6 (evenMask 217) (s29794,get4 s29794 0) p29794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h89 h98 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29794 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3831,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z1116 u21 21),Z6878,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2041 48),Z7785,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2840⟩,⟨⟨Z297,Z4160,Z297,Z297⟩,⟨(R u89 Z1338 89),Z7313,(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2240,Z3037⟩,⟨⟨Z544,Z4572,Z544,Z544⟩,⟨(R u32 Z1574 32),(R (R Z7452 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2389 112),(R Z3210 u128 128)⟩,⟨⟨Z767,Z5357,Z767,Z767⟩,⟨Z1892,(R (R Z7658 u21 21) u85 85),Z1892,Z1892⟩,(R Z2678 u115 115),Z3505⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3871,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1165,(R (R Z6981 u21 21) u85 85),Z1165,Z1165⟩,(R (R Z2108 u9 9) u57 57),(R Z2891 u128 128)⟩,⟨⟨Z330,Z4247,Z330,Z330⟩,⟨(R u89 Z1398 89),(R (R Z7353 u34 34) u98 98),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2287 112),Z3092⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4657,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7522 u34 34) u98 98),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2436 112),(R Z3261 u128 128)⟩,⟨⟨Z924,Z5644,Z924,Z924⟩,⟨Z1924,(R (R Z7674 u21 21) u85 85),Z1924,Z1924⟩,Z2734,Z3644⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3993,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1201,(R (R Z7112 u21 21) u85 85),Z1201,Z1201⟩,(R u10 Z2155 10),(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z386,Z4355,Z386,Z386⟩,⟨(R u96 Z1451 96),Z7384,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2331,Z3132⟩,⟨⟨Z648,Z4761,Z648,Z648⟩,⟨Z1770,(R (R Z7577 u21 21) u85 85),Z1770,Z1770⟩,(R u113 Z2516 113),Z3357⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6747,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R (R Z7736 u34 34) u98 98),Z1977,Z1977⟩,Z2779,Z3699⟩⟩,⟨⟨⟨Z262,Z4073,Z262,Z262⟩,⟨(R u89 Z1286 89),Z7147,(R u89 Z1286 89),(R u89 Z1286 89)⟩,Z2219,Z2997⟩,⟨⟨(R u10 Z475 10),Z4411,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1519,(R (R Z7426 u21 21) u85 85),Z1519,Z1519⟩,Z2347,Z3158⟩,⟨⟨Z705,Z5101,Z705,Z705⟩,⟨Z1850,Z7619,Z1850,Z1850⟩,(R (R Z2650 u50 50) u51 51),Z3430⟩,⟨⟨Z1023,(R (R Z6826 u21 21) u85 85),Z1023,Z1023⟩,⟨Z2016,(R (R Z7752 u34 34) u98 98),Z2016,Z2016⟩,(R Z2810 u51 51),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R (R Z6934 u21 21) u85 85),Z1137,Z1137⟩,⟨(R u112 Z2064 112),Z7814,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2865 u64 64)⟩,⟨⟨Z308,Z4184,Z308,Z308⟩,⟨(R Z1359 u74 74),Z7325,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2253 48),(R Z3047 u115 115)⟩,⟨⟨Z554,Z4607,Z554,Z554⟩,⟨(R u32 Z1579 32),(R (R Z7491 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2406 48),(R Z3236 u64 64)⟩,⟨⟨(R Z773 u80 80),Z5436,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1899,(R (R Z7662 u21 21) u85 85),Z1899,Z1899⟩,(R u49 Z2686 49),Z3538⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z1180,(R (R Z7056 u21 21) u85 85),Z1180,Z1180⟩,Z2113,(R u113 Z2927 113)⟩,⟨⟨(R Z347 u67 67),Z4292,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1402 89),(R (R Z7357 u34 34) u98 98),(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2306,(R Z3103 u128 128)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4669,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1648 96),(R (R Z7526 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2473 112),Z3320⟩,⟨⟨(R Z930 u81 81),Z5770,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1953,(R (R Z7678 u21 21) u85 85),Z1953,Z1953⟩,Z2750,Z3651⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4017,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1232 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2184 u74 74) u98 98),Z2985⟩,⟨⟨(R Z401 u80 80),Z4367,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1458 96),Z7393,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2335,Z3138⟩,⟨⟨Z659,Z4921,Z659,Z659⟩,⟨Z1796,(R (R Z7591 u34 34) u98 98),Z1796,Z1796⟩,(R u113 Z2550 113),Z3384⟩,⟨⟨Z992,(R (R Z6783 u34 34) u98 98),Z992,Z992⟩,⟨Z1990,(R (R Z7740 u34 34) u98 98),Z1990,Z1990⟩,Z2783,Z3706⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4093,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z7167,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,Z2226,Z3006⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4441,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1546 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2359 48),(R Z3184 u64 64)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5175,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1854,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),Z1854,Z1854⟩,Z2666,Z3451⟩,⟨⟨Z1028,(R (R Z6840 u34 34) u98 98),Z1028,Z1028⟩,⟨Z2020,(R (R Z7757 u34 34) u98 98),Z2020,Z2020⟩,Z2817,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z6961 u34 34) u98 98),Z1141,Z1141⟩,(R u112 Z2071 112),Z2873⟩,⟨⟨Z315,Z4203,Z315,Z315⟩,⟨(R Z1381 u25 25),(R (R Z7335 u21 21) u85 85),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2273 112),Z3052⟩,⟨⟨(R Z562 u67 67),Z4624,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1602 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2428 112),Z3251⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5564,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1906,(R (R Z7666 u21 21) u85 85),Z1906,Z1906⟩,(R u49 Z2698 49),Z3589⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1192,(R (R Z7070 u21 21) u85 85),Z1192,Z1192⟩,Z2131,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R Z352 u67 67),Z4305,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1411,(R (R Z7361 u34 34) u98 98),Z1411,Z1411⟩,Z2314,Z3108⟩,⟨⟨Z627,Z4713,Z627,Z627⟩,⟨Z1659,(R (R Z7569 u21 21) u85 85),Z1659,Z1659⟩,(R u112 Z2481 112),Z3325⟩,⟨⟨(R Z934 u81 81),Z5847,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1960,(R (R Z7682 u21 21) u85 85),Z1960,Z1960⟩,(R Z2759 u50 50),Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2189,Z2989⟩,⟨⟨(R u65 Z443 65),Z4389,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1498 89),(R (R Z7399 u21 21) u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2339,Z3147⟩,⟨⟨Z667,Z4974,Z667,Z667⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7595 u34 34) u98 98),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2557 113),Z3412⟩,⟨⟨Z1005,Z6812,Z1005,Z1005⟩,⟨Z2004,(R (R Z7744 u34 34) u98 98),Z2004,Z2004⟩,Z2787,Z3756⟩⟩,⟨⟨⟨Z286,Z4109,Z286,Z286⟩,⟨(R u89 (R Z1306 u81 81) 89),Z7293,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,Z2230,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z519,Z4511,Z519,Z519⟩,⟨(R u96 Z1556 96),(R (R Z7444 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2375 112),Z3193⟩,⟨⟨Z724,Z5234,Z724,Z724⟩,⟨(R Z1866 u98 98),(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2670,Z3489⟩,⟨⟨Z1036,(R (R Z6844 u34 34) u98 98),Z1036,Z1036⟩,⟨Z2024,(R (R Z7763 u34 34) u98 98),Z2024,Z2024⟩,Z2827,Z3810⟩⟩⟩,⟨⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R Z1145 u85 85),(R (R Z6975 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2083,Z2882⟩,⟨⟨(R Z322 u3 3),Z4224,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1394,(R (R Z7339 u21 21) u85 85),Z1394,Z1394⟩,(R u112 Z2280 112),Z3080⟩,⟨⟨(R u10 Z567 10),Z4647,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1606 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2432 112),Z3255⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5633,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1919,(R (R Z7670 u21 21) u85 85),Z1919,Z1919⟩,(R u113 Z2718 113),Z3614⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3981,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1196 u85 85),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2136,Z2946⟩,⟨⟨Z380,Z4333,Z380,Z380⟩,⟨(R u96 Z1444 96),Z7374,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2327,Z3121⟩,⟨⟨(R Z640 u9 9),Z4721,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7573 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2507 113),Z3335⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6738 u34 34) u98 98),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1972 u98 98),(R (R Z7686 u21 21) u85 85),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2774,Z3668⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),(R (R Z7134 u34 34) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2209,Z2993⟩,⟨⟨(R u65 Z450 65),Z4400,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1505 89),(R (R Z7411 u21 21) u85 85),(R u89 Z1505 89),(R u89 Z1505 89)⟩,Z2343,Z3154⟩,⟨⟨Z671,Z5042,Z671,Z671⟩,⟨Z1828,Z7603,Z1828,Z1828⟩,Z2646,Z3422⟩,⟨⟨Z1018,(R (R Z6822 u21 21) u85 85),Z1018,Z1018⟩,⟨Z2010,(R (R Z7748 u34 34) u98 98),Z2010,Z2010⟩,Z2797,Z3761⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,⟨(R u10 Z1326 10),Z7306,(R u10 Z1326 10),(R u10 Z1326 10)⟩,Z2236,Z3029⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4560,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z7448 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2385 112),(R Z3205 u128 128)⟩,⟨⟨Z762,Z5271,Z762,Z762⟩,⟨Z1871,(R (R Z7654 u21 21) u85 85),Z1871,Z1871⟩,Z2674,Z3498⟩,⟨⟨Z1040,Z6863,Z1040,Z1040⟩,⟨Z2028,(R (R Z7767 u34 34) u98 98),Z2028,Z2028⟩,(R Z2835 u115 115),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1117 u21 21),(R (R Z6889 u21 21) u85 85),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u48 Z2050 48),Z7805,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2841⟩,⟨⟨Z298,Z4161,Z298,Z298⟩,⟨(R u89 Z1340 89),(R (R Z7320 u21 21) u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2241,Z3038⟩,⟨⟨Z545,Z4576,Z545,Z545⟩,⟨(R u32 Z1576 32),Z7463,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2390 112),Z3211⟩,⟨⟨Z768,Z5375,Z768,Z768⟩,⟨Z1894,(R (R Z7659 u21 21) u85 85),Z1894,Z1894⟩,(R Z2679 u115 115),Z3506⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3872,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1167,(R (R Z6992 u34 34) u98 98),Z1167,Z1167⟩,(R (R Z2109 u9 9) u57 57),(R Z2892 u128 128)⟩,⟨⟨Z335,Z4251,Z335,Z335⟩,⟨(R u89 Z1399 89),(R (R Z7354 u34 34) u98 98),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2292,(R Z3099 u128 128)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4661,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1643 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2437 112),(R Z3262 u128 128)⟩,⟨⟨Z925,Z5645,Z925,Z925⟩,⟨Z1927,(R (R Z7675 u21 21) u85 85),Z1927,Z1927⟩,Z2743,Z3645⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,⟨(R u32 Z1203 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R Z2157 u34 34),(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z391,Z4357,Z391,Z391⟩,⟨(R u96 Z1452 96),Z7386,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2332,Z3133⟩,⟨⟨Z651,Z4806,Z651,Z651⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7588 u34 34) u98 98),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u113 Z2518 113),Z3359⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6767 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1984,(R (R Z7737 u34 34) u98 98),Z1984,Z1984⟩,Z2780,Z3701⟩⟩,⟨⟨⟨Z263,Z4077,Z263,Z263⟩,⟨(R u89 Z1290 89),Z7151,(R u89 Z1290 89),(R u89 Z1290 89)⟩,Z2223,Z2998⟩,⟨⟨(R u10 Z478 10),Z4415,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1521 32),(R (R Z7427 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2348,Z3163⟩,⟨⟨Z706,Z5116,Z706,Z706⟩,⟨Z1851,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z1851,Z1851⟩,(R (R Z2651 u50 50) u51 51),Z3445⟩,⟨⟨Z1024,(R (R Z6827 u21 21) u85 85),Z1024,Z1024⟩,⟨Z2017,(R (R Z7753 u34 34) u98 98),Z2017,Z2017⟩,(R Z2812 u51 51),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R (R Z6947 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u112 Z2065 112),Z7845,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2867⟩,⟨⟨Z309,Z4187,Z309,Z309⟩,⟨Z1360,Z7330,Z1360,Z1360⟩,(R u48 Z2254 48),(R Z3049 u115 115)⟩,⟨⟨Z557,Z4613,Z557,Z557⟩,⟨(R u96 Z1599 96),Z7497,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2407 48),Z3248⟩,⟨⟨(R Z774 u80 80),Z5474,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1900,(R (R Z7663 u21 21) u85 85),Z1900,Z1900⟩,(R u49 Z2687 49),Z3540⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z1181,Z7064,Z1181,Z1181⟩,Z2121,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R Z348 u67 67),Z4297,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1403,(R (R Z7358 u34 34) u98 98),Z1403,Z1403⟩,Z2311,(R Z3104 u128 128)⟩,⟨⟨Z618,Z4671,Z618,Z618⟩,⟨(R u96 Z1649 96),(R (R Z7528 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2474 112),Z3321⟩,⟨⟨(R Z931 u81 81),Z5771,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1954,(R (R Z7679 u21 21) u85 85),Z1954,Z1954⟩,Z2754,Z3653⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1235 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2186 u74 74) u98 98),Z2986⟩,⟨⟨(R Z403 u80 80),Z4383,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1466,Z7394,Z1466,Z1466⟩,Z2336,Z3140⟩,⟨⟨Z660,Z4940,Z660,Z660⟩,⟨(R Z1812 u115 115),(R (R Z7592 u34 34) u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2552 113),Z3385⟩,⟨⟨Z993,(R (R Z6794 u21 21) u85 85),Z993,Z993⟩,⟨Z1993,(R (R Z7741 u34 34) u98 98),Z1993,Z1993⟩,Z2784,Z3708⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4097,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z7168,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,Z2227,Z3009⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4485,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1547 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2360 48),Z3189⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5196,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1863,(R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98),Z1863,Z1863⟩,Z2667,Z3456⟩,⟨⟨Z1029,(R (R Z6841 u34 34) u98 98),Z1029,Z1029⟩,⟨Z2021,(R (R Z7758 u34 34) u98 98),Z2021,Z2021⟩,Z2821,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3856,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u85 85),(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u112 Z2073 112),Z2876⟩,⟨⟨Z316,Z4219,Z316,Z316⟩,⟨(R u89 Z1388 89),(R (R Z7336 u21 21) u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2274 112),Z3054⟩,⟨⟨(R Z563 u67 67),Z4632,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2429 112),Z3252⟩,⟨⟨Z883,Z5566,Z883,Z883⟩,⟨Z1911,(R (R Z7667 u21 21) u85 85),Z1911,Z1911⟩,(R u113 Z2708 113),Z3591⟩⟩,⟨⟨⟨Z184,Z3885,Z184,Z184⟩,⟨Z1193,(R (R Z7083 u21 21) u85 85),Z1193,Z1193⟩,Z2133,(R u113 Z2936 113)⟩,⟨⟨Z353,Z4308,Z353,Z353⟩,⟨(R u32 Z1418 32),Z7362,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2315,Z3113⟩,⟨⟨Z628,Z4715,Z628,Z628⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7570 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3326⟩,⟨⟨Z936,Z5864,Z936,Z936⟩,⟨Z1966,(R (R Z7683 u21 21) u85 85),Z1966,Z1966⟩,Z2764,Z3663⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1242 96),(R (R Z7131 u34 34) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2203,Z2990⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4391,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1499 89),(R (R Z7401 u34 34) u98 98),(R u89 Z1499 89),(R u89 Z1499 89)⟩,Z2340,Z3151⟩,⟨⟨Z668,Z4978,Z668,Z668⟩,⟨Z1818,Z7597,Z1818,Z1818⟩,(R Z2574 u98 98),Z3417⟩,⟨⟨Z1010,Z6814,Z1010,Z1010⟩,⟨Z2006,(R (R Z7745 u34 34) u98 98),Z2006,Z2006⟩,Z2789,Z3758⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,⟨Z1307,(R (R Z7295 u21 21) u85 85),Z1307,Z1307⟩,Z2231,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z522,Z4525,Z522,Z522⟩,⟨(R u96 Z1557 96),(R (R Z7445 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2376 112),Z3194⟩,⟨⟨Z735,Z5236,Z735,Z735⟩,⟨(R Z1867 u98 98),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2671,Z3493⟩,⟨⟨Z1037,(R (R Z6845 u34 34) u98 98),Z1037,Z1037⟩,⟨Z2025,(R (R Z7764 u34 34) u98 98),Z2025,Z2025⟩,Z2828,Z3813⟩⟩⟩,⟨⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R Z1146 u85 85),(R (R Z6978 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2084,(R Z2887 u128 128)⟩,⟨⟨(R Z323 u3 3),Z4225,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1395,(R (R Z7340 u21 21) u85 85),Z1395,Z1395⟩,(R u112 Z2281 112),Z3086⟩,⟨⟨Z599,Z4649,Z599,Z599⟩,⟨(R u96 Z1607 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2433 112),(R Z3258 u128 128)⟩,⟨⟨Z920,Z5634,Z920,Z920⟩,⟨Z1920,(R (R Z7671 u21 21) u85 85),Z1920,Z1920⟩,(R u113 Z2719 113),Z3616⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3983,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1197 u85 85),(R (R Z7109 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u10 Z2140 10),Z2958⟩,⟨⟨Z382,Z4335,Z382,Z382⟩,⟨(R u96 Z1445 96),Z7375,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2328,(R Z3127 u57 57)⟩,⟨⟨(R Z643 u9 9),Z4725,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7574 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2508 113),Z3337⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6744,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1973 u98 98),(R (R Z7687 u21 21) u85 85),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2775,Z3670⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1281 89),(R (R Z7135 u34 34) u98 98),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2212,Z2994⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4403,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1508,(R (R Z7413 u34 34) u98 98),Z1508,Z1508⟩,Z2344,Z3155⟩,⟨⟨(R u10 Z676 10),Z5046,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1839 u34 34),Z7608,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2647,Z3424⟩,⟨⟨Z1019,(R (R Z6823 u21 21) u85 85),Z1019,Z1019⟩,⟨Z2013,(R (R Z7749 u34 34) u98 98),Z2013,Z2013⟩,Z2807,Z3762⟩⟩,⟨⟨⟨Z294,Z4131,Z294,Z294⟩,⟨(R u10 Z1327 10),(R (R Z7308 u21 21) u85 85),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2237,Z3031⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4564,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z7449 u34 34) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2386 112),(R Z3206 u128 128)⟩,⟨⟨Z763,Z5286,Z763,Z763⟩,⟨Z1880,(R (R Z7655 u21 21) u85 85),Z1880,Z1880⟩,(R Z2675 u115 115),Z3500⟩,⟨⟨Z1041,Z6870,Z1041,Z1041⟩,⟨Z2029,(R (R Z7768 u34 34) u98 98),Z2029,Z2029⟩,(R Z2836 u115 115),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R (R Z6920 u21 21) u85 85),Z1133,Z1133⟩,⟨(R u112 Z2058 112),Z7808,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2862 u64 64)⟩,⟨⟨Z299,Z4164,Z299,Z299⟩,⟨(R u89 Z1342 89),(R (R Z7322 u34 34) u98 98),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2242,Z3044⟩,⟨⟨Z548,Z4587,Z548,Z548⟩,⟨(R u32 Z1577 32),Z7476,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2403 48),Z3222⟩,⟨⟨(R Z771 u80 80),Z5399,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1896,(R (R Z7660 u21 21) u85 85),Z1896,Z1896⟩,Z2681,Z3510⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3873,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1172 u21 21),(R (R Z6995 u34 34) u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2110,(R u113 Z2921 113)⟩,⟨⟨Z336,Z4253,Z336,Z336⟩,⟨(R u89 Z1400 89),(R (R Z7355 u34 34) u98 98),(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2295,(R Z3100 u128 128)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4665,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1644 96),(R (R Z7524 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3317⟩,⟨⟨Z926,Z5666,Z926,Z926⟩,⟨Z1934,(R (R Z7676 u21 21) u85 85),Z1934,Z1934⟩,Z2748,Z3647⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1221 32),(R (R Z7114 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2165,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z398,Z4361,Z398,Z398⟩,⟨(R u96 Z1456 96),Z7387,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2333,Z3134⟩,⟨⟨Z657,Z4819,Z657,Z657⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7589 u34 34) u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3375⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6769 u34 34) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1988,(R (R Z7738 u34 34) u98 98),Z1988,Z1988⟩,Z2781,Z3703⟩⟩,⟨⟨⟨Z267,Z4081,Z267,Z267⟩,⟨(R u89 Z1292 89),Z7163,(R u89 Z1292 89),(R u89 Z1292 89)⟩,Z2224,Z2999⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4416,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1522 32),(R (R Z7428 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2349 48),(R Z3179 u64 64)⟩,⟨⟨Z707,Z5122,Z707,Z707⟩,⟨Z1852,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),Z1852,Z1852⟩,(R (R Z2652 u50 50) u51 51),Z3446⟩,⟨⟨Z1025,(R (R Z6828 u21 21) u85 85),Z1025,Z1025⟩,⟨Z2018,(R (R Z7754 u34 34) u98 98),Z2018,Z2018⟩,(R Z2813 u51 51),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3852,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z6949 u34 34) u98 98),Z1139,Z1139⟩,⟨(R u112 Z2067 112),Z7851,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2869⟩,⟨⟨Z310,Z4197,Z310,Z310⟩,⟨Z1368,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),Z1368,Z1368⟩,(R u48 Z2259 48),(R Z3050 u115 115)⟩,⟨⟨(R Z559 u67 67),Z4615,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2408 48),Z3249⟩,⟨⟨(R Z775 u80 80),Z5501,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1901,(R (R Z7664 u21 21) u85 85),Z1901,Z1901⟩,(R u49 Z2692 49),Z3572⟩⟩,⟨⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z1184,Z7066,Z1184,Z1184⟩,Z2125,(R u113 Z2930 113)⟩,⟨⟨(R Z349 u67 67),Z4300,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1404,(R (R Z7359 u34 34) u98 98),Z1404,Z1404⟩,Z2312,Z3105⟩,⟨⟨Z621,Z4707,Z621,Z621⟩,⟨(R u96 Z1652 96),(R (R Z7529 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2477 112),Z3322⟩,⟨⟨(R Z932 u81 81),Z5809,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1958,(R (R Z7680 u21 21) u85 85),Z1958,Z1958⟩,(R Z2756 u50 50),Z3656⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4033,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1236 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2187 u74 74) u98 98),Z2987⟩,⟨⟨(R Z404 u80 80),Z4384,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1487 u21 21) u25 25),Z7396,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,Z2337,Z3141⟩,⟨⟨Z665,Z4942,Z665,Z665⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7593 u34 34) u98 98),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2553 113),Z3388⟩,⟨⟨Z995,(R (R Z6796 u34 34) u98 98),Z995,Z995⟩,⟨Z1995,(R (R Z7742 u34 34) u98 98),Z1995,Z1995⟩,Z2785,Z3719⟩⟩,⟨⟨⟨Z276,Z4101,Z276,Z276⟩,⟨(R u89 (R Z1304 u81 81) 89),Z7169,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,Z2228,Z3018⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨(R u96 Z1548 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2362 48),Z3190⟩,⟨⟨(R Z721 u80 80),Z5202,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1864,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),Z1864,Z1864⟩,Z2668,Z3460⟩,⟨⟨Z1030,(R (R Z6842 u34 34) u98 98),Z1030,Z1030⟩,⟨Z2022,(R (R Z7759 u34 34) u98 98),Z2022,Z2022⟩,Z2822,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u85 85),(R (R Z6973 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u112 Z2074 112),Z2878⟩,⟨⟨Z320,Z4221,Z320,Z320⟩,⟨(R u89 Z1389 89),(R (R Z7337 u21 21) u85 85),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u112 Z2275 112),Z3055⟩,⟨⟨(R Z564 u67 67),Z4635,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1604 96),(R (R Z7506 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2430 112),Z3253⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5567,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1912,(R (R Z7668 u21 21) u85 85),Z1912,Z1912⟩,(R u113 Z2712 113),Z3594⟩⟩,⟨⟨⟨Z186,Z3973,Z186,Z186⟩,⟨Z1194,(R (R Z7085 u34 34) u98 98),Z1194,Z1194⟩,Z2134,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z354,Z4311,Z354,Z354⟩,⟨(R u32 Z1430 32),Z7371,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2319,Z3114⟩,⟨⟨Z634,Z4716,Z634,Z634⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7571 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2501 49),Z3327⟩,⟨⟨Z941,(R (R Z6721 u34 34) u98 98),Z941,Z941⟩,⟨Z1970,(R (R Z7684 u21 21) u85 85),Z1970,Z1970⟩,Z2771,Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1244 96),(R (R Z7132 u34 34) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2204,Z2991⟩,⟨⟨(R u65 Z447 65),Z4392,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,Z7407,Z1502,Z1502⟩,Z2341,Z3152⟩,⟨⟨Z669,Z4984,Z669,Z669⟩,⟨Z1824,Z7598,Z1824,Z1824⟩,Z2628,Z3418⟩,⟨⟨Z1016,(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98),Z1016,Z1016⟩,⟨Z2007,(R (R Z7746 u34 34) u98 98),Z2007,Z2007⟩,Z2795,Z3759⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,⟨(R u10 Z1323 10),(R (R Z7297 u34 34) u98 98),(R u10 Z1323 10),(R u10 Z1323 10)⟩,Z2233,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z531,Z4541,Z531,Z531⟩,⟨(R u96 Z1558 96),(R (R Z7446 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2377 112),Z3202⟩,⟨⟨(R Z748 u16 16),Z5242,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1868 u98 98),(R (R Z7652 u21 21) u85 85),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2672,Z3495⟩,⟨⟨Z1038,(R (R Z6846 u34 34) u98 98),Z1038,Z1038⟩,⟨Z2026,(R (R Z7765 u34 34) u98 98),Z2026,Z2026⟩,Z2833,Z3820⟩⟩⟩,⟨⟨⟨⟨Z160,Z3869,Z160,Z160⟩,⟨Z1148,(R (R Z6979 u21 21) u85 85),Z1148,Z1148⟩,(R Z2105 u9 9),(R Z2888 u128 128)⟩,⟨⟨(R Z326 u3 3),Z4227,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1396,(R (R Z7341 u21 21) u85 85),Z1396,Z1396⟩,(R u112 Z2285 112),Z3087⟩,⟨⟨Z600,Z4652,Z600,Z600⟩,⟨(R u96 Z1608 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2434 112),(R Z3259 u128 128)⟩,⟨⟨Z922,Z5635,Z922,Z922⟩,⟨Z1922,(R (R Z7672 u21 21) u85 85),Z1922,Z1922⟩,(R u113 Z2724 113),Z3617⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3985,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1198 u85 85),(R (R Z7110 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u10 Z2143 10),Z2959⟩,⟨⟨Z383,Z4341,Z383,Z383⟩,⟨(R u96 Z1446 96),Z7376,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2329,(R Z3130 u57 57)⟩,⟨⟨(R Z644 u9 9),Z4727,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7575 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2509 113),Z3351⟩,⟨⟨Z967,Z6745,Z967,Z967⟩,⟨(R Z1975 u98 98),(R (R Z7733 u34 34) u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2776,Z3675⟩⟩,⟨⟨⟨Z247,Z4067,Z247,Z247⟩,⟨(R u89 Z1283 89),(R (R Z7136 u34 34) u98 98),(R u89 Z1283 89),(R u89 Z1283 89)⟩,Z2217,Z2995⟩,⟨⟨(R u10 Z471 10),Z4407,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1511 89),(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R u89 Z1511 89),(R u89 Z1511 89)⟩,Z2345,Z3156⟩,⟨⟨(R u10 Z678 10),Z5060,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1841 u34 34),Z7614,(R Z1841 u34 34),(R Z1841 u34 34)⟩,Z2648,Z3427⟩,⟨⟨Z1021,(R (R Z6824 u21 21) u85 85),Z1021,Z1021⟩,⟨Z2014,(R (R Z7750 u34 34) u98 98),Z2014,Z2014⟩,(R Z2808 u51 51),Z3763⟩⟩,⟨⟨⟨Z295,Z4135,Z295,Z295⟩,⟨(R u89 Z1335 89),(R (R Z7310 u34 34) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2238,Z3032⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4565,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1570,(R (R Z7450 u34 34) u98 98),Z1570,Z1570⟩,(R u112 Z2387 112),(R Z3207 u128 128)⟩,⟨⟨Z764,Z5289,Z764,Z764⟩,⟨Z1886,(R (R Z7656 u21 21) u85 85),Z1886,Z1886⟩,(R Z2676 u115 115),Z3501⟩,⟨⟨Z1095,Z6872,Z1095,Z1095⟩,⟨Z2030,Z7769,Z2030,Z2030⟩,(R Z2838 u115 115),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R (R Z6922 u34 34) u98 98),Z1134,Z1134⟩,⟨(R u112 Z2061 112),Z7811,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2864 u64 64)⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨Z1351,Z7323,Z1351,Z1351⟩,(R u48 Z2243 48),(R Z3046 u115 115)⟩,⟨⟨Z550,Z4605,Z550,Z550⟩,⟨(R u32 Z1578 32),(R (R Z7489 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2405 48),(R Z3235 u64 64)⟩,⟨⟨(R Z772 u80 80),Z5400,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1897,(R (R Z7661 u21 21) u85 85),Z1897,Z1897⟩,(R u49 Z2682 49),Z3531⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3874,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1174 u21 21),(R (R Z6996 u34 34) u98 98),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2112,(R u113 Z2924 113)⟩,⟨⟨Z346,Z4285,Z346,Z346⟩,⟨(R u89 Z1401 89),(R (R Z7356 u34 34) u98 98),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2302,(R Z3101 u128 128)⟩,⟨⟨(R Z616 u80 80),Z4668,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1645 96),(R (R Z7525 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2472 112),Z3319⟩,⟨⟨Z929,Z5732,Z929,Z929⟩,⟨(R Z1945 u34 34),(R (R Z7677 u21 21) u85 85),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2749,Z3649⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1229 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2168,Z2978⟩,⟨⟨(R Z400 u80 80),Z4363,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1457 96),Z7392,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2334,Z3135⟩,⟨⟨Z658,Z4869,Z658,Z658⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7590 u34 34) u98 98),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u113 Z2549 113),Z3382⟩,⟨⟨Z989,(R (R Z6781 u21 21) u85 85),Z989,Z989⟩,⟨Z1989,(R (R Z7739 u34 34) u98 98),Z1989,Z1989⟩,Z2782,Z3704⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4084,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u89 Z1293 89),Z7166,(R u89 Z1293 89),(R u89 Z1293 89)⟩,Z2225,Z3005⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4419,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1535 32),(R (R Z7429 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2351 48),(R Z3181 u64 64)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5158,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1853,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),Z1853,Z1853⟩,Z2665,Z3447⟩,⟨⟨Z1027,(R (R Z6839 u34 34) u98 98),Z1027,Z1027⟩,⟨Z2019,(R (R Z7755 u34 34) u98 98),Z2019,Z2019⟩,Z2816,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3854,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1140,(R (R Z6959 u21 21) u85 85),Z1140,Z1140⟩,(R u112 Z2070 112),Z2870⟩,⟨⟨Z314,Z4199,Z314,Z314⟩,⟨Z1380,(R (R Z7334 u21 21) u85 85),Z1380,Z1380⟩,(R u112 Z2269 112),(R Z3051 u115 115)⟩,⟨⟨(R Z560 u67 67),Z4619,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2409 48),Z3250⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1905,(R (R Z7665 u21 21) u85 85),Z1905,Z1905⟩,(R u49 Z2693 49),Z3578⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,⟨Z1191,Z7067,Z1191,Z1191⟩,Z2130,(R u113 Z2933 113)⟩,⟨⟨(R Z351 u67 67),Z4301,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1406,(R (R Z7360 u34 34) u98 98),Z1406,Z1406⟩,Z2313,Z3107⟩,⟨⟨Z622,Z4709,Z622,Z622⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2478 112),Z3323⟩,⟨⟨(R Z933 u81 81),Z5838,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1959,(R (R Z7681 u21 21) u85 85),Z1959,Z1959⟩,(R Z2757 u50 50),Z3658⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4037,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1238 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2188 u74 74) u98 98),Z2988⟩,⟨⟨(R Z405 u80 80),Z4387,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1488 u21 21) u25 25),Z7398,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,Z2338,Z3146⟩,⟨⟨Z666,Z4946,Z666,Z666⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7594 u34 34) u98 98),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2555 113),Z3397⟩,⟨⟨Z999,(R (R Z6808 u34 34) u98 98),Z999,Z999⟩,⟨Z1996,(R (R Z7743 u34 34) u98 98),Z1996,Z1996⟩,Z2786,Z3733⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,⟨(R u89 (R Z1305 u81 81) 89),Z7171,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,Z2229,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z518,Z4500,Z518,Z518⟩,⟨(R u96 Z1549 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2364 48),Z3192⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5231,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1865 u98 98),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2669,Z3488⟩,⟨⟨Z1031,(R (R Z6843 u34 34) u98 98),Z1031,Z1031⟩,⟨Z2023,(R (R Z7760 u34 34) u98 98),Z2023,Z2023⟩,Z2823,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3861,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1144 u85 85),(R (R Z6974 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u112 Z2076 112),Z2879⟩,⟨⟨(R Z321 u3 3),Z4223,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1390 89),(R (R Z7338 u21 21) u85 85),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2279 112),Z3056⟩,⟨⟨Z565,Z4644,Z565,Z565⟩,⟨(R u96 Z1605 96),(R (R Z7507 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2431 112),Z3254⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5603,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1918,(R (R Z7669 u21 21) u85 85),Z1918,Z1918⟩,(R u113 Z2713 113),Z3613⟩⟩,⟨⟨⟨Z187,Z3976,Z187,Z187⟩,⟨(R Z1195 u85 85),(R (R Z7095 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2135,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R Z378 u16 16),Z4315,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1440 96),Z7373,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2326,Z3115⟩,⟨⟨(R Z639 u9 9),Z4719,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7572 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3328⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6736 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1971 u98 98),(R (R Z7685 u21 21) u85 85),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2772,Z3666⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4049,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2205,Z2992⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4399,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1504 89),Z7408,(R u89 Z1504 89),(R u89 Z1504 89)⟩,Z2342,Z3153⟩,⟨⟨Z670,Z4986,Z670,Z670⟩,⟨Z1826,Z7601,Z1826,Z1826⟩,Z2645,Z3420⟩,⟨⟨Z1017,(R (R Z6821 u21 21) u85 85),Z1017,Z1017⟩,⟨Z2009,(R (R Z7747 u34 34) u98 98),Z2009,Z2009⟩,Z2796,Z3760⟩⟩,⟨⟨⟨Z291,Z4117,Z291,Z291⟩,⟨(R u10 Z1324 10),Z7305,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2235,Z3026⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4551,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7447 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2378 112),Z3203⟩,⟨⟨Z761,Z5248,Z761,Z761⟩,⟨(R Z1870 u98 98),(R (R Z7653 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2673,Z3496⟩,⟨⟨Z1039,(R (R Z6847 u34 34) u98 98),Z1039,Z1039⟩,⟨Z2027,(R (R Z7766 u34 34) u98 98),Z2027,Z2027⟩,(R Z2834 u115 115),Z3821⟩⟩⟩,⟨⟨⟨⟨Z161,Z3870,Z161,Z161⟩,⟨Z1154,(R (R Z6980 u21 21) u85 85),Z1154,Z1154⟩,(R (R Z2107 u9 9) u57 57),(R Z2890 u128 128)⟩,⟨⟨Z329,Z4243,Z329,Z329⟩,⟨(R u89 Z1397 89),(R (R Z7342 u21 21) u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2286 112),Z3088⟩,⟨⟨Z611,Z4653,Z611,Z611⟩,⟨Z1624,(R (R Z7511 u21 21) u85 85),Z1624,Z1624⟩,(R u112 Z2435 112),(R Z3260 u128 128)⟩,⟨⟨Z923,Z5638,Z923,Z923⟩,⟨Z1923,(R (R Z7673 u21 21) u85 85),Z1923,Z1923⟩,(R Z2731 u85 85),Z3642⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3989,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1200 u85 85),(R (R Z7111 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u10 Z2146 10),Z2962⟩,⟨⟨Z385,Z4353,Z385,Z385⟩,⟨(R u96 Z1450 96),Z7381,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2330,(R Z3131 u57 57)⟩,⟨⟨Z647,Z4731,Z647,Z647⟩,⟨Z1765,(R (R Z7576 u21 21) u85 85),Z1765,Z1765⟩,(R u113 Z2515 113),Z3352⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6746,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1976 u98 98),(R (R Z7734 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2777,Z3697⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,⟨(R u89 Z1284 89),Z7145,(R u89 Z1284 89),(R u89 Z1284 89)⟩,Z2218,Z2996⟩,⟨⟨(R u10 Z472 10),Z4408,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1516 u85 85),(R (R Z7425 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2346,Z3157⟩,⟨⟨(R Z695 u16 16),Z5095,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1844 u34 34),Z7616,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z2649 u50 50) u51 51),Z3428⟩,⟨⟨Z1022,(R (R Z6825 u21 21) u85 85),Z1022,Z1022⟩,⟨Z2015,(R (R Z7751 u34 34) u98 98),Z2015,Z2015⟩,(R Z2809 u51 51),Z3765⟩⟩,⟨⟨⟨Z296,Z4152,Z296,Z296⟩,⟨(R u89 Z1337 89),Z7312,(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2239,Z3035⟩,⟨⟨Z542,Z4568,Z542,Z542⟩,⟨Z1572,(R (R Z7451 u34 34) u98 98),Z1572,Z1572⟩,(R u112 Z2388 112),(R Z3208 u128 128)⟩,⟨⟨Z765,Z5291,Z765,Z765⟩,⟨Z1887,(R (R Z7657 u21 21) u85 85),Z1887,Z1887⟩,(R Z2677 u115 115),Z3503⟩,⟨⟨Z1114,Z6873,Z1114,Z1114⟩,⟨(R u48 Z2035 48),Z7774,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2839 u115 115),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29794 ok29794)
