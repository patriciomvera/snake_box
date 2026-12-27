import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30845 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 756683904920084496) (lf 135248118464622) (lf 286725)) (node (lf 7583703081) (lf 6715371533333206204444) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 7748380185467472363532) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 927843783054671907) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 9150422816960100646942) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 141302814277665) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 882787998524538902) (lf 3219847) (lf 3219847))) (node (node (lf 119857371906203) (lf 7600959357463881646096) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091053) (lf 7822347321140702724136) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 141297579835418) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7231871364596804927524) (lf 3457325) (lf 3457325))) (node (node (lf 10846928735012546469922) (lf 8855220865286147522584) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 179226167328839) (lf 8043618184630142189620) (lf 179226167328839) (lf 179226167328839)) (node (lf 131957033337000) (lf 141300398407748) (lf 131957033337000) (lf 131957033337000)) (node (lf 3440993) (lf 945847188461338662) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 918817891967852568) (lf 13221798021) (lf 13221798021)) (node (lf 1378133375302656034) (lf 9371765730346996776988) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948497) (lf 9298122895628379537484) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 882782500966400012) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295670917) (lf 1135020364117164067) (lf 14295670917) (lf 14295670917)) (node (lf 3825655833) (lf 8043744273325080887326) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 891801246301208588) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 7748371185964799000602) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 6862891440528599253016) (lf 14832345229) (lf 14832345229)) (node (lf 17114325179) (lf 8043618180232095678508) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 1157533966891794468) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 9076599815166644076580) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 1648379043718479918) (lf 141301337931858) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3244397) (lf 7748524321546269409330) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 1080950779503992862) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 8855419025868775440412) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135158341) (lf 8855419053356566134862) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754468896956) (lf 7305604289999667413014) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87421443301511) (lf 6198790635077291409424) (lf 87421443301511) (lf 87421443301511)) (node (lf 16711622825) (lf 8855220874082240544808) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 801729254424723478) (lf 14564270233) (lf 14564270233)) (node (lf 3375385) (lf 7231925402294775332890) (lf 3375385) (lf 3375385))) (node (node (lf 855771900802187414) (lf 8855148807692109463576) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564833) (lf 9298239971626505338924) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 945847192018108454) (lf 729121) (lf 729121)) (node (lf 3293509) (lf 945846089083928612) (lf 3293509) (lf 3293509))) (node (node (lf 1044936280432255140) (lf 7822347312344609701912) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 22146662476) (lf 9298140897932261146678) (lf 22146662476) (lf 22146662476)) (node (lf 66528305913909) (lf 141303619682414) (lf 66528305913909) (lf 66528305913909)) (node (lf 3178869) (lf 1098976173398802482) (lf 3178869) (lf 3178869)))) (node (node (node (lf 774704907479523460) (lf 1135001672419213347) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633258023) (lf 7895963155152276619294) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 9371927891819419615318) (lf 16443416773) (lf 16443416773)) (node (lf 140754603131070) (lf 738672810448420886) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12416393367) (lf 8043492064049366286352) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 9150404808059149271080) (lf 4094124077) (lf 4094124077)) (node (lf 120960977617050) (lf 738675003700289562) (lf 120960977617050) (lf 120960977617050)) (node (lf 3490079) (lf 7748524308352129875994) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 9150341748868272947224) (lf 417827) (lf 417827)) (node (lf 1459212463857270853) (lf 9298077843139431333934) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 1157533967831318578) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457357) (lf 801732000519438374) (lf 3457357) (lf 3457357))) (node (node (lf 846773498580074636) (lf 6198817663272125448220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378572) (lf 7896134307331279798330) (lf 120960239378572) (lf 120960239378572)) (node (lf 69827109511223) (lf 7305604284502109274124) (lf 69827109511223) (lf 69827109511223)) (node (lf 3277179) (lf 9002956972751445442630) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1089541) (lf 819734300642795536) (lf 1089541) (lf 1089541)) (node (lf 11879702673) (lf 7895963154052764991516) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9150512912042392404040) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 7231925394598193938444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114910844559501) (lf 1144016568389681187) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802505322663) (lf 7600959365160463040542) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 10805583994) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 945838393307840534) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 7600977371862391160848) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9371873823335123632168) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1157560354500165658) (lf 16980353229) (lf 16980353229)) (node (lf 3440943) (lf 747687705345048612) (lf 3440943) (lf 3440943))) (node (node (lf 1324087980348203042) (lf 6715425574329711493144) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 118211393151111) (lf 9371864822732938641460) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 141300398506052) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539297) (lf 91266847965222) (lf 3539297) (lf 3539297)))) (node (node (node (lf 108862792450183) (lf 774704900767768604) (lf 108862792450183) (lf 108862792450183)) (node (lf 102266796671155) (lf 9150422815860589019164) (lf 102266796671155) (lf 102266796671155)) (node (lf 1522266157846528083) (lf 9371927886321861476428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702429936633724986) (lf 891789699415851020) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 116560313385092) (lf 1135024762163740707) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639541) (lf 9371927861033094037534) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 88520082161676) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 9002749782979330211866) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870935) (lf 6198817661073102192664) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 8043699245025388494892) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 141298250924068) (lf 14967038159) (lf 14967038159)) (node (lf 3522875) (lf 882795694300626980) (lf 3522875) (lf 3522875))) (node (node (lf 97318121824421) (lf 8043618169236979400728) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 9371846809433940754486) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722695761) (lf 141301338030162) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211631) (lf 891810590942085170) (lf 3211631) (lf 3211631)))) (node (node (node (lf 42333143965709) (lf 918826688060915747) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154611) (lf 9298239962830412316700) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230532) (lf 9150666037728258162766) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2089087) (lf 9076491721079005593622) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879239) (lf 5829873768000938803216) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455804051482) (lf 7600869298665473605672) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626341195859) (lf 1157540563022135318) (lf 67626341195859) (lf 67626341195859)) (node (lf 3195163) (lf 801725403315453978) (lf 3195163) (lf 3195163))) (node (node (lf 999903581619609750) (lf 6346436649659320827928) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1548449) (lf 7896026214343152943150) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 141298385125414) (lf 1827025) (lf 1827025)) (node (lf 3227975) (lf 1044925281691566116) (lf 3227975) (lf 3227975))) (node (node (lf 1532079) (lf 9150512885654113337368) (lf 1532079) (lf 1532079)) (node (lf 7315529805) (lf 9298276005921082507318) (lf 7315529805) (lf 7315529805)) (node (lf 1675407238955171892) (lf 1157560360539963508) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3277175) (lf 1107983373056262194) (lf 3277175) (lf 3277175)))) (node (node (node (lf 918828892453707908) (lf 963865983540641827) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 9372081014206750490710) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105473) (lf 747680008897871894) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 7379472327789397770256) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 7822257249148155150376) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 747686059164614682) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 891797396802551834) (lf 3309861) (lf 3309861))) (node (node (lf 10773132748219717271556) (lf 7379472332187444281368) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1459212463857246212) (lf 9371873826633658515502) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 66528037642281) (lf 97867340283954) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227987) (lf 7305793449980110340134) (lf 3227987) (lf 3227987))) (node (node (lf 11142328850567662002214) (lf 7379409283991684235292) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 9371873833230728282170) (lf 7449731143) (lf 7449731143)) (node (lf 1684412239320891446) (lf 6125057699778824273932) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3416479) (lf 1044943973389238342) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483134469) (lf 963849490866135056) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 9371702679952213475356) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 8855419050058031251528) (lf 14027448521) (lf 14027448521)) (node (lf 136905775456441) (lf 801717706868277260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 936845490254913676) (lf 981896874993221667) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 9150485867354883948574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 693631317086257164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 1098960780236013590) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 9298239956233342550032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 8855419032465845207080) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 801730896981164065) (lf 6376087639) (lf 6376087639)) (node (lf 3227955) (lf 747687706284572708) (lf 3227955) (lf 3227955))) (node (node (lf 100617059360903) (lf 6863008534118911098904) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661570228358) (lf 9298140896832749518900) (lf 117661570228358) (lf 117661570228358)) (node (lf 1639378441600868396) (lf 141300532609094) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3260771) (lf 1107976775717994534) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4899151877) (lf 774706000279396382) (lf 4899151877) (lf 4899151877)) (node (lf 1482805) (lf 8043681221830785957916) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 9298276018015710412876) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732019261) (lf 945832895749701644) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30238650343447) (lf 1135026961187029027) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 7379472340983537303592) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1107974028415385612) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 7231871359099246788634) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 6715326495137909162008) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 8855364991469339918380) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 90168141053985) (lf 14966972575) (lf 14966972575)) (node (lf 3440961) (lf 7748524313849688014884) (lf 3440961) (lf 3440961))) (node (node (lf 128105521160359) (lf 7896107267041817853976) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249747652) (lf 8855364996966898057270) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140753663492304) (lf 1157560359734657128) (lf 140753663492304) (lf 140753663492304)) (node (lf 3309935) (lf 945853786470629426) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9887797112474236461060) (lf 1116985074618007587) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12685058213) (lf 6420223629252828135454) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 9372081009808703979598) (lf 14832804051) (lf 14832804051)) (node (lf 69827243663455) (lf 7231862349700968775702) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 118209782145159) (lf 7379400270195359711248) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107355) (lf 9150395800859894513704) (lf 12685107355) (lf 12685107355)) (node (lf 8255135771) (lf 141297311383574) (lf 8255135771) (lf 8255135771)) (node (lf 3326235) (lf 7305793443383040573466) (lf 3326235) (lf 3326235))) (node (node (lf 270361) (lf 6862945483724127797272) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 7600959373956556062766) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 1157559255793827878) (lf 1810641) (lf 1810641)) (node (lf 3162443) (lf 90168141660196) (lf 3162443) (lf 3162443))) (node (node (lf 11068316686594672459788) (lf 8043744270026546003992) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7315496973) (lf 7896107285733515526202) (lf 7315496973) (lf 7315496973)) (node (lf 139104664330421) (lf 6051207673089068548108) (lf 139104664330421) (lf 139104664330421)) (node (lf 3424633) (lf 9002902928456405270596) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5301985297) (lf 1144009971319816227) (lf 5301985297) (lf 5301985297)) (node (lf 101717107957927) (lf 7379508364282998194206) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 9298276025712291807322) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 7231925400095752077334) (lf 1056881) (lf 1056881))) (node (node (lf 1270064574955225115) (lf 7379508356586416799760) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107741) (lf 9150422822457658785832) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 891801247240732698) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 9002956948562189631514) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063557) (lf 6715398552731947221016) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 8855419035764380090414) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621357445551554600) (lf 141299190448178) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391829) (lf 9002893904764476096550) (lf 3391829) (lf 3391829))) (node (node (lf 1450033) (lf 8043492070646436053020) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 8855401027962940342330) (lf 7449862223) (lf 7449862223)) (node (lf 136905775308983) (lf 7748371178268217606156) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539325) (lf 1044950569653698642) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 11074117765) (lf 1134986279256350736) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 8043591149838238384156) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 9372081006510169096264) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302006923448) (lf 8560172032700990390284) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295670937) (lf 1144026463994478627) (lf 14295670937) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 8043708244528061857822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 747686058225090572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 6125057707475405668378) (lf 3514795) (lf 3514795))) (node (node (lf 14832345243) (lf 9372080975723843518480) (lf 14832345243) (lf 14832345243)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 882795697723179044) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 8560090981101837107236) (lf 3391797) (lf 3391797))) (node (node (lf 100066833784966) (lf 7896026202248525037592) (lf 100066833784966) (lf 100066833784966)) (node (lf 7047028807) (lf 7379535399074901999670) (lf 7047028807) (lf 7047028807)) (node (lf 69826572574767) (lf 141300532723782) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211625) (lf 7748515314347014651954) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4899282961) (lf 918821190502735902) (lf 4899282961) (lf 4899282961)) (node (lf 11363716797751741530148) (lf 9371864809538799108124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14631485651) (lf 8855401038958056620110) (lf 14631485651) (lf 14631485651)) (node (lf 114852675792889672658288700) (lf 6051225692985136201750) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252030385236410391) (lf 1135043453861691427) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 6715398561528040243240) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 725164212468531222) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 747682207921127450) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 8855419034664868462636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056863) (lf 801732003941990438) (lf 1056863) (lf 1056863)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034123428) (lf 9298059816646293913624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553869) (lf 9298122883533751631926) (lf 6107553869) (lf 6107553869)) (node (lf 1153054011328954544) (lf 141303619682412) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3457393) (lf 1044932978272960562) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112710479126669) (lf 918828887084204067) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796951) (lf 7379454321087469649950) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 9372081013107238862932) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457138711704186097745982) (lf 738672809508896790) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386017198214) (lf 6862900443329807499280) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12550824091) (lf 7822239234749645635624) (lf 12550824091) (lf 12550824091)) (node (lf 122060556427474) (lf 1107974029086474262) (lf 122060556427474) (lf 122060556427474)) (node (lf 3473693) (lf 882790196742488090) (lf 3473693) (lf 3473693))) (node (node (lf 1319065) (lf 7822176175558769311768) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 8855337970971087274030) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 141298385240102) (lf 2105561) (lf 2105561)) (node (lf 3293515) (lf 7305712385186817523750) (lf 3293515) (lf 3293515))) (node (node (lf 11879686285) (lf 9298239960631389061144) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 9298059835337991585850) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554908508340) (lf 6051225687487578062860) (lf 138554908508340) (lf 138554908508340)) (node (lf 3187075) (lf 945863682075279428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 148439304618000) (lf 927841584031383587) (lf 148439304618000) (lf 148439304618000)) (node (lf 135802102669479) (lf 9150404802561591132190) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 9372081028500401651824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105585) (lf 882787997585014806) (lf 2105585) (lf 2105585))) (node (node (lf 120407194837147) (lf 9150404794865009737744) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 9150485872852442087464) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1157552657918656538) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 84669778198554) (lf 3457321) (lf 3457321))) (node (node (lf 94569275629700) (lf 7600842268271616311320) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 1157540566109143108) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359067) (lf 891803992932794406) (lf 3359067) (lf 3359067))) (node (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 14899871951) (lf 9150566947541339553850) (lf 14899871951) (lf 14899871951)) (node (lf 1144050661371592886) (lf 738667312890281996) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3506559) (lf 9076897078030818508882) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 17314365444) (lf 774698303698001936) (lf 17314365444) (lf 17314365444)) (node (lf 7583703057) (lf 6862945485923151052828) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9372080998813587701818) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 747674511205515276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 401425) (lf 963872580610506787) (lf 401425) (lf 401425)) (node (lf 135801968418983) (lf 9297996769550045495326) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068499) (lf 17247862817) (lf 135804653068499) (lf 135804653068499)) (node (lf 3227907) (lf 945838392368316438) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952629915) (lf 7822320286348798918672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 7896134297435675148328) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1098966830100152346) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 7305658340891777351716) (lf 3506477) (lf 3506477))) (node (node (lf 10846928735012546469922) (lf 9150368770466037219352) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118211393167559) (lf 7822320306140008218676) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355079848104) (lf 1157559257807093828) (lf 136355079848104) (lf 136355079848104)) (node (lf 3473761) (lf 945847188595556390) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 927825091356811288) (lf 11208417415) (lf 11208417415)) (node (lf 1378133375436873762) (lf 7379535384781250838556) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8855378520966094717072) (lf 9371909871923351961676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243499579) (lf 7748524300655548481548) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98966516727940) (lf 1144027563506122787) (lf 98966516727940) (lf 98966516727940)) (node (lf 8120639543) (lf 8855419026968287068190) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 945844441829752844) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 8560027925209495666714) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 7379400274593406222360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 7822320301741961707564) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 945846092506480676) (lf 14967070927) (lf 14967070927)) (node (lf 3473719) (lf 801730901813116964) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 7379535382582227583000) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125765) (lf 8043681236124437119030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648386740299874350) (lf 1157559258746617938) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3260781) (lf 8560181060790966075442) (lf 3260781) (lf 3260781)))) (node (node (node (lf 15944059559941) (lf 1134993975837745182) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685058227) (lf 9150566931048665137180) (lf 12685058227) (lf 12685058227)) (node (lf 12544200349672429731908) (lf 9150566958536455831630) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153060609204125884) (lf 7748326147769501958166) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 100615985504407) (lf 7379382255796850196496) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 9150368779262130241576) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 882794047717539862) (lf 16711884953) (lf 16711884953)) (node (lf 3408153) (lf 7305712378589747757082) (lf 3408153) (lf 3408153))) (node (node (lf 999887088878043286) (lf 9150296712871999160344) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 2105535) (lf 9372026947921477763116) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 1157540564095877158) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342661) (lf 9002956954059747770404) (lf 3342661) (lf 3342661))) (node (node (lf 12550791341) (lf 7896134288639582126104) (lf 12550791341) (lf 12550791341)) (node (lf 22146662478) (lf 9150666024534118629430) (lf 22146662478) (lf 22146662478)) (node (lf 68727329169461) (lf 141303753916526) (lf 68727329169461) (lf 68727329169461)) (node (lf 3277173) (lf 1107983372787761202) (lf 3277173) (lf 3277173)))) (node (node (node (lf 918820095555379332) (lf 837765192095219747) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424633258007) (lf 8043537107742221467678) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 9298239994716249522262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153061708849987774) (lf 7231871356900223533078) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 972878685320454294) (lf 7379454313390888255504) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 9371765736944066543656) (lf 4094124061) (lf 4094124061)) (node (lf 122060489244826) (lf 738678859909857306) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522847) (lf 891797395863027738) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 9297915701458217795608) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 7896134300734210031662) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2900002) (lf 945853789087875122) (lf 2900002) (lf 2900002)) (node (lf 3490125) (lf 9002812839971183280166) (lf 3490125) (lf 3490125))) (node (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 120960037978252) (lf 8043708259921224646714) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528440148023) (lf 7748326142271943819276) (lf 66528440148023) (lf 66528440148023)) (node (lf 3309947) (lf 9076743949046417866822) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 106501) (lf 837748699420712976) (lf 106501) (lf 106501)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 9371873840927309676616) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 7305712370893166362636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96767761850508) (lf 981894675969933347) (lf 96767761850508) (lf 96767761850508)) (node (lf 135802505322647) (lf 7822320294045380313118) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 725162012774154252) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 9076843001849941131286) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799962124) (lf 9371864802941729341456) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341791) (lf 7896161319033439420456) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 88521021800474) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 747687705479266340) (lf 3457327) (lf 3457327))) (node (node (lf 100617059377319) (lf 7379508360984463310872) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570236615) (lf 9298086853637220974644) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129722466349) (lf 1157540566243360838) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162467) (lf 1098969576329019430) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1677860869) (lf 918820090991108124) (lf 1677860869) (lf 1677860869)) (node (lf 12215287987) (lf 9297996768450533867548) (lf 12215287987) (lf 12215287987)) (node (lf 185823237144659) (lf 9150666036628746534988) (lf 185823237144659) (lf 185823237144659)) (node (lf 2072701) (lf 891789700221157388) (lf 2072701) (lf 2072701))) (node (node (lf 116560313417860) (lf 1144031961552699427) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825541145) (lf 9298239963929923944478) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 141296640294924) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 9076536759274302636058) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915351) (lf 6346391613663047041048) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 9150503889449974857772) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1157559255659610148) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 9002893903664964468772) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 7527172385566955733016) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 9298077847537477845046) (lf 128107668906181) (lf 128107668906181)) (node (lf 111225898279995991998988336) (lf 141302814310504) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244399) (lf 945853785531105330) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217707533) (lf 927833887449874467) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 9372026939125384740892) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 9298239990318203011150) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243729007) (lf 693636814174634006) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118209782161559) (lf 6198808649475800924176) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751533025091634) (lf 7822230227550390878248) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255135827) (lf 1044923634303172630) (lf 8255135827) (lf 8255135827)) (node (lf 3244315) (lf 801725403449671706) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 6420223625954293252120) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 9150404811357684154414) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 91266847391777) (lf 2105567) (lf 2105567)) (node (lf 3260743) (lf 90167336337444) (lf 3260743) (lf 3260743))) (node (node (lf 12483674284) (lf 9298086838244058185752) (lf 12483674284) (lf 12483674284)) (node (lf 6241755205) (lf 9372062982216054931510) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028053) (lf 141303619731572) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309943) (lf 7748524331441874059332) (lf 3309943) (lf 3309943)))) (node (node (node (lf 7527046286980976582788) (lf 981880382318559267) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93694038668630720082395158) (lf 8043555122140730982430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641470487) (lf 9150666044325327929434) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056895) (lf 9002758787979561713686) (lf 1056895) (lf 1056895))) (node (node (lf 50031738724379) (lf 7379481334988652527632) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 7896044225443127574568) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 801729254693158938) (lf 8389369947) (lf 8389369947)) (node (lf 3326245) (lf 8560235090792355086362) (lf 3326245) (lf 3326245))) (node (node (lf 10773132750418740527108) (lf 7600833261072361553944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 8043744282121173909550) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 141299190431794) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277139) (lf 7748515307749944885286) (lf 3277139) (lf 3277139))) (node (node (lf 11879702695) (lf 7526983236581629083676) (lf 11879702695) (lf 11879702695)) (node (lf 647239) (lf 8043735281518988918842) (lf 647239) (lf 647239)) (node (lf 1684415537855774774) (lf 6567779557548658819084) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3441021) (lf 108859034009670) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 4630618117) (lf 981863889644052496) (lf 4630618117) (lf 4630618117)) (node (lf 11879653521) (lf 7379472334386467536924) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9298239987019668127816) (lf 16174948559) (lf 16174948559)) (node (lf 136905641238745) (lf 801717707673583628) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990681) (lf 1080976068271767587) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651925142) (lf 9298059819944828796958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1157509776025010188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 1107967979624972310) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958028) (lf 9372026932528314974224) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341879) (lf 9150566937645734903848) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 801730904430362660) (lf 8523604059) (lf 8523604059)) (node (lf 3277107) (lf 7231925407792333471780) (lf 3277107) (lf 3277107))) (node (node (lf 819750800968704134) (lf 7379517368183718068248) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 9371927873127721943092) (lf 1646665) (lf 1646665)) (node (lf 1639371844329504812) (lf 141300532625478) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3309923) (lf 91267653287974) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4899282949) (lf 783713199668355102) (lf 4899282949) (lf 4899282949)) (node (lf 64324987412517) (lf 9150485866255372320796) (lf 64324987412517) (lf 64324987412517)) (node (lf 119861130461395) (lf 9372062994310682837068) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329366109) (lf 1098955282677858316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47830836387863) (lf 1144034160575987747) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 7600833269868454576168) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 1157560353560641548) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 7305658335394219212826) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 6862900447727854010392) (lf 4228112407) (lf 4228112407)) (node (lf 516153) (lf 9371873825534146887724) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 90170759004196) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 891802893421166628) (lf 3473729) (lf 3473729))) (node (node (lf 128104984289445) (lf 8043681219631762702360) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296258756) (lf 9150512902146787754038) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663492272) (lf 127554154348648) (lf 140753663492272) (lf 140753663492272)) (node (lf 3375473) (lf 1044932977333436466) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9887797121270329483268) (lf 1134999473395925027) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16443154597) (lf 6641584558137745408030) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 8855419056655101018196) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975227999) (lf 7305649325995941199894) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 819742003801809030) (lf 7600761199080276983824) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819325107) (lf 9371756729744811786280) (lf 12819325107) (lf 12819325107)) (node (lf 104576584825608357357961242) (lf 88520753266710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 7748515301152875118618) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 7379454317788934766616) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 7822320302841473335342) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 1107976778603741222) (lf 2105565) (lf 2105565)) (node (lf 3195211) (lf 1098968477220110372) (lf 3195211) (lf 3195211))) (node (node (lf 11068532865974057410596) (lf 9150548914451132366872) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928551661581) (lf 8043681238323460374586) (lf 59928551661581) (lf 59928551661581)) (node (lf 138555110105300) (lf 6567716507153875517452) (lf 138555110105300) (lf 138555110105300)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5301985311) (lf 918833285130780707) (lf 5301985311) (lf 5301985311)) (node (lf 101717107957911) (lf 8043591150937750011934) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 9372063002007264231514) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105599) (lf 801723204426416150) (lf 2105599) (lf 2105599))) (node (node (lf 1270064576834273307) (lf 7379517363785671557136) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107381) (lf 7600959370658021179432) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1157533966220705818) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 1044919783328120858) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499013) (lf 6862972505321892069400) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163609419908) (lf 9371927869829187059758) (lf 112163609419908) (lf 112163609419908)) (node (lf 1621361843598065704) (lf 1157560356110778418) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424597) (lf 9076680881059448520742) (lf 3424597) (lf 3424597))) (node (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 122059751022790) (lf 9298122885732774887482) (lf 122059751022790) (lf 122059751022790)) (node (lf 140204310192311) (lf 8560027917512914272268) (lf 140204310192311) (lf 140204310192311)) (node (lf 3359103) (lf 9076843034835289964626) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 13221601413) (lf 1143993478645309456) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 7379517370382741323804) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 8855365009061525962828) (lf 14027432081) (lf 14027432081)) (node (lf 9445854496202495295672) (lf 882782500161093644) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12147990661) (lf 963883575726948387) (lf 12147990661) (lf 12147990661)) (node (lf 1515577) (lf 8855364983772758523934) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 801729253753634828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 6567779565245240213530) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 5829873772398985314328) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 9372062974519473537064) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 882795695575695396) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 801730900873592868) (lf 3424565) (lf 3424565))) (node (node (lf 100067236438150) (lf 8043600154838469885976) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333745221) (lf 8043618185729653817398) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856700463) (lf 1157552661676752978) (lf 62129856700463) (lf 62129856700463)) (node (lf 3228009) (lf 882803390882021426) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4899282969) (lf 927828389891694622) (lf 4899282969) (lf 4899282969)) (node (lf 11363716799950966136868) (lf 9371873816738053865500) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 9150548944137946316878) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 6125012669280108625942) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047977422454807) (lf 1144052852273938467) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 7379481348182792060968) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1157509776696098838) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 9002758790178584969242) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031895) (lf 7822131139562495524888) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564861) (lf 9150566939844758159404) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 882796797234806822) (lf 761945) (lf 761945)) (node (lf 3178821) (lf 891802894360690724) (lf 3178821) (lf 3178821))) (node (node (lf 1044931881915957412) (lf 9371846792941266337816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 181425459019852) (lf 9371909859828724056118) (lf 181425459019852) (lf 181425459019852)) (node (lf 2007157) (lf 141303753916524) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 97863917731890) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 927836086473162787) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 7527028273677414498334) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368581) (lf 8855419057754612645974) (lf 14564368581) (lf 14564368581)) (node (lf 115457138711701987074490430) (lf 738672809643114518) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386419851398) (lf 7379409277394614468624) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855787295844221082) (lf 7896026211044618059816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 1157560354231730198) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 9002893898167406329882) (lf 3490077) (lf 3490077))) (node (node (lf 1319057) (lf 7895963151853741735960) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9150485876150976970798) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 882803394304573490) (lf 1777825) (lf 1777825)) (node (lf 3342667) (lf 7748434242956652068902) (lf 3342667) (lf 3342667))) (node (node (lf 12684992677) (lf 9372026936926361485336) (lf 12684992677) (lf 12684992677)) (node (lf 120960239378628) (lf 8043699252721969889338) (lf 120960239378628) (lf 120960239378628)) (node (lf 1135043461982617780) (lf 6125012663782550487052) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3195259) (lf 8560235114981610897478) (lf 3195259) (lf 3195259)))) (node (node (node (lf 148439304618014) (lf 981884780365135907) (lf 148439304618014) (lf 148439304618014)) (node (lf 105015642841255) (lf 9371765731446508404766) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 9372081032898448162936) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 882787997719232534) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 9371765723749927010320) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 9298059825442386935848) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 88521021685786) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 1098962979259252762) (lf 3375405) (lf 3375405))) (node (node (lf 98967322140804) (lf 7822203197156533583896) (lf 98967322140804) (lf 98967322140804)) (node (lf 1468220762757857351) (lf 9372080992216517935150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136904835670185) (lf 1157552660737228868) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 891803993067012134) (lf 3318163) (lf 3318163))) (node (node (lf 3288702993) (lf 6346436651858344083484) (lf 3288702993) (lf 3288702993)) (node (lf 122059751022790) (lf 9298140900131284402234) (lf 122059751022790) (lf 122059751022790)) (node (lf 136356019486902) (lf 6567788564747913576460) (lf 136356019486902) (lf 136356019486902)) (node (lf 3539327) (lf 127551536988264) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 1106053) (lf 783705503086960656) (lf 1106053) (lf 1106053)) (node (lf 11879702701) (lf 7379454319987958022172) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9371864833728054919240) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950943320) (lf 9002758782482003574796) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 663569) (lf 981886979388424227) (lf 663569) (lf 663569)) (node (lf 135801968418967) (lf 9371783745845017919518) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976631447) (lf 141303619682337) (lf 122609976631447) (lf 122609976631447)) (node (lf 3252619) (lf 945838392502534166) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954395) (lf 7896107262643771342864) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564735) (lf 8855364989270316662824) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1157559254988521498) (lf 16980353237) (lf 16980353237)) (node (lf 3359023) (lf 7748380198661611896868) (lf 3359023) (lf 3359023))) (node (node (lf 1324083581899038754) (lf 9297942723055982067736) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 113812943986823) (lf 7896107282434980642868) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621220008) (lf 1157560357318737988) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490145) (lf 9002956955159259398182) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 981868287690563608) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 8043618171436002656284) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 8855419052257054507084) (lf 1728595) (lf 1728595)) (node (lf 1702429936701104218) (lf 8560181039900245147660) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 116558702772356) (lf 981902372551442467) (lf 116558702772356) (lf 116558702772356)) (node (lf 3825639465) (lf 9150566932148176764958) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 1157540562351046668) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 738675008532152346) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 7600761203478323494936) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 1157552658589745188) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 7305793448880598712356) (lf 3359035) (lf 3359035))) (node (node (lf 7046766629) (lf 7600896311467144855576) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 1157560358258262098) (lf 1974385) (lf 1974385)) (node (lf 3309933) (lf 891810590002561074) (lf 3309933) (lf 3309933)))) (node (node (node (lf 42332338626565) (lf 1144001175226703902) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170917) (lf 9298140883638609985564) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 9298140911126400680014) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140754468700348) (lf 693636813235109910) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 118208171548823) (lf 7600743184681767469072) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 6715425583125804515368) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 891801246972297238) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 7748434236359582302234) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 9372080991117006307372) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1157552658723962918) (lf 1827037) (lf 1827037)) (node (lf 3162439) (lf 9076743930354720194596) (lf 3162439) (lf 3162439))) (node (node (lf 1433773) (lf 8043708241229526974488) (lf 1433773) (lf 1433773)) (node (lf 1679437) (lf 9298239977124063477814) (lf 1679437) (lf 1679437)) (node (lf 1675407239156768852) (lf 10805526638) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3211639) (lf 97864723054642) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918828891648401540) (lf 918829986595848227) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 9150341752166807830558) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 140754602934462) (lf 8560036930209727168534) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1269787) (lf 7895963147455695224848) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 7379535391378320605224) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 738675009941438490) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 891797395997245466) (lf 3178789) (lf 3178789))) (node (node (lf 29140078370853) (lf 9371702677753190219800) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299652) (lf 8043708253324154880046) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1908841) (lf 1157540564901183538) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 9076599816266155704358) (lf 3162451) (lf 3162451))) (node (node (lf 4228243495) (lf 6641539521041959993372) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 8855364999165921312826) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826975031351) (lf 693631315676971020) (lf 69826975031351) (lf 69826975031351)) (node (lf 3375485) (lf 945864781586907206) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 303109) (lf 918813493921341456) (lf 303109) (lf 303109)) (node (lf 11879686313) (lf 9150341751067296202780) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9150539933640156676168) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554793) (lf 8560090967907697573900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936845490254913676) (lf 1135017065582231587) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135801968320663) (lf 7896107270340352737310) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1157507577001721868) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 1098960780235997206) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 8043708236831480463376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341883) (lf 8043744278822639026216) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 141297579933722) (lf 16980353181) (lf 16980353181)) (node (lf 3162419) (lf 9002758795676143108132) (lf 3162419) (lf 3162419))) (node (node (lf 96218610196615) (lf 7600869289869380583448) (lf 96218610196615) (lf 96218610196615)) (node (lf 113263121064070) (lf 8855419039062914973748) (lf 113263121064070) (lf 113263121064070)) (node (lf 68726792233005) (lf 1157552660871446598) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195235) (lf 91267653271590) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2751602693) (lf 981870486713819164) (lf 2751602693) (lf 2751602693)) (node (lf 12483723443) (lf 9371783744745506291740) (lf 12483723443) (lf 12483723443)) (node (lf 185823505580115) (lf 9298239989218691383372) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727732084845) (lf 945832894810177548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954862087519273092) (lf 1080983764853276707) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120639529) (lf 9372026940224896368670) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 141296640311308) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 738675009471676442) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 6420178589958019465240) (lf 4228112411) (lf 4228112411)) (node (lf 17114325151) (lf 9371864818334892130348) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1107975679092113444) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 9076680879959936892964) (lf 3375425) (lf 3375425))) (node (node (lf 128104447402149) (lf 7600959361861928157208) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9371864823832450269238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111225898279995991730552880) (lf 141302814326888) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260783) (lf 945853785665323058) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42333143932933) (lf 963862685005709347) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368595) (lf 9372026966613175435342) (lf 14564368595) (lf 14564368595)) (node (lf 69827243728991) (lf 6125057705276382412822) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100615985488007) (lf 6715317483540607893520) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558541550665754) (lf 7896017203845363302440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586587) (lf 1157552657650221078) (lf 6107586587) (lf 6107586587)) (node (lf 3277083) (lf 9002812833374113513498) (lf 3277083) (lf 3277083))) (node (node (lf 270367) (lf 6641584554839210524696) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9371783754641110941742) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 91270270533670) (lf 1826977) (lf 1826977)) (node (lf 3293511) (lf 1107975676206350372) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 9371873814539030609944) (lf 1417261) (lf 1417261)) (node (lf 7315497029) (lf 9372080996614564446262) (lf 7315497029) (lf 7315497029)) (node (lf 139104933028021) (lf 135250735743094) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 891820485607211076) (lf 3375481) (lf 3375481)))) (node (node (node (lf 3154370577) (lf 1080959575597105187) (lf 3154370577) (lf 3154370577)) (node (lf 93696104730989123407855654) (lf 7379481342685233922078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056893) (lf 9076545764274534137878) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 7600842263873569800208) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 8043618178033072422952) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 882794047985975322) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 945840591391571994) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 7895981166252251250712) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 9150548926545760272430) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 97863917256737) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293523) (lf 882796793678037030) (lf 3293523) (lf 3293523))) (node (node (lf 12819226791) (lf 7822131141761518780444) (lf 12819226791) (lf 12819226791)) (node (lf 909391) (lf 8855392020763685584954) (lf 909391) (lf 909391)) (node (lf 140204444672215) (lf 7231862344203410636812) (lf 140204444672215) (lf 140204444672215)) (node (lf 3473789) (lf 108859839316038) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 4630814725) (lf 1080943082922598416) (lf 4630814725) (lf 4630814725)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9372026963314640552008) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360920) (lf 7305793435686459179020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14295474329) (lf 1117004865827602467) (lf 14295474329) (lf 14295474329)) (node (lf 9076626847213796245654) (lf 8043699237328807100446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 738678858970333196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 82471560265750) (lf 3449251) (lf 3449251))) (node (node (lf 10537361549) (lf 9298275985030361579536) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 801730902282879012) (lf 6376087583) (lf 6376087583)) (node (lf 3309875) (lf 7305712384087305895972) (lf 3309875) (lf 3309875))) (node (node (lf 100067236446375) (lf 7600878297068635340824) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259987013) (lf 9372026952319524274228) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441399271468) (lf 1157559257941311558) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342691) (lf 1098969576731738150) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751668241) (lf 810734797835231262) (lf 2751668241) (lf 2751668241)) (node (lf 11363464596172608782372) (lf 9371846795140289593372) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14363033811) (lf 9372081008709192351820) (lf 14363033811) (lf 14363033811)) (node (lf 68727329366077) (lf 76974002110476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 47832447000599) (lf 1135039055815114787) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 8855211866882985787432) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 88520082276364) (lf 16711885015) (lf 16711885015)) (node (lf 3162391) (lf 7748380193164053757978) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 7379409281792660979736) (lf 6375596055) (lf 6375596055)) (node (lf 499769) (lf 8043735273822407524396) (lf 499769) (lf 499769)) (node (lf 778333) (lf 90168611520548) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 891802893555384356) (lf 3506497) (lf 3506497))) (node (node (lf 128105521160357) (lf 8855337958876459368472) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874766045382) (lf 9371873831031705026614) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140753663295664) (lf 141302814425192) (lf 140753663295664) (lf 140753663295664)) (node (lf 3408241) (lf 9003056040948131495986) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9887797121271134789636) (lf 783720896249823267) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 6715371534432717832222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 9298140914424935563348) (lf 14295916741) (lf 14295916741)) (node (lf 115457138711704186634747966) (lf 7748371183765775745046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 963857191877664902) (lf 8043483056850111528976) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276699) (lf 7379517376979811090472) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 141297311399958) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 8560172040397571784730) (lf 3391773) (lf 3391773))) (node (node (lf 1319071) (lf 7527028270378879615000) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 7896107279136445759534) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 1157560355305472038) (lf 1810593) (lf 1810593)) (node (lf 3244363) (lf 1107975676474867748) (lf 3244363) (lf 3244363))) (node (node (lf 90673421238059478307602444) (lf 9371909843336049639448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 8855337977568157040698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138555110105268) (lf 7231799293808627335180) (lf 138555110105268) (lf 138555110105268)) (node (lf 3506553) (lf 891820486546735172) (lf 3506553) (lf 3506553)))) (node (node (node (lf 148437157003280) (lf 981883680853491747) (lf 148437157003280) (lf 148437157003280)) (node (lf 135802102669491) (lf 7896026205547059920926) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907479) (lf 9298276037806919712880) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105597) (lf 801723205231722518) (lf 2105597) (lf 2105597))) (node (node (lf 1270064576834289691) (lf 7527091316375616405520) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107373) (lf 7822320299542938452008) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 945844442769276954) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 9003056027753991962650) (lf 3309863) (lf 3309863))) (node (node (lf 810742502202318980) (lf 7379481339386699038744) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561655931012) (lf 9150666020136072118318) (lf 116561655931012) (lf 116561655931012)) (node (lf 136905372803273) (lf 141299190546482) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539285) (lf 882796794617561126) (lf 3539285) (lf 3539285))) (node (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 122059751022790) (lf 9371909862027747311674) (lf 122059751022790) (lf 122059751022790)) (node (lf 139654621749462) (lf 9002749775282748817420) (lf 139654621749462) (lf 139654621749462)) (node (lf 3383707) (lf 115456103776338) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1351813) (lf 783709901133471768) (lf 1351813) (lf 1351813)) (node (lf 11289668611578937106466) (lf 7527091322972686172188) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948553) (lf 8043735291414593568844) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 9002893890470824935436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14295474309) (lf 981897974504865827) (lf 14295474309) (lf 14295474309)) (node (lf 3825655861) (lf 9371873817837565493278) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 882794047046451212) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 7231862351899992031258) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 6198808653873847435288) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 1157532867380150308) (lf 6375989279) (lf 6375989279)) (node (lf 3359031) (lf 801730901007810596) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 9297996782744185028662) (lf 7047028805) (lf 7047028805)) (node (lf 69826438094895) (lf 141301337915474) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342697) (lf 9076680887656518287410) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188972293469110276) (lf 963857187447529502) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 101716973740197) (lf 8043735265026314502172) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610195) (lf 9298122896727891165262) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792886373586534460) (lf 6567734527049943171094) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1252047979033067543) (lf 5756068777307456864272) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 7600842277067709333544) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 738678859641421846) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 9076545766473557393434) (lf 3293463) (lf 3293463))) (node (node (lf 122606218076311) (lf 7895918115857467949080) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564857) (lf 9298140892434703007788) (lf 1564857) (lf 1564857)) (node (lf 1056861) (lf 891803996489564198) (lf 1056861) (lf 1056861)) (node (lf 3195205) (lf 8560235096289913225252) (lf 3195205) (lf 3195205))) (node (node (lf 1044936279962468516) (lf 7600977376260437671960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 181425459019852) (lf 8855419040162426601526) (lf 181425459019852) (lf 181425459019852)) (node (lf 68727597867093) (lf 10805526636) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506545) (lf 1107983372787744818) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112711552835717) (lf 981879282806915107) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680279) (lf 7600815249972386922526) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206597) (lf 9150566962934502342742) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310257855) (lf 9002749780780306956310) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1253401) (lf 7600770206279531741200) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8043600163634562908200) (lf 1548349) (lf 1548349)) (node (lf 999920078253867162) (lf 88520753365014) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359007) (lf 9076680874462378754074) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 8043537104443686584344) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7600977388355065577518) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1157532868319674418) (lf 2105553) (lf 2105553)) (node (lf 3375437) (lf 8560090982201348735014) (lf 3375437) (lf 3375437))) (node (node (lf 11611185293) (lf 9372062965723380514840) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 9298077849736501100602) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023543) (lf 6567734521552385032204) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 945864780647383110) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187857) (lf 1135007169977434147) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 141300398063649) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 9002893895968383074326) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 7379535378184181071888) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 9371846801737359360040) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 141297579819034) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 1098962979661971482) (lf 3391789) (lf 3391789))) (node (node (lf 98967590576260) (lf 7895990173451506008088) (lf 98967590576260) (lf 98967590576260)) (node (lf 179225630408775) (lf 7379517383576880857140) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355549880520) (lf 141300398391364) (lf 136355549880520) (lf 136355549880520)) (node (lf 3375457) (lf 9002902911963730853926) (lf 3375457) (lf 3375457))) (node (node (lf 7583703085) (lf 6420223628153316507676) (lf 7583703085) (lf 7583703085)) (node (lf 14899863750) (lf 9371927876426256826426) (lf 14899863750) (lf 14899863750)) (node (lf 1144050661371592886) (lf 7231871351402665394188) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 702640709056036880) (lf 1108013059870212200) (lf 702640709056036880) (lf 702640709056036880)))))) (node (node (node (node (node (lf 1097860) (lf 810727101253836816) (lf 1097860) (lf 1097860)) (node (lf 11879702697) (lf 7600815248872875294748) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 8855365006862502707272) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 747674512145039372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5436219409) (lf 1080966172666970147) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 7527172388865490616350) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 17247977505) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 9002956946363166375958) (lf 3260675) (lf 3260675))) (node (node (lf 119859250970779) (lf 9150485859658302554128) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341815) (lf 9150512894450206359592) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1107974029354909722) (lf 14832803997) (lf 14832803997)) (node (lf 3408175) (lf 8560036937906308562980) (lf 3408175) (lf 3408175))) (node (node (lf 1324087979945549858) (lf 9371729699350954491928) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118210990497927) (lf 8043681235024925491252) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 107762945048644) (lf 68727060930637) (lf 68727060930637)) (node (lf 3514795) (lf 945847189400862758) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 711654505380560924) (lf 13356032135) (lf 13356032135)) (node (lf 102266796671155) (lf 8855274910680699322396) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 9298140910026889052236) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702428837122097210) (lf 891789699281633292) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 116560313417880) (lf 1080981565829988387) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825639449) (lf 9298140884738121613342) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 1044923633632083980) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 738675008666370074) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 8043483061248158040088) (lf 2080595991) (lf 2080595991)) (node (lf 17114325175) (lf 9150485875051465343020) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 141298250907684) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 7748515306650433257508) (lf 3391803) (lf 3391803))) (node (node (lf 89464347826477860678582308) (lf 7896044216647034552344) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 115459526443090) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162479) (lf 891810590136778802) (lf 3162479) (lf 3162479)))) (node (node (node (lf 24740957921293) (lf 837761893560287267) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573477) (lf 9371927859933582409756) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 9371927887421373104206) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153060609204125884) (lf 693636813369327638) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 100615582834823) (lf 8043465042451602014224) (lf 100615582834823) (lf 100615582834823)) (node (lf 67623924949019) (lf 7379508369780556333096) (lf 67623924949019) (lf 67623924949019)) (node (lf 8255152219) (lf 1157533965952270358) (lf 8255152219) (lf 8255152219)) (node (lf 3490073) (lf 8560090975604278968346) (lf 3490073) (lf 3490073))) (node (node (lf 999903581619609754) (lf 9371657641756916432920) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548465) (lf 7379508373079091216430) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 91270270517286) (lf 1827033) (lf 1827033)) (node (lf 3211591) (lf 945846089889234980) (lf 3211591) (lf 3211591))) (node (node (lf 1532077) (lf 8855364980474223640600) (lf 1532077) (lf 1532077)) (node (lf 5436448837) (lf 9372026953419035902006) (lf 5436448837) (lf 5436448837)) (node (lf 1675407239156768820) (lf 17247977582) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3252619) (lf 1098976173801504818) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828892453732493) (lf 927837185984806947) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161687) (lf 6862963501421172195358) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106587159) (lf 9298276023513268551766) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061708849987774) (lf 747680008763654166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 32437673631771) (lf 8043537100045640073232) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 7600896320263237877800) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1157515274522755098) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 9002902905366661087258) (lf 3195173) (lf 3195173))) (node (node (lf 10773096719422698307588) (lf 6420241640352802766872) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1459212463588810756) (lf 9150512897748741242926) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66528037642313) (lf 1157552659529269298) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195219) (lf 801732001324744742) (lf 3195219) (lf 3195219))) (node (node (lf 7449468967) (lf 6715326497336932417564) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 9076491715581447454732) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3391869) (lf 1044943972583931974) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 565253) (lf 927820693310300176) (lf 565253) (lf 565253)) (node (lf 11879686289) (lf 9297915703657241051164) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9150548940839411433544) (lf 14027448525) (lf 14027448525)) (node (lf 136905775456473) (lf 801717706734059532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114361021759633) (lf 927853678659469347) (lf 114361021759633) (lf 114361021759633)) (node (lf 7010591510958326464662) (lf 8043681222930297585694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 725164211797442572) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 1107967979624955926) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020239958042) (lf 9371873810140984098832) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 747687708901818404) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 9076545771971115532324) (lf 3195187) (lf 3195187))) (node (node (lf 100616656707719) (lf 7896017195049270280216) (lf 100616656707719) (lf 100616656707719)) (node (lf 117661167575174) (lf 9150566944242804670516) (lf 117661167575174) (lf 117661167575174)) (node (lf 1639378441600868428) (lf 108862456561734) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3228003) (lf 1098969576329035814) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4899086341) (lf 1134992876326117404) (lf 4899086341) (lf 4899086341)) (node (lf 12483739827) (lf 7896107269240841109532) (lf 12483739827) (lf 12483739827)) (node (lf 185823505596499) (lf 9372026965513663807564) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727732019293) (lf 9002956940865608237068) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 1117012562409111587) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9372080983420424912926) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1157559254048997388) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 6567788572444494970906) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 6641539518842936737816) (lf 6375596059) (lf 6375596059)) (node (lf 9371806279240076607646) (lf 7896134299634698403884) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 1157560355171254308) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 882795695105933348) (lf 3408193) (lf 3408193))) (node (node (lf 128104984289447) (lf 7822320290746845429784) (lf 128104984289447) (lf 128104984289447)) (node (lf 972891882211819716) (lf 7896134305132256542774) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 111225898279994892218925104) (lf 1157559260223012968) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3285391) (lf 9002956961756329164850) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 981877083783626787) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443187381) (lf 6346436652957855711262) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 9372062995410194464846) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243728959) (lf 6567779563046216957974) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 118209782210711) (lf 6862891436130552741904) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107379) (lf 8043591156435308150824) (lf 12685107379) (lf 12685107379)) (node (lf 67626072694811) (lf 88520753250326) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293467) (lf 801725404254978074) (lf 3293467) (lf 3293467))) (node (node (lf 270365) (lf 6715371531134182948888) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 7527172397661583638574) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 141298385141798) (lf 1810649) (lf 1810649)) (node (lf 3342663) (lf 1107975676206366756) (lf 3342663) (lf 3342663))) (node (node (lf 59926403915789) (lf 7896161310237346398232) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 7822320309438543102010) (lf 5167947789) (lf 5167947789)) (node (lf 136905641074869) (lf 141303753949302) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408249) (lf 891820485741428804) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5301854225) (lf 1135002771930857507) (lf 5301854225) (lf 5301854225)) (node (lf 93696104703966975552176150) (lf 8043564129339985739806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 9372026973210245202010) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056889) (lf 747680009703178262) (lf 1056889) (lf 1056889))) (node (node (lf 1270046982769180699) (lf 8043564121643404345360) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 8855274917277769089064) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1157532866709061658) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 945840591525789722) (lf 3211559) (lf 3211559))) (node (node (lf 95119098552453) (lf 6641611576436974796824) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924391109) (lf 9371909855430677545006) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621361844068098120) (lf 97867340300338) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342675) (lf 882796793812254758) (lf 3342675) (lf 3342675))) (node (node (lf 104465417232550) (lf 7895918118056491204636) (lf 104465417232550) (lf 104465417232550)) (node (lf 7449731143) (lf 8043744288718243676218) (lf 7449731143) (lf 7449731143)) (node (lf 140204444672183) (lf 7305649320498383061004) (lf 140204444672183) (lf 140204444672183)) (node (lf 3506557) (lf 108859839332422) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1155205) (lf 1116971880478433296) (lf 1155205) (lf 1155205)) (node (lf 16174686353) (lf 7379481341585722294300) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9372062992111659581512) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302812229816) (lf 7748515293456293724172) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147957893) (lf 1135019264605519907) (lf 12147957893) (lf 12147957893)) (node (lf 9076653869361651826838) (lf 9371864810638310735902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1157515273583230988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 1098960780638715926) (lf 3482023) (lf 3482023))) (node (node (lf 12684861595) (lf 9372062961325334003728) (lf 12684861595) (lf 12684861595)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1157522971775352868) (lf 8523604055) (lf 8523604055)) (node (lf 3326259) (lf 7748434241857140441124) (lf 3326259) (lf 3326259))) (node (node (lf 95668787273862) (lf 7822239225953552613400) (lf 95668787273862) (lf 95668787273862)) (node (lf 4899528773) (lf 9372080995515052818484) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574799) (lf 1157560357452955718) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178857) (lf 7305793456577180106802) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4899151889) (lf 837756396002107422) (lf 4899151889) (lf 4899151889)) (node (lf 11363716799950966136882) (lf 8043699236229295472668) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14631469267) (lf 8043744299713359953998) (lf 14631469267) (lf 14631469267)) (node (lf 68727329235005) (lf 1107962482335334412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 47832447049751) (lf 1144046255204073507) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 6641611585233067819048) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 141296640409612) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 747682207786909722) (lf 3211543) (lf 3211543))) (node (node (lf 52231030431767) (lf 7526983234382605828120) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056829) (lf 8043744281021662281772) (lf 1056829) (lf 1056829)) (node (lf 778329) (lf 141298251022372) (lf 778329) (lf 778329)) (node (lf 3522881) (lf 9002902910864219226148) (lf 3522881) (lf 3522881))) (node (node (lf 828759099802173604) (lf 9150485864056349065240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1044953874766045380) (lf 9371900852629469298742) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1153054011328954544) (lf 17247879276) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3441009) (lf 9076843017243103920178) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95118293082253) (lf 837764092583575587) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 9372026969911710318676) (lf 16443416787) (lf 16443416787)) (node (lf 115457138711704186634616894) (lf 8560027923010472411158) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963870386419859607) (lf 6198817656675055681552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325083) (lf 7600878305864728363048) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 1157559254720086038) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 882790196608270362) (lf 3440925) (lf 3440925))) (node (node (lf 1319069) (lf 7600815246673852039192) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 8043681231726390607918) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 91270270631974) (lf 1777873) (lf 1777873)) (node (lf 3260747) (lf 7231925408891845099558) (lf 3260747) (lf 3260747))) (node (node (lf 11879686309) (lf 8855419023669752184856) (lf 11879686309) (lf 11879686309)) (node (lf 114912724033677) (lf 9150485882748046737466) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355885252788) (lf 7748308127873434304524) (lf 136355885252788) (lf 136355885252788)) (node (lf 3539321) (lf 945863681135755332) (lf 3539321) (lf 3539321)))) (node (node (node (lf 148439304486928) (lf 918834384642424867) (lf 148439304486928) (lf 148439304486928)) (node (lf 101717107859607) (lf 8043600158137004769310) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9372063014101892137072) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 7748515298953851863062) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 7896026197850478526480) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 8043681228427855724584) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1157540563290570778) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 1044919784133427226) (lf 3326247) (lf 3326247))) (node (node (lf 98967590600869) (lf 7527055291976643887128) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924366468) (lf 9298239972726016966702) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803241) (lf 891820489163980868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359063) (lf 7748524314949199642662) (lf 3359063) (lf 3359063))) (node (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 13960339654) (lf 8855419042361449857082) (lf 13960339654) (lf 13960339654)) (node (lf 139654621749430) (lf 9076536751577721241612) (lf 139654621749430) (lf 139654621749430)) (node (lf 3408255) (lf 1108000964973805650) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1613957) (lf 837753097467224088) (lf 1613957) (lf 1613957)) (node (lf 1378131176279400482) (lf 8043600157037493141532) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027399313) (lf 9371900864724097204300) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 9076680866765797359628) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14295670941) (lf 1080977167783411747) (lf 14295670941) (lf 14295670941)) (node (lf 3825655849) (lf 8043735266125826129950) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 1157532865769537548) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 7305649328194964455450) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 6420169582758764707864) (lf 12684861581) (lf 12684861581)) (node (lf 12819325087) (lf 9371765739143089799212) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 891802896977936420) (lf 8523603999) (lf 8523603999)) (node (lf 3408183) (lf 9002812838871671652388) (lf 3408183) (lf 3408183))) (node (node (lf 2751782949) (lf 9297978751853001097240) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 7822320307239519846454) (lf 7047094345) (lf 7047094345)) (node (lf 1648386740367253582) (lf 115459526344786) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3178861) (lf 882803391687327794) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188989886728896516) (lf 981871586225446942) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12416622771) (lf 8855401011470265925660) (lf 12416622771) (lf 12416622771)) (node (lf 64327672045651) (lf 9371909873022863589454) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754468896988) (lf 7231817313704694988822) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1252047979033116695) (lf 5829855753602429288464) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 7895990182247599030312) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 747686058896179222) (lf 16711885001) (lf 16711885001)) (node (lf 3326231) (lf 747682208726433818) (lf 3326231) (lf 3326231))) (node (node (lf 122608365592731) (lf 8043492068447412797464) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564849) (lf 9150666019036560490540) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1157533967026012198) (lf 1056857) (lf 1056857)) (node (lf 3227973) (lf 945846088949710884) (lf 3227973) (lf 3227973))) (node (node (lf 1044936280432255142) (lf 9371864807339775852568) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 22146564172) (lf 9150566945342316298294) (lf 22146564172) (lf 22146564172)) (node (lf 68727597867061) (lf 17247977580) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539313) (lf 97864723038258) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112711552966797) (lf 1080958476085461027) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 7822176178857304195102) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 9298140915524447191126) (lf 14832804037) (lf 14832804037)) (node (lf 140754603131102) (lf 9076536757075279380502) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 10330573028833030774806) (lf 7895918111459421437968) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124085) (lf 8855256902879259574312) (lf 4094124085) (lf 4094124085)) (node (lf 122060556427418) (lf 141297311498262) (lf 122060556427418) (lf 122060556427418)) (node (lf 3408159) (lf 882790197547794458) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 8855193843688383250456) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 8043699246124900122670) (lf 46734412128261) (lf 46734412128261)) (node (lf 1712289) (lf 891810593559330866) (lf 1712289) (lf 1712289)) (node (lf 3391821) (lf 801732000385220646) (lf 3391821) (lf 3391821))) (node (node (lf 12684992653) (lf 9372080980121890029592) (lf 12684992653) (lf 12684992653)) (node (lf 114362968211596) (lf 9371864826031473524794) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511255) (lf 7231817308207136849932) (lf 69827109511255) (lf 69827109511255)) (node (lf 3244411) (lf 945864780781600838) (lf 3244411) (lf 3244411)))) (node (node (node (lf 139277) (lf 1144014369366392867) (lf 139277) (lf 139277)) (node (lf 135802505322675) (lf 8043618172535514284062) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415303) (lf 141301337702433) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 9076680872263355498518) (lf 3195139) (lf 3195139))) (node (node (lf 102265185861787) (lf 8043618164838932889616) (lf 102265185861787) (lf 102265185861787)) (node (lf 12684992669) (lf 9371864816135868874792) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 88521021702170) (lf 16980353243) (lf 16980353243)) (node (lf 3440941) (lf 6567788577942053109796) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 8043564126041450856472) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 9371765743541136310324) (lf 179226167279687) (lf 179226167279687)) (node (lf 136355549880488) (lf 107762944950340) (lf 136355549880488) (lf 136355549880488)) (node (lf 3408225) (lf 891803993872318502) (lf 3408225) (lf 3408225))) (node (node (lf 3288670225) (lf 6641584557038233780252) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9150666026733141884986) (lf 1712209) (lf 1712209)) (node (lf 139654554370230) (lf 7305658327697637818380) (lf 139654554370230) (lf 139654554370230)) (node (lf 711647908310794256) (lf 8188182636) (lf 711647908310794256) (lf 711647908310794256)))))))
set_option maxRecDepth 524288 in
private def p30845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5041ac89290ab21aba858c15502b224a2857c027000d42ae12590a1835605ea84fca6d0f3e24b284dc109024e00ac03e800900c2018c0ec81df03ba0f14007800d2136095c05c86b70d021d4c1e084c5099a3cbc8608f46a13708bc11582d31a6634dc11f8358a05f12f43574e37848a028a3edc1a906b11e7e0ac84c101c51abe0ac80e28a7b055418f81408a731abc3ee875284b700a400341e5824e00ac016800b03ca096c29c853c8eef1d543b446898c4e1b3c32dc77b0fc514f60008e1103ce429a29cc001215514d6804875284b700b4015812704b614d403883c321721d4c1628681045e1adc12b80b88a6b000484d8257045e0b1485e446b85e2431a12dc4d104b50fc603d86f104cb1f1c358425b898a079409384cd001600b401583f102fe02bc0048e370eee38c20f2c02d0056049c1f881090106054c29a826503ce0794038879f08d6002c85c83c305c61d4c3ab86810d121adc3f080bb0172096c29e90c70d3a18943f9866b0a2e196a235c219005604240a9807d001214e41de83c500c5119e23584670a8514e600587530eae1a0434486b70d9a14e23cfc4c5099a1344016802b07e205fc057807d001a002403081dd1e8e3d543bbc00700521aee24384388a7303d405c82e3059614f423cc7f50e490fc6000826921690996016812700020fc4084807d001a002413283ed00c207747a54265805a0004132879f0cfa1aea132c26505e2049c006800b02a6020c016802b213642c4084807d001242ea132c26509da002c0a98083005a00ac093909b0a7a044c34e86d50eee1a4c39790af005a049c00083f10a7e14e4016802b024e426c134800108f2427c05d447987d6133423c46bb8dda0612132c02d024e000413283f180f61ac434286f10309099601681270002099417190bc84cb00b40938535000242f40058153010600b4015909b0a7a1a743f987770e4a096c13290c704d2086400082cb205e0fc41f781850dde1bcc34086890ece1f6c35d8625017619ac19c872f0d261b54089853b09e64282817d09b04ca09a400090cb0c4a40bc3ed50cb8cd6146c32d50bda17a03d2864c66b0cb514f6369872d0a79431e33684f90672044c39790c38fd21b52859c6710b5a0ce43dc87bb0e6542c617681d10dfa1c0434986970e5e1b6429ec53d215d14d6093802b005a020c00090b12166079c0f280710a6a42ae12f90b48a6b0424017802b005a054c03e853505e20024006807d2186018c1e283bf21561d42860c455086d42e607a86cd0d121d5c1e145358012003408490c32172000429a90b581721aec34486f3030d1ad63f487b48a6b002c13490af0e5a1cbc34e86930e4a1ddc3f986d5022614d429d84ed09e613dc27c865b21820df435a82cb01ea1b2485a86ca8d6b431c23c86b4a18f10b43128769218b1f1c3ef50c1a1561d12859c12721620424015802d00fa0034004909b04be42e485982f12182430e03081dd1e3543060168001030a002403e86ed0cfa1e7c85dd0bb00c542fe1d2838aa17b40bc36450bb878a165285ccd15216f077403050b3805a00ac093909b0106054c0058001215e1cbc34986d5022613b427b90b3030942d634086850d6e1da485080ba8d6b165405d879f0fb21ad2859c6ef0d021d4c1e050b1821201f400481cd00c142be12d8265067142b63ec879ea15719f43cf8594a153094c0be50a7a0d20612852c68121471e342b150a1885a11e284fc6bb0d121bcc0c2509d8e321c6c34986950e5e1b5c19c853d8a7a044a84dc001030202e437990998f5e1aea84bc6790cea19cc628859918952bc61aa834b0042006c0f04aef8cf219dc5788ae50ace2bba3a6c77b0e99410682083c28d071a0c001509580061a2e346868a8d231a4437b50938dee0e04848c6910e9d423e09380f500f61b24846c7dd0d5d422e1f59036a113057c33c86770afa15fc1c9819d06fa0614843c74d0ef61bd25e1c6790cee15ac2b68bc2a10b11b4841c381085e42063a387dd0ecd1d563e38754a0ff0da483ec73b0cfa19ee33d8002a0f707740be46eb8d221baa80ec003203a05aa83cc19d02f141de2ce85991761418e0af9062a0eb16fc2de822120e74194216476d8ef61db23c8c7910ac541c62b1842d0f231e44837c7af0ed541b600e817ca0d70e942be50698ac61bbc3ee878ca0cf10bc11190658eda1dec38a506383ce0622830c7dd0e1d417e0d08186a0bb370c1f48d96a08b158c8228222a0b7006c00350598cee19cc1a883430bea17dc245828ea0af0074055421d82be097c10e5053803a001a10ed0530439415610f90538e1e1a043778186a0a31e442b1504f8fb21b92826d0450ac51a9e3ec86a6a097007c22a80aaa093402c3aa50478cee19d422b85d2a08b1e44389c7af0e25410e1e0904180061d543e38682a07f17945bc503d8bca40ee2f18c4ea07319dc33a82470ba940de81683c2a06b1dec3ac5033879a0f02818d02d078140be34086ef030940b680a8754a0570f0c814c381204f405c3a950258ea2408e3ec873aa04319dc33984870be92dde33c86750b1616345bb501f8492175280ec6e50fb219ea80dc563070240663c690178fba1d1a80ac68520271e3c2b15011988e1664620500f891210e2806c58b0b1a31b2805c7c70f1d40263ee86eea00f057c0c4500582c20872801c161043d) (ReplayFast.packedGroup 6 0x3428785230a5e14a449f8947127a0c5c2cc911b01721adc34086c901de188c0e88659222a1bea88dc29d0bca446619c90c9222f1cb488ac7f50fe5444e2088561222312e4054510f801a19a433986750cee251c4a2894305d616fc154823b0e321a4c3978339061a0c4c07780b90d921f7435b510d8cd219cc33a8677128e25144a1831722130bac15490cd8b7e42720a0c00d0016003c0a98085010600b4015802f01ca049c0568a69015e05540a08143063e0c94194832d219a0c1419d85450a8e1524298891f0246434c86b866b21b624948859109129601c44ab510b92ea01c44d65109813e0cfc00490f3036e066c01383af06ee017c0e551078bc217944e95105899a3d1a879c16d0395436e16f829d04361f6e19c87db046943663f48718a1af261c03889cca1a725c403889949527001c12d8a87837e009c1da425b835a0e9412d492592de01c44c6491f923e01c44924a69815e0564357849d0a8e153c2ac84bd0982130c25b814314b22a345458a9113d219bc0498a710b820aa4302847509de13c45438a9306060d64091830500be29a4173909d8476295e19c87db8e321fa439744758cde11243b886930efe1f3c2a184750c0d18161068a6905ce08ec38d86950dfe0742056c12701ca02bc015802d0106054c005800d015a0a6c19e834521a2181449482b9056624bc49882e921b242f416d8219046a1c6c84e8695061e1bfc49681d10ec3070c4954605868a0cf414d82bb057e0ad486d8a5714aa294c16d82e9043208d438d909d0d2a0c3c37f8a5103a207960e18a4e815b02b40f28127015e00bc015802d010602140a9807d001e002c006800921a6181449490d7126a0424007800b001a00243ed90f31bda1d8405250f3a1e6042412280a509721d847048dfd058e06b449983b306360c74881c02703351f6e007800b001a440c3ed824305e6094449982c71bd51f6e87487daa207042479546cb8f8e1b2a875c1db02f91f6e3ed892aa1af00ac05790d3024e00bc004800d0016003c03e8153010a00b43028935125243ac19f90d7036e042405284b90ec2018c00384172203009c1d7476186860cfc19d845f08c21d8432182f1128943ae01590d3005e24d40168929021201f4007800d00123cac86b810921d60be403050eb821243ac1068060a1d7042487f90eb014943fe68e8d1906b143ae08490e786d6018a86bc109216d3cae00480a28c0b042405786af093a153c2ac84bd0982130c25b90d7015629645468a8b15220cec19f90e709e619bc84d81c10aca0dd479585bb08921dc4349877f0f9e150c23a86049e57190c79585bd1525426e0b68060815b0794084812701ca02bc017802b005a02140a9800f00160034004909b21d60cf41a2834d06a2434487f8929126a0ae449782e9220206ac0568deca20324bc17481091bfa02b63b080aca1ff0aec15f817b1bf143f627f86468ec3117c1b58461126e13dc08986d90d2e1d841ea8647128a161c87bc941083a43d62bc85b8a1d70024006800b001e054c0428083005a00ac01781e5213602bc86990eb06860cec084812721ce24a449a90f5014643dc08480a3014a43f46f6846104a943f625c892b04a6381c0d6861b128643ec70e83b3076e386401385510822180c2318391090e387a87dc2ed08be0dac49b84f702261b6434b870103aa163487cc647128943de1228df8a1eb00ac05790d3024e00b4004800d0016003c0a98085005e426c04181e521d6439c49490f502da37e287ac02b015e434c0938009001a002c0078153010a00b4017909b0106079487590e721e7042405150e7821202bc357849d097a130426184b7015629645468a8b152213cc33790f314d20bb487350f3867e0cec878c16d03c143ae09390eaa1df1b6434b870103a11f6e176893503a21c0434b86d9022613cc27b84f9127624dc4a2836b0cea37b464e87db1bf943b62bd861aa1d7042486b892921d624ac17689350212029425c81d10e021a5c36c811309ee24dc20b836b1bda0edc0d68dfca1d7028c874c20d05f205b464bcc97192a0d6286bc109015e1abc86b849d097a130426184b714d22a345458a9105da13cc33790e782261b5436b86930d2a1dfc3b984670885436617490d8a1c734cc69b8358a1bf0564357855906b142c6089823b0dae1f4c38d509ba136042409380e5015e00bc015802d010601f4005800d0012018403190b1067a434486f810902a60aec15f90db14ae29640e180070982105c5288071015629741b58385075d42c6084807d00c207740ef81d900c603940a990d321620c141a190e7125224d400381b7038215ec0c7894312620a8c23590e31289439e084806103be1abc2a784bd0982130c0558a5921c219142e950b1821242c40db81c121ae24d4003857b031e06344a18931213e0a8c187846b128a439633a90e38a121912869c0e502aa050407290cd01d6434a870c16d05f2095286fc92921bb0ae405150db85c60a6c15d82bf056a294c52a90d984360c1c84e8234a1af05643578559097a13040558a5921ab0be41068358a1a70d040a183290a8e149c29886af12fe01c44e250d182aa0502867c4b9082e0dac1db50cd8682050c18f83290a8e14c435790c7934a01c44b950bd94ae0afc49950bb8db60ce434c8734a16b14243234afb92c61e7c57d50b1a162)) (q (ReplayFast.packedGroup 6 0x55405786af093a151c2a78559097a130426184b702860524182831f064a0ca4196833501f2024c32386c9028219ac3378c1682831b642738141170a436c5d046d9970e436c5d146c9981a2e0c5cf866f21b5191e5eb866f179e2f445e985fd89ce050219ac305066a2b9457c8ad5140a0b8c33782a3088742ec085433581560c1419a8a1b146a28bc5198a230bc619ac151844302da284c170833903a21cbc288c7e90df9110e1ba85fd1e590cd619f8305066a042c36a86d70db21a4c34a86970e5e1dfc3b987010a2205b432384f3088607445928b270cde119a323c1d1164514460db819b0bfa009c1ba8f251e5a346c23b8339181e0a8c5d0433586760cd417182f1179e2f445eb8bd909e611d42dd8642866f13942808507127e24ec0a0c511226502b60a98085010600b40158127015a050405780e5067a434419b89290582250c00682b9125e0acc498866f0fd603bc36486810d6e02ec251891b06a20d1414d870304ce16ec2e085bf1276251428386468fd70c1c86d470382a60214041802d005600bc09380ad028202bc072833d21a20cdc49482c112860ae4497893512360d1414d800f00120b9c16f892b217a03bc37d86c9126e1a0435b80bb0946111c49d85c109de11d2223c4b9000e070c4968071127210441c2911f03620ed219bc34505360394007800d05760afc15a82c313c229545298a65012a297c2e084a704ce0b9c16f8a4f01de1bec3648a5b0d0213bc35b84750175099e337823b0e321a4c39787cf0672099c3034141888e37d41a1833f0676049c015800d0016003c0a98085010600b401780e5015a29a40a0891b02ae24d44948009013e24ec3f5892b066e24dc38182ef2166251428681228e071c0c87b50b380fa0cdc004800d0016003c015802f02a60214041802d01ca049c0568a690282246c4948df506760cfc22387eb00c90cde093802b001a002c0078153010a020c016802f01ca02b453481410012246c4948df5088e027c49d8935015e105c0038337216624e41c2911f031e063487a82c5065e444e29783faa1eb003c49980ef06421b244a386810cd61adc87a80baa1670cfc182893502a601c484f8323065606344988947037e15942bc857b1282250c2cb82a321650cde006800b001e054c0428083005a00ac01780e5024e02b453481411236111c0048df50676001c494833f0fd624ac04f893b126a02bc19b82e1126603bc190831d0d92251c84f868100e21adc49c80bb070a43d628b90f50a4624fc2739132a1eb105c1fa47eb813e049c49a80e5015e05b40db86fb06ee001c013818d213e01c449c841122420eba37dc1570a16017c0914447801a002c0078153010a020c016802b005e039409380ad14d2050449a80af1bea24bc893909f00e224e42088343067e0cec48d815712520024223892b05ce43d44a086fb2226048c283850b12761c0c49b44479bea0cec093802b001a002c0078153010a020c016802f01ca02b453481411236055c891893b225a048c27285010a16143449f8937128a44a433685c32256188431c87eb0d2a1dcc2668446a25b049c0158141001a002c0078153010a020c016802f01ca02b45349123127624d40578df5224e427c038893908220d0c48d81570242017c49b84ef225244ac162912d128e0cbc335825701721adc34086c901e2144c899893d096614a42b05133893e109c2a1844322631dfc897c7e90ee144b62088343060a0c9c29789310ac2436c25f866f128544ae182893301de0c6c19086c91262251c340829d0cd61adc19c80bb0e6a127c28b87858d321e142a15127863a449c499512989de37d41828141001a002c0078153010a020c016802b005e039409380ad14d202bc19b82df126603bc18d8321063a1b244988947213e1a0403886b70176127c28b85e50a861df434e87f30cae134485c51239bea0d0c093802b001a002c0078153010a020c016802f01ca02b453481411236055c49a8929015e002428384b9000e448c1629127213e01c449c8411223e15840c7852f065d449e1828323065624c44a391258cd6436a891c00d0016003c0a98085010600b4015802f01ca049c0568a69028224d425c8df5125202bc49980ef06360c8418e86c91262251c84f868100e21adc49c80bb08220e1488f84650bca0ed41d7857b035a11542fe8f3908de3d126fac12700560034005800f02a60214041802d005e03940568a690282246c6fa82fb02ae24d449480af0012027c49d910f12561bfc1ac8207213e01c489189388e0713bc2c58702a24710440038385223e06bc1da91218a8e0fd288fc38500511bfe33a86770cf225144a1894109e20bbc2de84a70b1211240ea87730fa61bfa887c2fb041a43a40b6805f06ee43fa6fac12700560034005800f02a60214041802d005e03940568a69028224bc49a89291236002488782dd068e0bfc181811f1256251488e8937223e0dac49d817d0b8607046fa857b0bb5447e0be8deca23b13d42c6870383aa0f5438187638f0e1d8a887c153010600ac09380ad001a002c0078085005a00bc0728a69028224bc887891b02ae24d449480af00120d641068215040e24ac4a0909f05ce19c403889390df6444c09184e50a0e142c286893b126e25142e1858d03aa18f438087bb0fd9444e0ab812122251bee33882e70016) (ReplayFast.packedGroup 6 0x81c0d48ddb051e097c3bcc93100da25c2170c2e10ef2339a170c25905c201aa3e6c06f12f11de6677816d06d601aa170c4b9082e0dac74e83b719da09440d9835884b305b467190d4843b050405680af005e01f4007800b001a002435785470aae12f426084c3096e1f3410e833f04b202ac17080ff05aa0c6c003877906ea17e47048e1f04c62e9c5d085df17511de6030816d036e009c1fa42e189a60c7407f425985c201f41ba90b71bbd087605786af098212f42ac8159028202b4016807d001e002c004825901564354030877901fe0b14007800b001a002410e83751bd90876118800f001600240d4824506ea382410e8dfc8ef31abc25e80ab0ef2437a12cc6af098212f42ac815900fa09623e6c0af00fa1f3419080ff0d5e130425e85570a9e0dd46ef892587b6018a3e6c6af0ab2151c332477985e603fa269c4d300e201bc53644d3951201b45a8425981564354030825885c30dd474e42cd833606da12cc3751bbd050605680af005600b4041808502a6003c005800d001205540a0825905360cf486881490a1e149c29685310a660b3407b82e112ca25744ad89510cd60c3431184d3056e0ac44b0894d0bbe0b7c3aec6570e03445c19c44d392ca19ac4ad85fd12b2253c3f5809f12990b861a6833d05720acc1608a0905c2001c233c18d03dd0b860a9892521a61fac86342cd815e055419e81490a6614b429385450a1e0d441a2815321ba24744b2895d12b619ac27685fd021a256436986d50d3a1a4c3bc877f0a86119c25184d312c218744fe896284b30504017802b005a0024380832904b2254c4a5807112ae14c452d425984b21c041968329064a0c7c1a1833f060a05040aa80af005e00ac041808502a6003c005800d00120b34298814301f2296c4dd89a312ea264c4fd89b30cd6188c28981190eba158424e89ab136e1784151822f0cae1fcc34e872d0f9a0ce430382e10b7643844b449ab897612d44d785fd13611d76289866b0826103c4da89ab0b3213a432c87f30d3a1d743d983d50b5a162c2b28969156f05b40e04a5b8822284c1fa42cd8e020cb4194832506860cfc0a080ad015e00bc015800f001a0024869910b21ae0b342a385490a5a04fc51791070bf21c9676e8a931d550b3601581410e020ca4006815301060c7c863832521a60cb486b866b0fd62494017910b067e09641a18155015e003c0058009028603e416684b3097e441c2fc811521e637da166d0d721a60b343928a5b0bee105c2f089ff813e04541bb8e1e8e4b04642b042cd8af643b40df86190b9e066c2ff8387086e124a12cc701065a0ca4192831f06860c140a08155015a00bc015802d0106054c00589ff12a624744b28951129e252c33582e300e2042c4ab86d30daa14c4208869d0d261c943978339054609644b082cd097e188c30f856112ba13fc4b149ff8e020cb4192831f06860cec182814102aa02b4057802f0056020c0a9800b13fe2b3c55b85311596050a55bc32d06520c9418f8343067e0c1455b4acf924626ec4d189930cd60b8c08586d30daa1a7434987250e5e0ce41518259136e0b34311861f136626e42e690fc95972b3c5654ad188e2098c4cc4acf897200240524acb88221584004810509f6029255bc15321a6442c86b90c7123e19ac171810b0daa1a4c39783390546296c2bd81c1097e094c8764a5b939201c44c149fb93f626ea527c3a307e9284e1c280068e0305040aa80af005e00ac0168083010a054c007800d001243440a485470a92152c293852d0a6214cc50980f70e02293c4b2895d12b619ac2fe809f12b1293e17d835921aa28ce10381ca8e03054c380894d12ca255c4a880070cd601c43f5894b129e06445194701949e19ac50487011375293e0a98a4f22160cd43b9c22d0ee5293e0a98701149e081c49290c70fd6434c11685f50525293e08b83588e0315ec1da86190bfe1c040138a33845a0a3a509c0af02aa0524299852d0a4e152c2a2850f028202b4015802d010a054c007800b13fe284c48e896512ba256c33584ed0bfa04344ac86d30daa1a7434987790efe150c23384a309a62584311861d0b9e25444b182f30c85284e006800b010600ac05780ad028227fc50990d102aa05242938104945f15ec2ff8618942705540a485310a96054c1798359041a081c48f8a0d141f0bb4877810a941b259c038896a941319ac33789dc94031a6c3c449ff8012050405149fd8b96190a4fdc66b06691dce0c5828e8e0315ec1c883b4866b264c4c587eb134505060aa8125015a02bc017802d010602140a9800f00160034004814105360cf41a2835105760afc15a82c321a2052428785450a4e14b429885330e020cd407b80950ee627ec3f58add15b617f456c49fb95d62bb42fe8ae88ee72b3c56585fd15990cd60168701066a0412380c66b0cde2c6a19ac2c5015a00ac0168083010a054c005800d066a1c043b9810b141227fc5008a0d0946099c2df85bb0c86283a3b9c00d00021b5436b86930d2a1cbc38d83390ee608d412e80b90446418435b477395a60c4c56247018e0227fc17381c313f51c0e34a87d08e030ba45678ad1159a13b425186d9821a191e2a186d50fd21dfa19ac153066a191c174810b0daa1b5c34986950e5e1c6c19c823504ba2b8c18b8ab88c8f281c03889fc866b2adc0388ac88283))) (q (q (ReplayFast.packedGroup 6 0x11d4277897712c60f6a19bc41100da04d40998153066e260c33782a90d0a25f405b877912ce24b433a898512e70bac866492d82ae24b42b049678a02141c4bf85fd12f524b625182a90cde148c297897f130e177c35889730ee6083410a896713020b9c3aec3390e5a1cbc398869d0d261a543f986fd0fa243240ea86d98b4e1822358c2a90cde1d72342c41113550cde208806d026a04cc0ab81530cee15ec87686c90c320edc2dd897d0bba02dc4fd877912fe17bc4c3866b0bfa25ec2e586d9130902ee004800d0016003c0428083005a00ac0178141017209740568153125e0cdc0f18207224e281c49880bb0fca250a05dc0b902ae0504015808302a6003433782a90fd624b4499807b05ee1ac41ac86850cea1ae44a280bb05d616fc2518266940f081c4a8c18b03dd24b6154866f02ae1fac49982f706b219cc33a8679128e25144a083130bc20bac2cb870121951f960ab86770af60d640e082ff02f90cde057815313fa0cdc84f46d985d613ac30e84e58cae18e43f987f50fc90cde888833689871bec49b433782ae24bc88684c3128619bc20886c9127a139436c83370ac11b66154866f0a1e148c297893f128e177c18b86d90ee624cc3aec2df0c461d723b9c15705ee0c6c1ac46d9862e0aa4337820d042a24ac4a082e70b324462364c41102ae14a41c18561075e141c302c50b06ed13964978157221a130c4a1866f05521044057893d0946181449d85c108ea17f42728a6d127d18164a18931127a178c187866f082224bc0ab85070ac2143c29789470bf2181410682151256250417385992235181639281151bee2a4c70f44c3882212fc2bd90ed076e12f623080a884bb02bc0a986af0f3e024c04a849d0a8e153c2ab84c3096e09740368133097a081c49686d90c0a1b2414e82a9174d1b6619187728d93181436c86c90cde303c05b8ba6925b0bdc18e90de8d93436c36482df174e170484e46d9973202dc5e8460596fa02dc5c244bd82a62d4c5aa8b4716b61704154866f08ea17f42778b57169e12f408a83e0897b10d426d425d815e1abc25b84c3012a024c3cf8109151a2a2c5348a711522170408b82a90cde18142fe90df151e0c1407d8a7d05be427205cc141015a00bc015802d0106054c00580b90536097425e895314b2281415d82c302662b1c36c8af8897b0a6c15c82bf0582262c49a8923125a26da12ec0b905360504056802b005a020c0a9800f0016003400484bd04ba24a448e806d026601bc4a5895712d2110c17182ed12a2070c4a4496988220d441a6866f0ce225844af85b78aea16da12ec351069e0a6c0a9807d09820aec15a82c304ba04cc03789690822281c509810113f60eba503ca0702f63762503c06313c205ec74e49e186d602aa4b4cac9160e1b64503425d93c2294c5328a5505d219bc08586d50dae1a4c34a872f0e360ce412e8234925b04cc36cc2e90cde110a369c07100de24b225ec0b9057e0ae4795410d8972105c1b58e9d036a0eda05cc141015a02bc017802b005a02140a9800b017204344a98a59140a1abc09a849d097a130c57a8af909e619bc36c410d8172050405680af005600b40a9807d001e002c00680090f3e24a40368133026a01bc4a5810d12ad13b618e8358821b02bc3cf891d12d2043405284b9082224a405780071426040488f8191075e148c4a78455016e124c4ad410d991e324c6ec8ddf192205ec0bc89fb04a20914102895d06b23774276832b063a0c8c086896512a2253c369862304c61a743f9865692d302bc3cf8968935714a41c183f492d3029425c84111426018c10ec36b075d02e60a080ad005e00ac041815300fa002c0068009043a02e44d5893500da04cc4ba892301462a244b4833b06860cac18e8323159d25a650790e912d12a2603081c301fd29b629185609357087400480b9028226ac015802f015e03fc080831d151227f64fe86b693f7148c4fd8962935726ac05c821d028200bc015807d001e003400480a514da2b2c56d80fe95d314842b04adb840e002c057800f00120bcc569891f840e247c003818d036d2b2e05789fd15961ada569cc9d193e0d62568c54b0a9a0d62565c1011513148c52d4a6d80c2018c106816d05f20dac87f4a4f8a46283620883f88b7319e42dc49fd80e201bc84f49fb89f613f41bb49b5882e284c29183f48f9b0cac18e832313f51ade49c806d12f109663978338817308740a080ad005e00ac04181530016003412c830506760d0c05c893500da25d4195831d06462b3c4fd40b9935608c412c834306820874056802b005a01f4007800b001a002405284b90f9a10444da8dd91bbe094c122845f08aa43b46ee85611bc614bc29480b90bf22b446f340b98002095c10f870f0d021adc37780bd017211c40368de703020a246ed49b5814a439c4da47cd843a002405289ab04b20cfc0a080ad015e00ac041800f001600344fe8dd91bbe05b412987cd123f096c003818d037d1f361a1833b02a6247c50690fb00da1f324fec0a500fa439c84d8e9c936b42dc74e49ab843a3caa4b8c5a70b410b8605b899484b30874056802f0056020c0a9800b001a002417089230146283c4b4816d19ce0962170c21d028202b4015800f0016003400482e10145258e2088a4f0ac10b86057807d014a0b846478c931bb2094412283591bba) (ReplayFast.packedGroup 6 0x1584364852f127a251c2fc85e504ba045470f8df71426096c1da425d85723aac223817c83cb0d4414d815305760afc15a82c304ba079409a806f05c22b1c56a8af90cde1fac572809515ea129c2e0826705ce070c55842e185860ad415f82bb06a20a6c260809505c2104427682f7066a2b345878b0b161a19bc25385c109ce146a17bc0b715ba2b1456c8ae109ce129c2e0847485c30a6c5838ac915ae2c0433784a70b821fac1338ae705ce070c55941e585860ad415f82bb0536294c52a8a650cde1fac04a90bd14be129c2e0826705ce079212ec25d14b201b455d425d84ba054c260809505c201b455c80b7066a2afa170c41109da299452f8a63066a19bc2fe8a6084bb0974036806f15790976528807114b902ee05c8141015a02bc017802b005a020c0428153001e002c006800901760974494895300da04cc09a806f1296255c17082f70cd219d433b8afb12c2027c37f895885ef02bc17b809f066e12cc272c95b016e253c0038191223d0b86057894d05c219a433a867715f644244b042e192a6104417b82e1066e151c1fc433792b21044276833512ba17f44ad42e192a612e417042f78cde0bdc4b043358822055c29483830ac218141d742f7882219c44af820b0b6d0b864a689530822055c05785070ac214bc294896512b619ac05b894f06460b841ac8205041605d44a4895f05ce0bdc4b082a90bbe128c3ae42f785ee04546f6846108aa186c6f883a508de37ba17bce9d08aa1184750861b08de0e9474f42e192a60b7417f830302ea252457d911d12aa0dac08b8e9c84bb02bc357879f0a8e155c52c806f07f22bca05dc0b902ae0504057802f005600b4041808502a6003c005800d0012097405d893500da04cc09a806f12ea26b410382e105f60bdc1ac832313260c4e05b89b1000e0e240c6c18d00510bde33486750cee26e44db809f0dfe26ba170c20702ae262c3e682e106b219a433a8677137244244db42e18f9a081c17b8303137219b44a8833481770024006800b001e0214041802d005600bc0a080b904ba055c05680af02a602ec17d8313026604d40378337093a156425984bf0972139410382e106b20cac18e83230d3a1b644cc89d5134e441c4c38a4f13a11b6619583231412293c3f244e580da02bc4fe897d016e25bc3bc433780de04d40998153066e139433486750cee027c36c86851392272c4e086ff894e1bfa36cc20712c619dc33985f90db226644ea910713551b6633b86730aba02bc05b89a1133a177c4cf87248d3b265c05b89ce89cb081c17d815706b20cac18e832309ca282448f8685139a26944ca89c90bc20a8c04f89c1094e261c4e285010a42158420b841d137a271c27785430efa1dfc3c0869d0d261a543f9875f0fa2432436c83d4923f0bec0ab820706b20cac18e832309ca2824170841109da027c3f2899913a627544d389cf13a2129c88389868fcb02dc4cb85fd133513962bd90ed0b9e28bc30c85bb0b9a1a142ee89cb139a26944e0866d09c90cde09a806d015e054c4fe868512fa027c4bd849f066e19a433a8677130a260c37fc5bd09e2146e2a1913108910cde20884ed12fe17f4336866f130a260c2e690ec86270bec0ab81530dfe081c4b189310626156425984bf06b224f44a1832b0bc617e419b891f022a387a19bc91f1db90c4e4b18931062624e4342893d066e250c2f1892d0fca24f2189c9631262081c49b86690ce619d433b8679128e25144a189410a360c4c15185e10b2e43243f9869d0e5a1ecc19c85ad05de159455b892a926f258c498820705f6055c1ac830506560c744a389330a3625dc4c089430bc2027c49d84a7126e261c49f850115d1261e33584e70c46259e2a189670cad2606335857b21da173c30c85bb0b9a24ec2ee894509cb0b9430f84f109c925de17d8157040e0d6419589470cd60c144b18931127a179451789430bf2128c04f893b0bfa24fc28089370e4a27fc48f811507b924de28d866b082e107449b894109de165c2a190c912cf44543be46ff82a627f437f854714b51bfe2088685127a259c4a1866f013e24ec2fe893f09da0d0c37f910f125525be5098007031e00a24b3c4110cee43b42e784ed0b9a24ec49f89450cda17f2496c6730bf226aa3f2c9430cde1044276893f0bfa027c49d44ed82ae260219bc41102ae19dc2bd90ed145e173c1db852f06ee142c2b040bb80120034005800f010a020c016802b005e050405c825d015a054c05d8133026a01bc19b87e5093a156425984bf0972259c1708963040e055c496899913a6273c14e866f0b821fac13389a705ba13b2496c0b7133a265c33785fd149e266a170c9c312c60b823f2c20712de1f94208892d0d0a258c0ab89771332274c33787eb134e0bdc18e83590ce617e44ea85e1135525de05b899d12ee261c33989a10bf2177c4d5cd09133f0454659498782ae0d64195831d134226442ef86b1133626062808a6c92ef0aa433782dd06060ce44cf872f0b7e1a4c4b9c71904751f96103815712c6265414e89770fca272433787eb134a0bdc1ac867512e6272a4bbc32b063a273489289a492df26343428967931e02dc4c489638646281a496c2070cee15ec3f286c90c320cac19185fe866f01b40ab80af02a627f44b78411066e12742a3854f0ab212cc25f84b912fa260c4bd82a90b82)) (q (ReplayFast.packedGroup 6 0x19e45e38675179a36e42c38bad09db19cc09789a1021a2ea401b84ed11f504be1b686730cf22f1c33b8bcb021a2ea42b384ab0cea2f34334835506961c0c37f8099012a2dfc51082eb0552182c09787cf03c21a4c0b189728dff0db43398677179619d437f8bcc8e071bdc1b686730cf22f1c33b8bcb0cea2f3458f85891b721bfe2df86fe8def19e433b810d0afa1bda097c0410ce619e45e38677179604345d48567095619d45e686690b6e04bc2c388fb00b62eb237bc5bb06da19cc33c8bc70cee2f2c0868ba90ace12ac33a8bcd0aba154c6d585890b0e2c7c5d686f707ca010402d805f11f6288409782af0552268437fc09916fd1bde230836d821a0db435bc01f06e90db633a8673179a19dc5e58bb70b7a19e45e3810d1752159c2ae85590aa60d441b68bad07ca01040c08db90b122c7c02d805d00be23ec51086b7055a0abc1548ae313422dfc00386af004606321b6c58706ba35f2086c6730cee2f2c33c8bc70cea2f340868bad0b0e0db45db85bd0ba636e234ec01f06ed0db63398679178e04345d684070cea2f342c384f50cee2f2c334855d0ab21a741ad836d076a159436c88fb040616bc3da86930ebe0f540248a21013e11845bf85bf1b711b662ae835706aa023a1b6c69d06da1b6234ec6730cf22f1c33a8bcd021a2eb42c3855d0ab20d5c1aa83af0d3a1bdc0488cab11f60124003809d14411bde00b85590aba0ebc36cc0070d3b19cc33c8bc70cea2f340868bad0b0e152c1ab835506a20d2c1a18025070e052486f8cd1177629ec05989a0821b19e433b855d0ab2043434e836b0da715fc1db469d8ce619e45e38677179604345718569055a19d45e686690aba15642a98351176e16f425384f10c161f3c34987710d3a162458f84ed11f600d44d086af08920d6c1f283af00ba1ac601280068d3b19d43398bcd0cee2f2c5db85bd030236e2086c69d0d6236e42ae855303020dac08683e4830319dc33a85d2821b1a740ce83c50726156421d836b021a35f400783630e761cf433e86810dda1a840c086c9802e001a0c0c3930ce621fc0138385007e35245da807103011ac63398677179619d45e6855d0ab2154c1ab835506a216f42df8bb716fe0dac086809f07ca005c0038027011e0634030469d8ce619dc5e58679178e19d45e6855d0ab2154c1a885890d3a2c7c27688fb0d620f941db83af0082017402f856514421b2409785bf16fe42bc0c646c98ce619dc5e584a317760e1c003412f8cea19cc5e682f109f219e45e3840d02a619dc5e5866906ae04ba35bc6750ce62f3417884f90cf22f1c20681530cee2f2c33483570b7a129c097c60b0f9e1f4434986950daa1e04088854301ca04bc05c8a7a8d6319cc33a8bcd0d3a19dc5e5866906b60dac5db85bd094e13c435885650c161f3c349877108911ac633a8673179a0dac5db8677179616f433c8bc70b122c7c1aa8351038205b42ed8daf0d3f169c6e04137815e19d43398bcd0cd2152c1ab834309f20bc42a18111067204dc072814514f51a763398679178e19d45e68589163e19dc5e5855906a20ab415782a915c626845bf818d0d5e025c342c023000d18f61b38605a0461d122fec203081a16ba2dbc2f109f2182c31e87cf0a371fa43f344ed8aba0d5c1aa805b012111162de84a709e2182c222912f0f9d139e37484e58ef61d02261c6770cea127612985d488eb11842e9444789f2044a19bc5630e760cd63ec878a86270d2c1a182da85ef36641f48dc685c3000c3b587af0d0d099e2ae855900360eda12ec03f0dda096e3ec869e831341a40c4421d8dee42441bf41e589120e420c6c20d02da06da0a0c4a30cde0a8c18785e3067218243818730821b105c10e40bb8c8e044a05cc3430a96051a056c02f005600b4041808502a6003c005800d001202b40a080b901760a6c1a881e5021a24a44a9806d00de252c4ab8969031a256419b849d096612fc4ad8961016e17f44a7895d056225342e0847509de26d44aa418d88220d440ab80af0a0e12e42b0852909c904360f280af02a601f4159825b04ba04cc09a806f021a264c18989ac821b0b0415982b9053604340c682e10d0a1a744cc898f13a6129c2e0826705ce25b416f81c3134d0b8616082b305720a6c4c689951392270433784a70b821fac13389a505ce070c4b5418d816e26544ce84110cde1f9429183f8821b0b0415982b906a2055c057850709720b840c684110d0a15844cc898f13a614bc33785f913aa1fac2f0810d134d06364e1818d000d0b8625c850705820acc15c835102ae02bc23280b7132a26244ce841109da15844cd852f0bf226842ef86b11322043608681151bee284c00381ab0051097616082b305720a6c0a98935125e24c44a1866f0fd642f412e893b094e170413382e70ec109761608943015e09742518007127a06361c3818c84bb141c1608943056624c415c892f06a20d1414d80af02a6111c49582e704ce16ec2df90f8821b141c1a28157024604340e1806484b70acc0f286d30ef21adc12d806d016e25d4342897c84b7079436986b705661de416082b906a20d1414d80af02a624d449789430cde1fac85e825b1276129c2e0826705ce24ac12e84b3127a17f423a893f09de03ec261425d88221b24276893d0bfa24fa12dc6d30d6e1044159877905820d440ab85070972) (ReplayFast.packedGroup 6 0x6dc09a86790cee161433986690b6e2bf451a89bb055a0db62b4836c8b6f0d441aa81b70ce619a425585671a4a35140cf8a1112ca0abc2db41358cf219cc4ed8b1700763052096c5870b1a2d0a035c6790cee01ac09686b5026a08dc003857f0aba15641aa8351099244040db44c98cf219dc2be44458cf219dc2ae8559075e15f211bc4610d3904d635a8007099219e43398c2f0cea30d409a8589165a110c33e80571216054c08a8445043204b42b28677186619a42a58357068618dc60f84a70b7a08dc3058d0517121f540498699137e1b1c06f80af0df919f635a84430aba0d5c1aa87248c6f04b42b286770ce630cc33a8c350cd2025404f89bf171212bc11bc5bf05d608dc30587190fd21f3a264c6770ce630cc2ac8351055e0a8c4df810d018e1aba222c6790ce630bc33a8c35026a1624096856500d6226433b8c330cd20d441a58255171216fc1548d2b0c6e06742648425088a307c22a8d83002a1c0c1b444c98c6e19dc3398c330cea30d40358351069609545c485bf190a0aa4175844300821ad409685650cd215642a9854b1b46132461184a30c161f3c34986d50cfa118c60f84f1084e044c6148a39022a137233ec6770ce60d541a88373074a36540db846d08de372466b828d0bf1132631b806b06a21ad409685590a960d5423284c906e60e942498685036d132633b8673186619d461a806b06a20d2c12a8b890b7e368c31b819d190a34ac15482eb0cf230bc09a8589025a159444c86690ab2154c6c18463002a307c0b384a709e21b94374860b0cfa1a343e787d10eca1d043498695085e0d943f38781081218e426485428c6f1de40964135826a1ad400341358c6e008c09a463780d6349c339835506a21bfa09ac12d0aca19e43398c2f0aba0d541ab808f1216080c334840d0b5e1ee434b87830e661edc34a87d1190619dc6198675186a152c1a8834b0686334486f8149137e2a5c25782af026a04cc30585430c6e0ce237fc1b71a92067c57f46b5802e110e1aa806b0ce619d461a8679185e15741ab834b03c20244596890b0b1201fc655412d80d619dc3398c330cf230bc35a8aff0ad23494096834b06aa078400b80070886039437f878a88871c6c035812d0ce60d2c1aa81e1002e001c33b8c330cf230bc35a8aff0ad2320410082ad008219d461a86690a960d5c1a18cf9022a0b6451c8bdf01fe0bc42218307021a03340a4471b80d604b41a5835503c2005c2ae83570e360454392478b833e351238dc6770ce630cc33c8c2f0d6a2bfc2b48d6719f20c4c6da82c717bd1bfe33b8673186619e461786b515fe15a467c854b06ae0d0c0118ccd0dfb05140938a968d6b01ac223c35506a20702096c06b0ce619dc6198675186a19e4617835506a22cb42c48dab0ad2070457f406b80d60064096844702f10dee1bd869fa032158a223c1dd00d507560fe858905de07542d781418d6a1bf2096c06b003219cc33b8c330cea30d409685bf0b7a2e2460f816d013e01a2096c06b003201040b186770ce630cc33a8c35025a242c0a08a3900d213e4178816d17120aa411dc14f2161050603580190ce619d461a8679185e015c5968589215236e2096c6730cea30d433c8c2f025a05b4596858904a636e2096c6790ce630bc101815300d601040b18677186619d461a866917120bac1548141137e08ec38c871b0d261a5439786d7067204b42238a38825b19dc33a867306ae045404a80b90bb62a5c0968d04828319dc3398c33095e0aa433a8c3505d619e4617820302a6058c334854b06ae0d0c11d87190d261b0c39780df067202bc0998149152d01ae33b8673186619e461781410ad22bfc03586ff02de19dc3398c330cf230bc2b38c050aca15742ac83b706ee118434f8db88ed715742ac835506a22a1a3b0c027037d1bfe03586730cf230bc33a8c35165a16246dc84c384a641b2035c6730cee30cc33c8c2f028215a457f84c3121619d461a85bf0b7a2e2460f816d02e22cb403586fe898715741ab83550121050633b8673186619d461a8679185e05045c4876b098605b43b08b2d147216246dc809f0b7a307a261c4c30ef319dc33c857e8ed719cc0a0825317111d863398141171219d461a8679185e15741ab835502da05c4596809100d6242a39dc6790cee06b42bf46818d0235220a0c6770cea08c42ea8673113205042b146818522098408641418f1a1a043a386ef0f1619f439d86770ce630cc33a8c350b7e321465782eb0986226433c8c2f0aba0d5c1aa857f0afa06740d6839301223544485800b030a061c10183650282360c1bf83a51b29130e3398675186a36ac2618daf0c5a36d23afc78b0ac51d762b19049077d1c0e27381668dff027c51c46f78d2e1ee2276cbdf0c4230a21b6c4af0b6d01ae08481cd0b12011c0358caa826f00840e0412f86aa0d440df410d826e0104339812f134204345d4855d06ae0d5401b809111f504de3398679178e04345d484090cee2f2c2b38675179a13b458f85890cd207f42d787b90d2e1e0c39987b70d2a1b143da86930daa1bdc6dc85bf16fe04bc4d082af02a20db4255809f01be04dc51044ed8ce60db433c8bc70cee2f2c0868ba90ace19d45e6855d06ae0d541a586ff0b7e2dfc2768bad0b0e36ac38181e10142027c392c08f00c51c0e33c867702da161237fc6730dee)))) (q (q (q (ReplayFast.packedGroup 6 0x21462b810f0b7e2e543468047168605b404b80990269025e339867901021a4c042809718ad043e33c867301021a4c0428c570fce1b5433a8c7905e213e433486390ce619e42ae835506ae017c04889130cea31e417884f9029e154c2a5868d021e0124072844307ca118422a84dd1b46133c63740858ce619e42ae835506ae017c04889130ee21b5433a8c7909f2053c33b8c770aa616f4253868d089201241ad8084812f19cc33c855d06aa0d5c02f80911226020434986d50cea31e417884f9029e154c2a5809706d601ac024811101ca32dc26f8764812f19cc33c855d06aa0d5c02f80911226020434986d50cea31e417884f90aa6020c024808587ca110a041c14f022502063398679029e19dc63b86c30102276c25782af01bd02061aa835106960d0c86f805f0ce619e42ae835706aa02040488912810319cc33b867918ee020c63284a30efe19d463c84f9029e19a404082a3021a030c5568519010a150a040c7cf0ce619e40408b950cee31dc0418c65094619a43db80970c0e178c086808d818e001a041c6730cf202045ca87cf0e5e19d463c82f1029e017c33b8c770cd215741ab8355018a032c556810d05460c4419c87b70132024462b8913094e07fc0fd860b162e2d0c2b2871881031cbc36186750ce619e463c82f1029e017c33b8c770cd215741ab835505521be44ed823b094631943da80c501962ab408683110672023448980810ce619e433b8c770476128c63286c30df2276c154872f0cea31e4178814f00be19a464680c501962ab4086831101060ce211dc6730cee19e463b82a90cea31e42df86690f9e182c11d86750ce619e463c867718ee16fc118805f0aba154c37d8cd70bb60604398c46107c91bee2b286730cee19e463b82310212017c2ae835706aa0d4404889130092110c37d867d037e070401190528df715742ac83b7003e278211dc5650ce619dc33c8c77055219d463c85bf05e213e41aa83510476058c0e081a5162d1be6154814f095e037a363c6770ce60a0c2fb46998f761be234ac01703ba05e228ec6750ce619e463c84f909e2292c04f8c5689eb19dc33a84530ba511ae3e986c482671cc419c405f802e017c00340bb86aa0d0c2334087800a19e433986770a960d5c1aa8351068600940138149037e2ab42be8a1300de313202fc6730cf2021c4ed867518f20d441a5805f05e20bac1778a4b172a2d0c08a809f0df6015c4898037006a305458b876b031a1a74013844480bf19cc33b867918ee021c4ed82af095e19d463c866906ae02ec27c84f109ea292c62b806b022a027c02f8059172a2d0c48985bf03f602e455681330c16159401b8035182a1dac58b413382a21f443ea86950d321cc436383390266037a1dccc57013e2e5205dc0bb0ce619e404389db0aba15642a9854b06ae0d0c0a48aad08d602cc632851d07ea124c62690470f0210c422a8c6f07b60ee40354781800a021c33a86730cf231e433b8c7718ae02942de8115024e3412235c6730cee19e463b808713b60abc2578151008219d463c86690aa6152c06f846b0d8616ec34986d50fce1a3431c8a4b022a137c65d876589a231ba28ec6790ce615741ab8355070e023c60a8037122511ae33986770cf231dc04389db055e12bc0a880410cea31e466b80df0b7a16fc3618c57172a1a4c04f86d50d1a292a05dc6730cee19e463b808713b60abc2578151008219d463c86690aba152c1ab80af004a037c36186c50d261a5436a87810d1a292c08a80b9155a11ac2a1851d017511ae33986790aba0d541ab808f1226152c20180bb87ea3132043c0410cea19cc33c8c790cee31dc334855d06ae0d543da86c90dfe031c0648765155a0434632808f1496053415183110946146448984f905e211ac04380ba8f6f19d4339867918f219dc63b85bd0b7e315c04c8b948ecb19d4339867918f219dc63b80950c6e315c2de87648f6b0d541a8834b0686437a3b2c6730cee19e463b80c7019204342fc8c650bc63722323c64702211d063ea87258f0e1b1a38dcd8d07d236b2346c2f1022519f633c86730cfa159c346467d8cf219cc33e8c148e330d541a88ab68e071b143e987808dff15641a886fc8dbb1fd436e46fd81821aba374c7dd0f891b4e0ae81611a2d087e0b086770cea19cc2fa85f70baa119412b82310856419410f46878d0e000a35ac15f20a90db66c88d9d08da36ea096c6790cea19cc096836d18f106060c086770cea17542e980a18142001a34bc6770cea407a340cd6b1b760d441a186808d1b15b458b4685879a361233ec56915f918de33b8675012a024c2ed449d892617d20c0c49d030116de33b86750ce631ec2f18c68893b19dc33a85d5013e174a1b6c58b168906060c086770cea1274002806b0db2018c33a86730cf231e42ae835706aa0d2c04881e112322d14025858b195506060c0836d0b6d04b633c8673025916de33b86750ba90db622b82370b7601ac33b86730ab2152c1aa83510686094c12480990b6e009c01184930bea0a4c086836d088a07021b6c5590aba0ebc33c86770ce619a42c281350b0e18dc151867d15fa28d41b689ba8cfb159c6bd83971b1918de33b85590aba0ebc33986368b6f19e433b855d0ab20d541a881b70da60d441aa81b70cee19cc09a85870b6e18de60b89dd00762c6a2dbc35106aa) (ReplayFast.packedGroup 6 0x304a398cd491b7609846b5472f8cea04345cd861d17391c76311862100b51c6637d8c470c3e3112381cdb707d2364237fc69b0ce6425c30f8c468df719d43398be317d218745f346f98cea01ac5ee861d17b51b8e1e68cee8d8b19cc02d8b730c422d32361ccad07a236da360cb210c3e2cf235bccb707a236fa34dc59d0b36017a349cd0109a2371a346c15f214d199e33388e100e623ba333c06f00e229ba31dcc27184a1624594463789a624022d7c671040215ac2d745c18b420efc81a87b08b6f149433345ad969640fc5b643b38842085c04743b18762155c1d943038606191227bc40f07e9128e20b84fd0ac1127633885ac88cf19d415e85cd0c2d111e178863a87ab15142a483e0877312cc29484110ac10cc61ae840507a90a8e00e817a8227054c02484f70225087622b843682170abc25785430e06037a071c1e10395031610e818680b7119c33a86730cee0d5c2ae855906aa0d44047891900b6038c08580c501862f342fc85b700fe07963648cb282170d5c33986750aba0d54047891906862abc0368b7b03de19d43398aaf0c6e128c2ae835506ae0ee4047891900de31441c183510ab2016c071846701b601b45bd818b0ef1016e33986750aba0d541ab84a30c6e0ee40478919074a127402d85590aa6152c1a8834b0686277c0f28463006a111c58e8255036e1b1c0858149092a2abc151806d179a062c5bd410b893a0d441aa84a30c6e0ee4339867513be15741ab808f12320e940f28035163a06dc0bf805b0696154c2ac8463088e095410c807f0cee31ec25782af02a6119c2a58343015e0a0406f8bcd01a61b0436281470fea1f4c072871d0dae09ac19883070216300c07b8a4c83cb19d433989df09461574233854b0b820fe40f245c18ce619d42ae835506ae128c31b808f1232152c1a8834302922abc036806f16f631441c1847505462f3401a829703162c72223c6730cea2e5c2ae835506ae023c48c805b0cee31ec62c85c100fe32bc00b80a8877319d4339867718f6017c1dc8569163a127422343b9893a19d433983570ab20d541a88d250772277c07181c10d1a1e2c58e468d893a1a34233835506a20a040e081988d1b016c6d78d250cea19cc1a8834b04aa359c1198b968773127433a867306ae15741aa8351011e07041dc46378cea19cc60c849d0cee19e41ab855d06aa0d44047891900722c742be81c089930e942644585a0d2061a28ec7950ac5127600e849c8947127433986750aba0d541ab808f1232007c00e84450d25127600384678cea19cc24e8c1906ae15742ac835506a2023c48c8467004a038c01b89de88cf017c33a86730cee31ec24e8c190ace15742a584671b1a0fd41f58c5088cf19cc33a855d06aa0d5c0478919093a19e433b854b068616141fd8467094512762ae854b093a0e141fa449d8ce619d436c891906aa0d0c24e802303de128e33a867318a201c45bd449d8cea19cc62886d912320d5c2a58343029201bc55744758cee19cc2fa43b9923200d458e418188c21ada02dc63700b619d433983570aba0d541a880052152060401381b7011e24643bc868c83030ee433986770ab2152c34b9047093a06021dcc05b0cea19cc00290a90cee0d5c2ae8355004a023c48c869308ea11120c0c54b0ab20ee424886750ce60d441a18180877319d433983570a960d0c251405b8cee19d402d85d2830314741498aaf179a1bfc1dc405b80b606042ae85530e61128e012851d02922aba02dc6730cea060402d89190b7619dc63d866906ae152c1a186c30d921a6c2b286db18a201bc55786ff0292277c05784a28db715742a583f88dab118405246c38cee19d42ae855304a60f6c23085da8d371a34349c6750ce615742ac835506a207041da8b1d00723062346c6750ce60d5c2ac835506a2009c01281b901c62c7401a89de8c6f1b2409a451d8cea19cc33b8c7b0ab2152c1a88343092a0a4c634810d0bc602dc66d451989120352096c12d00d50a8e33a86730b6e0a8c634421f843e10ec2e944a382a20abc25780df0e82182a221c7870db50ee62db8c6913be0a8e05a8cda821f043c5238a2d01da27e2087c10f150a03a45fe41358aa6157409a423b8d361b8a09ac3e10301043e07580e71551021e02f86730b4e166c67e8dbf09a2311a040cd451b6209846b3405f821e017c0408135195d020611d805f0aa619d433b855d01021cc42ed40818ce619e40408a4b054618dc1dc80070ce619e44ed855d06aa0d5c02f80911226021c01a8b16877319e4339805f0aa60204525809f18ae1474151867718ee18dc4ed82af095e08ec08786690aba15641f2835b08920dd43b883b50d2615943e7860a854719dc33a809b013a176a09ac6730cf215741aa835700be04d211dc05f06ae19cc33c8181021e32bc2ae8355026b024403f8912821f19cc33c8081149619d463c867718ee16f42df83b88103017c33a86730cf231e433b8c770aba0d5c1aa835106960d0c04080af0122437c48989db021e01ac0248035162e060465785bf172a04d4096c12d195504d61aa834b21e1043e2ae805f0aa60f8204bc5590a960e342494085803e001a040c05f0aa615741f0808100be19e43398355069601ac0f08b43025a013c655408181021a4c36a86750ce619e463c84f9029e017c33b8c770aba0d5c1aa80911226)) (q (ReplayFast.packedGroup 6 0xfcc26f80811b8e35d46e78db51b7e0bdc13085a7176102062ae854b07e605fc1a1835105221cbc040812f0e62169c02f894d0c9641744a5412f9ae209846e1412d8d2e19e42ae85590aa6152c1f984df08721264096822f04ae033c0978d0d1b8e36d46df82f70b4e2f9462080ed153504be0af891f0aa6152c26f855d07e625dc0af812f0ee2192c36287e70e3a1bfa097c693211504b62ae854b07e6057c33c8675038e04b46e38db51b7e0bdc2d3902d1662312c2c683be825b1a5c0e381c90a9615642a984df087212644bb855d07e604bc3b8812d0e06034436447718aa6152c26f855d07e6342443f81e709a22d92381c55d0a960fcc325810d0e061c6c0f387b48e07017c2a9854b09be15741f980870b4e1c0c4c2412f8aa6152c26f855d02fe19dc2ac8dad0d2604bc1da8937034625b234bc17f0aba15642a9854b092213641f989770d2e24ec498894f125e1dc44af82f70f151dc60bf834306a20a443b289390ee21cba497c17f06860d44148855d0a960fcc2ac8491058a071c497895f05ee25d249dc35106860b64117822d020e04144b082968d2f25dc2a9854b09b21564248817f06a20d0c49d869712aa0a4418989310e5e253404085a70e6125de6c98d971b1a36644c789598c96017a34bc5530a9613642ac84911276255434b8765129a25ec4b985a706d91a5e49d89550aba152c1f9855309b21564248815f0cee19d416281c912721a5c11285d512b211b41b6878f1b4525664b48b6b0d3625fa34bc69712b1253e0bf834306aa07ba497c5530a9613640bf893106860d441488939129e16b4086869b0ee224ba4acc54b0aa613742ac84910cee15741f9893b12aa24e42d689770e361a6c4ac8dc10c0631724c3c6770ce61d1c3778381130e401a3b8c46d0ee1267604f810493370b1483349998cee19cc2fb85f504ae11944a146b38ef61aca4cbc477070123de53a806f11ed26566aa81e71b85264654e806d121d263633b8673131a40ec086498d8bbe17945d9409d813a001a3dacdad1b1a192c4c687b4931f364c2d38d90931b04343d8874d1319260e4c1894291f329e403788f8931b19dc339903d0701262e30185e8931318b42e24907952201bc48347cd8cf21f344c4856d0ad2301a4c4c6790cee31242b58c08930f119412b85f8930b19dc3398b690bc22d9a4c1c5df176526061348cd48f931ebc3e447e18f5e1f824bfc6770cea370c6d68dc11b6e180c633862d1b8d25f633c86770cea19cc5f08c39187e30ec61e8b030ad2187c6da4919923230fa4bdc9591b8525d633b8673187e30ec5d789750bc236ea46fc07100e6237a497c6770cea19cc61f889b187630f43c58dc31ae236846e385e1125d25de2a5855309ba156424886790cee19cc0f1896912be25546218c41188e177c2cc8dc292d31e2c4b48dc68fe719dc3f947cd8cf219dc3e6495f9b32257c6e7496592ca35524bac6790cea30e461e8589165d25ce6c68db108da366a4b7c67712dd21fe1f683eb1b251fce3f9887f1586159c55d496f926e25b6589856715ed25ae16c822e92d319d433985530a9630fc61e89410c3e137416c8be092cb34fc2368d4292c723dc0368a7492c3033404d800692bf11b46d4495b8a9615741fd8dc71b2625641f5894092b3364c2368da092af058411146e58fba1d1c1be43358ac60cd4372494f8c96353c6b88da102be09844a749558996134467b472f8e5e1c7433a810d0e5e187c5e0494f821a19dc33a84cb17822efc30f85df20cd253633c867500be31b430f8bf6929719e433a805f0c3a312a4a4c3810b4224f43a44947804205e23c7c62d0ac6189c862878e928b057c80d4943a126401a4a0c6750ce630f461f861d186d1d9633a86730eca1c745fa861d17e524f63e387aa8d87133461b412d8ce60d5c2ae85530696048c1f086c30c960fa45998a3b025a013c03549398cf219cc6e18da507d2132c49c493b85ee373c6d48d0d099a4212361c5530a96137c33c86751b6e1a4c361863a927340445b247658cea19cc3b28bee8fbf18a480a87de8f231e446d049378cf219dc6088c6b0ada2c423f9c6790cee1fca345c0030d161bd2498c34306a20a4433a8dc71a9e370c6b88da102be0984236810d1772187c497c61d20cd24b632587c70f56168a489c56300061a2c3c9490b9b8611dc66a47c58f8a244c6cb47c592161f12495cc4f16ce1664624478b8cf219cc3c58b62923f078c0c44919975e178461d49139b1611c4663490b88da11dc66449018502036a47dc281014208aa477c67d0cf219dc3a0861f15de2ffc2b68bd48e8319e433b86750e811f166d2846f19b519f633b867300be19f43e2856b182d21fe2b4856b16b51fce5ba8ac10ada2d623f5d0451ae51f9e34d86790ce62f942cc8be88fcb119480d47d18702000c3a387dd0cfd1e463c8842e8f9f19e433b87cf17862e942b48ba68f9f19e433b8adf15c2159c56a47cd960a2c1c2b38af28f8b19dc339867d16351ede0d082451a511ed66d6871b0f53192c2d145ad8cee19cc2d647958a96156424c86790ce6371c6e78d9905ee337c23b878b987e166461c45ad8b5a1e2c2f085df16911e2e33986770b5a04342f18b6e8f031f743d4477986a20d0c148808102191dc61308d648ed737246d284f51b091d9662f861f18c11d0663a8b150ada) (ReplayFast.packedGroup 6 0x1c00f83ae817306e405c8188837306e41f485590a9612442ae83f301020d541a181ef0f1625940f390888313020439d86d30a9615741fd8559092206e41f481891b9e257c340878b0322021c3e8418983720fa42a9854b09b2020439d86d30aba0fec2ac84910aca062409787c5058a008c00386d905ee095c3f586730cd215742a9864b08da11cc234805b00be311c4878c7f098e10342a187830f761ee42fe85890b0e2ccc0358af107b50bde36c86811b4a005c2658cb300fe243205cc54b0aba0fec2ac849106ae154c1a184d9037202e41f48dcf05ee1a0416c82810292041a0dcc5530a9613642ac849112b6370a040c1b9010234fc33b86731b3225dc36385f71ac2095c37f42239b32362c33985530a96136443f84cb188d06e604086770ce615742a581b90bee17d412b846507e60c4c38c83e907021d1c3ee870f0ea61e343818db51ace05841e1871d04451c0e38d87031ae91c6e3818d6b0786169c4a54719837202042ae854b07e60c4c33b86730bee095c6e386ff1ae10c4e33c85530a961b1c6a78d451ab235242d383e90626252c16c84df18811c0e0b085628dff058443f9045205a1c741e146fb82c2419a362c3e90d87132c84141b983721b1437d86c307d235d40b0902d078613143f284388d871b1404081b91ab215742a583f307d215642a584910cf219dc6e78db512be1a0461d878b187215a40c58b0285ef15742a583f305ee1b0a37dc081037235642ae854b07e615646e786fb05ee0db411782810932337c3ca847716c6062c4be46fb8372373c36280811ab215742a583f30ab212441f4895f12d21b0c340818b05b225f2361c54b0aa6136c2ac84911b52257c3618d0c8d8b06e46e34681931a19dc3398918875b008c48041b98d0215742a583f30e060fa409784c50372119481541b98a961c0c2ae83f30d0206e404083ad0dfe0fa409784c50d8a008c37d80071ace00240b090408e071bfc04081b90d0215742a583f3075a15641f4871908ca1264011800700121c0c6b381610fa11c0e381864b1ae6058480d47198d0206e42ae854b07e61bfc1f482c50df636c43258439098a0f0c314865b8cb61d6237dc7030c961bea381c6770ce615742ac805f189e159c1da8c0a8d8b1b141a883430526263437dc6fb1ae51bfe04081b90d0215742a583f3075a0d5c2ac855306860db4116822f0502126421c843509be052404f80fe875b19dc339855d0ab235146aa864b07d2017c62786030ace354460584f507591a060dc86811ae2058443f87e51ae21bee0b086efa05a0f0c26284388d8b250434bc381098a1a4a340c1b90102353c2ae85590a960fcc1b6822f0502126421c84c510fe242c44d908a86db15642a9854b05b2137c21b84390932008c47d41b98aba15642a9854b09221a041f984d9031225cc1b681b90b4e072402f864b12711a4e81383c2831315742a583f30311036e01180da8d03154c2a584d90ab2124433c86751b4225ec6db87650996071c62d8c5f0b122cda02ec05d000d02e62ac854b09220d5c2ae83f30d021f14011828101b625ac05c46818aa6152c26c818987d22502096c64b0fbd021e00480068103020433b8673010e17dc2fa8d991b8e095c23282f703ce250a043c08102fe021c82c815f0cee19cc2a9854b09b204b46c68d8b1ac2132c2fb85f5131e095c232899b129904b60408189025906e62a9854b09b215741f983e9025f1bec38e812e83130fa40af85630f1a1f740f38986825b02040bf808720b2057c33b86731b42132c2fa84650f21021e040815f0cee19cc2fa8465010e366417b901a810f020433b86730bea152c2fb855d07e6119412b815f010e0b64116812d037236344c781890627017c33c86750dfd06e633b80810ce617dc12b85f508ca021c16c822d025a0c4c33b86730bea11944a2412d9b5a364c0af87b707320312043c55d0a9602041f986790aa6137c09680871b1a33cc4c784d11882253434d81c916e1021e2a9854b09be15741f985590cee19cc2fa85f7050a124c0bf867506aa0d4434085d509ea40e411283ad0372021c67c871b09a204ba043c0870cfa165c47746818cee19cc2fb82570626266404390971b5618b46d7431382be062634d8188810f154c2a584df0cf2266484b80870b321874620412d810219dc33985f50a9617dc2a984df08ca095c0af8d931b5a1a4c096894d214a057c3a386ef06fe15ac0c3412f8cea19cc38c412d9b6e19e433b8675038e08942ea8dc10c5a40c459e858b18d902060bf86790cee15742a58351068625dc1f98081052204b46e38d751b9e0bdc097826120ee260a096c08102fe04b4097864b1b6205fc0d189950d1904be02f87790b4e1a02096c17f06860d44148897702be36b409785630f1a1f743a386ef030e2f0c43f837c810315742a583f312ee1a5c040817f0cf219dc33a82d9127608bc2628257025a371c6e78db51b7e0bdc18985a71892177c3018c391b9610c42e9412d8aba152c1f986790cea04b43628db11b760fa42d3805f0dff2f9430f8c4a8d8b15742a583f302fe057c325805b00be0c4c2b1871b1b561e4c2c3877b0eb20eea189c05f0cee19cc1aa83510b4e0fa462786030ad236e45849039037104b60af8dad0ac61e343ee86ef0346061a040c17f0cf215742a9854b06a20d0c09682910626))) (q (q (ReplayFast.packedGroup 6 0x28b612b82310455263e0ce898e944319dc33a8c710c3e2fe2509c15d002a2802273ccb309ce34ba508c3550686009c0f74a0f995a192c6594a098fc218a2503c1e70309280619b836682e705cc11649ff8a361bfa4edc3c508761dc2495c9db0cf219dc339892a93fb132c21749f982c2413480149e182be404a3bfc35506a21b0c0e044e78026139c3bf44ef8c3e13ba373c6e72012061a4efd0a313bb1c6c2b9468b8d16061a372c3bf0dca1d4a4edc69b0cf219dc3398b750b2e2de2273c4e706c927563f9869b0f991816302837c93a736b40d18d4e93a313ec26f49cf80420dca4e6c20b0b69272e1948146939312e4258838a938f169c4ad8592938b0e4c2c049c3803a05e24e0cccd19960d624dfc6390a3609624dec3cd06d20f044ddc43b098a10da4dcc261030d1e463c8817c936f119421d8434936b091411649af86ee10ec2e449ad839a41e24d5c2f9040a0d624d3cca519460d624d2ccf719ea0d624d0c3990ae5267e13090029337180c2e3499982f206740c24995842216d24c7c23102f525061308187033a25040bd498d88da0dfa380c1ad032d19663808658930f0e743ca49858eaa0f024c1c2b9037d25fe3c3873492fb0efc2c585a0859b0b340c9497b879a0da23b2c68312961d543b249778e261a1a4bac2b70c2d1ce61cb879482cf0d94273816685330fac39c429585320cf414a47398e720df24b9c46506fd25b60d1818692d30e941b9496588a210da3b2c3930ec9258622a837492bf0b0430b495ba15a1d7a4a7c4530869252e83e8364928b06c413b81989287009c36449418462400a49dc00f0d0524e620985b4926f10ec34e4931878624be3bb842c923f1d341bf49198e26255a487c5a70ae11e0e26687829217009c3f24901877e40941b248fb87420e32477c3a507191e260cf87888d3f1a7c3fa487f881e0dca3fac3e907011fae00690948fd309a480347e7803e0dca3f2c3a5071d1f7e1e2843b06ed1f761e6875c8fb30cdc3ca47d380360dd41b984b10a0615823e3c4b50c2d1f1639382588f8740941df47c1872610ec1ba47bb833a06623acc7590ac51ee61f59029077d1ede05e90990d0d1ed600790948f5f42543d5c7152005093612690a08f43106c047479984a205f21ecc3d906ed1e5e19281488f2b0f3400783648f2701fc0294791846208823c6c00f1ca11e2e23684711ca51d963b2838c8f1300340b3478788ca0f9c1c8478387861ddc39a46a980fe002c34186a900a51dfe00881668efb428c37485e88ef71e143fc470b8c5616942c7468f8e161a3a3bcc11500d11dc601083768ecb0f9c1df47598eda10aa3a3c02102f91ce61df8393078a0dca39bc3d1077d1ca639485428e6b1334217473387d60e02381c6f70e05042e0a8810a89df058483a41d58cda0752198c4ef0661111e33684468e630ae486a472b8cee43b2305c66f0c15182633786088223053c08846578cd6195a32cc66b0cb1195633586548c0f19bc303416782ba059a0b5c15d02d505a60ae816881bf054406f46398cda18e22d5c6710b551ca639c87288dc31e1c37040038e56000a38bc72b0e2d1b4639586d08d7f1cac35f46ab8e561aaa352c72b0d491b3e3bd86ce8d7b1dec35e46a38ef61a8a385c7bb0e151c863e987208e4f1fa4393472f8f5e1f0a366c7af0d991cb63e387a08d531f1c354471b8fba1e62350c7dd0d411c663ec87c08e0b1f643cb45638f26158a2a1c7890a851c0e3c185428dff1dfc2a146ef8efa150a19cc73506711a3e399833880071a3c001467f8cfe000a09cc14d027108860b08220830f057c0c3418382be060a0c2c15f030916be20485ae89ef148c27b45b78ce616da181c67506051b0e0108374831b0ae40c64665803242da331c6752169198615c90e08cbf007485546458d36425a048c15b0121022e0ad808a811f056c047412382ae048a0a4c155029105160aa81448b6b19e42da45b38cf216ca2d8c6790b61186e33b861a8c3319dc30c46178cee185a30ac6770c29050e0aa8142828f05540a346438ce61992320c6730cc518fe33986608bfb19cc32f44c78cea1912239c6750c8511a633a8640888b19d431f43b382b60eca1fec3390a86280439b43f7822a04121f9c72d06710db619c87390e6d0d5e0af905e837311b436141898ac6402c3d540b987fa15241fb40818372366405c8189010219d42ae854b06a20d2c1f9836d0e761b1c6908d61208e36446ca825506ad0db60dc8677031219cc2fb8257010219e469f815f0afe06742c24357846621fc3168b8a86270f348184189817202040c48d931b32365c325805b088a13d46ca862d1b2106261898357004606221abc35706a20d0c149808106261cec1ab86d30a9602e42ac849906da0fa4377436d8a9615741fd8dc310fe1a021abc081062602e42ac854b088a0db4117828108aa126421a43138ce615742a58355068606e46c98d991b2e34fc32583f303de21fc0f38b6885ef1a0434d85ac8373020433c86770afa0e4c0dc84c510fe1a4c1be42238ea60f0a0dcc677010219e42be855d0172156421b8455075d04be3fa8704817302e46c58d991b2619e42ae85530a960fcc26c84cb10fe088c0978c410b3203460e48b64817319dc33985590a9602e42fa85f7092603440c440c582be03120c4c677010219e42be855d0ab2) (ReplayFast.packedGroup 6 0x244423a83890c8b025c0b7835506a206fc2a58343004a052450886450fe6274c0398a5892230d541a8817f037e1574047802506860a5c48883891256025c0b7867d0f9e25341f68dc2929b152c1a181490cee241e2f08906925705fc0af835506a20d2c1a189c11b6209a48519009030e418c4e949118a9615741fc838a8f9b097c801477f939e35ea148c48f05211df65fd80e714891d8600b80648e830b6426f84368e3b423403c426786aa0d4413381c10cf904460888dbe8dbb1b7461546f98cea01ac613861f0df118ee33c86750c751bfe1aa835106960d0c37f83d115a60f3437fcd7d079e32aa372c28101a51b8e0ae8335866a05a236ec6770cea30c42c48b2a8cd313342164651a05a0eea323c01506c919161c68a1113a906260c487a88c63009c0cc462f90a2277a2b6c017022a02aa02fc05f0b0e016a2b5c15f20d2418a2a1c2d9020d12ae359807a8813045408044058712001a1cfc45708690e6e6e190211b410dee1f586e48663177c1bd40978102025c19883ed1b8d0cc61c986db02dd08ee013838e82df159404e87cc826f098c3be40fb86a20d0c8108489052503de04b813701ee15941aa83511ab206fc643856700be144c3348a3b09d6057c28e8691095615b41cf87850d1a061c3fc831701f505460f3868c826f02041c980270db60e3207dc5e10cad03de04b8dbf0ace0e4c2b286790cea03dc3a088b50ebe42b42c783c5026e054204ec35506a2027207bc56d0ace0e4c2b280f7078a163407d8151812e04461e68d8881ef159c04b86790aba154c2a5903102c2057444988ad1aea34dc1f083db09be0b640ee808120b628440e5409d8ec20e3204bc3930cf215742a9833100be0e6c04b861d0c5a027407b83db112640c207bc679022203dc456903081ef0d6c2a9854b09b213d407b41118aba154c1ba836f00360f8207bc5530a961364212805f0cee19cc51a85f50ed6192c6e0409d8736025c198805f0c3e19e433b858d013a2ffc0e38b3e813b025c1cd858d0662017c30e86790aa6152c04e80e509be25340e38b38813b15941c98331078a025c1cd858d0ada03ec02f809d0ca20f346c0409d873615941c98331078a025c2c6856d01f61b8c08884ab080a18bc33486ff013a430c07b4111879a31f207dc67906e62bc409b8ab481ef0cc41cd805f012e1874317863101ee18b41e6805f0cf219dc33a86731b060f442e98111146a17d451f85df0d0903de33c8a4107a2044204ec39b012e18bc2558669080a1bbc36e87850ada0f14316833100be18741c985650cf215642a9854b02a2027426c896f129a04dc07b86851546193c2ef813918b602bc24a409d8ada025c1cd83c50662017c30e83930aca19e42ac854b06a20d0c0b780f701f62a8c4b78319027204dc05786850bc2177c5de8c5b052e126421b8027013905be2b683c50736025c316833100be187430f83930aca19e433b867515de253409b86850bbe2fc451a85d317da0d746c141518faa154c2a585dd0c0e0abc1548151149a13620a8c67913ae024c5c6409787360cc402f83930aca19e433b86750ce619a42a9854b0e8231d445a84ab02de1364636871d0a2625543af8c0101ca42b42c78591078a1014274813702a2177411d8a4901ee2aac04b85f48477053c176804f0c8d025e334855d0ab2152c0a683190f0a1bbc3fc86dd219204e405783f90926025c3228a1116ed054633c86750aa6152c26c8c6d09d22554072805f0a2619dc63a86690ab21a1432785e10bbe2f146318495015e032c06789d91556054409c823b0a8505be198856507261d0452680810cea19e402f855d0aa60d541a881bf0382009c003801902de0f84507809112222d040258c2c87370cc433c8675081215ac63684cb1b3a0e6c527805e8ad719d433b86790662102463a83930e82017c2b58dbb0c06177c6dc8c63146a174a2b5c5530a9613641c985650cee19cc8108d910bea0e5451a877f1af91026198805f0cf219dc33985530a9618740408db70c9636ec8108d9d09b222b4828906f0bea0f2e232842e86630e4c2b5856706620f2c2d385890b0e02042048dc3125628846a7815f0a3a1a4436d838d004a26040c34a21804e066c1c7838d04ae11941f385e90f9640d41df492b810215742a58a110ec70fe41c644098102154c2a5902109b2020481086770ce636842658b3b18e6071c51043cb810215742a58db707f228e449543318ace0e4c2b286770cea15742a9854b1476291c19885a70b1630c41ed877f0796136463884cb1b410f2e21d855d0aa619d433b8c3107b622e427a875f0e3217146e043318ace292c198839b949a36ea198c5650726159c51d8a510082292c52381fd0cee19d445c867318f610242ae85530c9a192c82885ab0e5e1ef41988c3107b61dfc27a843b0b8a36e2198c763190619a419885c51b7213d46be839b07961e12528c6770cea15742a983e1195630c41e781371af9291e33b86750ce631ec5238a4b149a36ec527c64b1b6d29368108080949719dc33a85530a96367426c84cb18e1291e33b8675117215942d38a4712b7256c2ca4a47878a0f346c0813786e60d541a8813694770e4c33b86750e8215ac2b38b18947328441c64167802a059a277c6770cea19cc5c78b9109de2e4a51ac5530a9610c426c4a2fa0e608823cec6910f39)) (q (ReplayFast.packedGroup 6 0x7f42d543c78a560c9c2f9864087730c04263439b834615cc3ce8186870b12cc26080d886c3005c0514359804a123c1c8435589fa140c21b435180d2018c107808e8243153c090834b88a20d0e05580a505761aba19bc1b104f2066202dc05b13550bde02d87d284cf016c251421f80b60ee20f2c05b13f5075602d8730839f016c3b9416780b61582088c05b06b104363be8aa681ef03a451540bb84621722035c01900d1017e2b889ad0b25016e17b805b00d6016c1aa835106960d0c02f801d21c5017e02d8017196e044402f8163039e02ec07b810d02cd03de02d86790cee0e4c07b857d1b69043602d86790cee06742bf810c8223016c088801b0d6d05be28f831912cd04d62d3856f12e224f43cd410d9b6a069469b40bb80be19e433b855d0aa60d541a583e103c21b7205ac16f06d10276851871b121d025e51b8a9501ce2f6a040c9e314d603ac533406b803e362202fcdbf00b7020404e855d0aa6016c26483db026a017c05d806b0c9636ec81080971b3a349c265815d016902ee040805b09920e1437f409780be02048108d9d012e40e410f8d6a80bf04d42ae85530102016c26483db0cf219dc1aa83510afe152c02f864b03ca06dc05d86850dfe408426c810d099607740ea40bb83ca04d42ae85530102016c26483db00be192c33c86770afa0e4c2bf819d0a96099c1b084d9204236146aa80bb0e7a1cfc8048755030a1a6c1dd426783ca04d42ae85530102016c26483db00be19e433a835506861874616859903de2d820f2c1350aba154c040805b09920f6c02f864b0cf219dc2be83930e7607946978d1d0d8e1e54369833680bf017c03541d58cf219d40ea8b29167a161c59c41e584ce016c39d81350aba154c04084c907b60d441a581e506c20f3434290210d8e04346ae821f1b06095411984ee86c319e4035863b0df230940e1859916bd07961b086790cee016c2be83930afe067404084c90aa6152c26c81e5204201041e884e71b090d86133855d0aa6020402d84c907b6073c0f281d484cf0574040805b099219e433b857d0726132c13390210fb235e2133c15d0102016c26486790cee15f41c986851b0a0cdc32341e58aa6020404e854b09b240840f241d5839a19e433a900d0c7504d602d80810992360402d8db70cee19e42be8135072634a43ca816f82ba0cda09acdb70102016c26486790cee15f41c9873b1b02353c0af87d881f7057c2c2409782c6367426585530a961364040805b099235f42ae83db0cf2159433a85591b72118c2208c1d18aa314c1e783c70dfe07540ee8b3480b7016c6db808102de408402d8dbb079619dc339855d06aa192c04b8135195636e4301809100fe245a04bc09d000e0064133405b810205bc81083cb012e109433c86770cea15742a9847500b61dac6e4835b079a174c1ed843b06c20e6c27285a71126158a02dc3cb00b6169c4ac405b80b611d40b783cb012e19dc33a855d0aa6370427a85d307b6360421d83cd06c201ac39f861d1309016e23a808102de40841e580970cf219dc33a854b06a20d0c02d864b01f622d444688b90bbe17842b488a910fa214c2448383052e22840c5814910de01cc42140fb81f60f342d68d808c5f068c0c240fb8ac6139407d85ad89ea370207dc05b012e020433b86750aba154c1ed8c310bbe17846108bab1b82360407d8647207234a223ac62d00b602040b790210796027433c867508ea169c32588b520261cb42c783d10d0a416c5074475810205bc1e58097084a19dc33a85530a960e6c30188b92146414438d872f0ae6266c2e2819d046210ec23a8d710e8208b223ac23104660a8c69443cb810205bc8108dab1b6211d46d7862d0796016a23ac08102de40846d88dab0aba154c27a83db1af60f3403583cb8c9636b205ad0130eaa414483780b50775087e33b8675043d05be0b78385813a1b2217bc09d000d05be2a9854b09b219cc2ae83e102de0e1417b8db70796057c0b088b31a9235ac32586c71b750f2e2ae855307c240c483889370dfd0bde2ae855307c219e433a82f70dfe24dc83888b10b0e22b21c2c35506a20d2c1a18d9d134e0f4417bc3c1112240b20b7c55d0aa60f8433c867506aa0d441a583430996366c6ce89a707a201ac30e8c2d0b4e3682086cd9d079a35e205dc08120421e546dd40b587ce0f2c1c8409d810202d433c8677004e027423a8389070e15f43228d44813b02d4013855d06aa023c2a58343004a052433c867706a20a5c6aa80bb07120e1c2be809d1a8a025c0b7867d120e1f3a05dc0b5004e35541a88343004a0a5c36d868107da353a05ac6790cee15742a980b50afe15f4040802509920e141c386d901760f6c23a810d1b76370c34281e707da2d72086c351068605fc23a82970a96052434085ad05ee3354134810d12c502d6040817f0aba152c1aa8351068600940a4808f037e1dfc1c98385070e1fcc23a80b503462984581806f11c902d61a8834302fe0a5c2ac86af0cee23dc05a8cdb0346178c31740b5816e02d40d1892891ef19e433b810d17622b5c2b48bb2821b043433b83ed11f2177c6e147f386a20d0c0bf8475052e152c0a4867706aa0d2c4e08db10d0209a408688f70bbe23e23bfc15f1222408423a84650fe6366c6da84cb085e1da43b7875500060f04006800f078a1dfc69247f382fe) (ReplayFast.packedGroup 6 0x95c2d784c51e461adc2178f17090e3c8427b83c30ea61ba409a85ea8d6f16bc262816102ba1da43aa86811e39099e25982668d030fb41e145af82c205742d78f228cfb0f0c3bb842e8b5f0f1c0b0815d08ca057c77f802704ae01d42d784cb1e2e122424381071e420c6c14982b3032e078c78e83ed0c961ea42f587c90f5916be232815d02c222cc27b83c30eae41bc2178f17090e3c8409ac64b1e3903f60b0815d01fa057c77f8027072214bc09a459184f2044209ac15d02c23c740af8eff004e0e441f3838f08220e4c78d85af03c627342c88f190b4e04d445388b70c02177c2fa8f208b2305840ae815f1dfe009c1c883e7071e0e4c48585911e25188645688b70c46221a2d7c16102ba3c6c78e815f1dfe009c1c883e7071e10441c98075032e0acc2c88f130fca3c642d881c10b4e084c420886d00da20522c8c795079a1f0a07ec16102ba057c77f8027072228341c7407581fa01d40b0815d02be143c77f44a1864a033c296814881fb13dc07e88810b2201d4192816102ba057c77f85af02920a3432084a08b5f13dc07e88810b2205840ae85330941164603a816102ba057c77f85910a1f02e4013850e8b2305840ae815f1dfe3c7427b8075064a22742938149051a3c8432088a30a73192c791450f864a14c405c83f902921044067838e89ef05740b0840787da3c7203ac15d02c23c740928407098a01d40f184ab87da088e1e1853900f501d611180fd02c205740af8eff09ee0cf419f819500ea0702203c22301fa05740b0815f1dfe3c741f684071102227425584f7065a128625088a289ef0524274c023033512ae0ae81611e3a0fb409281e300f61acc3d885a30943188c791440782ba05840af8eff1e3a088c1f6812501720fe401391030822078c0f6838f00f6052424786b31e421ec40c8c7a91e4503f60b0815d063e064411181471e4603f40af8eff1e3a04941f684071e2e132c1e1889d0ea602e4846910303c601ea203c15d02c23c741f6819104460c7c0a386431e4603f40a484390916122479080b90603192c451422382ba058478e85310a5a14cc1f688a3113621e42f285ff1e4106460ae81610092057c77f8f1d024a3454688822303c606440c581c30602143c298852d0a4e0e4478a83ed00f6212c42d889d1136099484686b30e921d4c3d8837d077e25f42d084a1080e13a438185ae860307ac18f89cb02920b4413b811084470c7c162815d02c2057c77f8f1d024a071c78d8f2307da19f474d80fd05a2088c0a48643051a033c79084390c963c5c26588b2844715142988533098e228c44e861d114101d60ae81611e3a05840ae815f1dfe06bc0d88125009201d427b86810f621644359811103be072c0f183ed00f501d60b0815d02be3bfc0d78125095637ac045807f0d6e0c040f180750d66088a180c33b03960c0440c815d02c23c8c310861f1026206c29386428d6f05840ae815f1dfe06bc0d880490222078434dc1ed039512ae0b0815d02be3bfc0d781b1009212ac0ef811103da0c9419691031e2a02e4791822307de228c81a86858c460f0a255c1250396078c1f684ab04451a060b0815d1e36057c77f81af0362049402484f70b2204440ef81cb10ae078c1f6807b0a7225f22c8c1ed064a0cb44319103111202e42ce888089ef05740b08deb011601fc405422382c205747918f1b0f621e940af8eff035e06c427b8223039a16442ca83c502c205740af8eff00920fb41e683d11e2637ac00d837303be0e9408880b903da0cb443385991145088e09283ed0396078c2d1807b0c46423411144f782c20574791861f09ee0fb42d181e3039513de0ae81611e46187c310815f1dfe06bc0d8816102ba04940af8eff00920fb41e1859f0b461d4c2c381e3211a01dc03f8deb03be0444192832d220622cc45184f7113119f626880f50d9a1b3c3ab87e307860f0431386290b1a167442a4679841a0bd40884677835a160a33ac2b5033119ce32f81108c8f0074322c1db0f3115c664c8c8b009705540ac86e480930d3c0ad815506920d4c1a0815902ba057c024804b0ae2343c2b08005002e325c03f87ff0bc6338c09386e51979178e0aa815707cb0b6407f404b8092055c0ac801d01490126024845507ca18ec025905302c2358c0af8d390ab615340ad8023004e33042f18d5e87cb012422a801f069e0d241a9834102ba348c1f28c97000e0574691815f1a1e156c2a6815b0046009c65e8d1f0bc7124c237807f10210f960ae815f1a1e007c0ad815700c61b241e28023004e32f468f846f0f7101261a7815b02ae0d242af855506a60d040ae80490096325c00b89248097056c0ab81610c76199464d404982b6157c2aa816100820124025863b1ab60f946b483d30bc6203231dc01d02ae056471b45e382b2208400e8157014605b401a884880970d4c1a4804900820782024c0410abe15541ee815b02ae012c42c8803009220a2025c15b0096013c2d6c0471019012e0ad81571056012c3fe4593802e01822b8c16102ba344a2b7c01f014915860ab81590149157635f874e8ab30c7c29380fd0289154e26883c28a97402480b837f0bc6061a2a0c15f04be1a2a27ac5f112e90f2e2c483ca89df12d430c4495896210c424a44e78a7614fc2a0861f061a26fa264c48b0869128e160872a88eb0aa42df86068797))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdee08b83d506ba0cde42d889f0b12228217bc3e30aa20f7a137c85b113e162c4474117822e224c42c8589112d04d60f1805303b60d1c09a808b011e006420d817d05f601a209ac16100a6076c7df833b026a01fc707866500320bec0be4135901e01e44058075211a206c3a98684822f045c2c5858710c1045e42f858d116902ce2fb85ff096a186a03ac52f0c85014e0ae816109ee00040298117078a01d44808f1280eb045c1e2815d02c2057c77f80b3026a066c0f184f703320674029807500fe37ac78e804907ae3c6c2e0837b0b4e3c5478c83a5121623bc29482f683231a943a1411782ba05840af8eff016604d40cd81e309ee06640ce805300ea01fc6f5807d022e1e9c0c88760822f05740b0815f1dfe02cc08b81350336078c27b8199033a014c03a807f1bd601f478e81ed03d60124382826f00ca077c0888f1b066e243c78c426f82ba05840af8eff016604d40cd81e309ee06640ce805300ea01fc00b8dea832305740b0815f1dfe02cc08b813503363c7427b81ed03d6078c02481df02223c6c19b89711e3101d60008079007e096c356405382c205740af8eff016604d40cc819d033613dc0f581e300ea00041c981911e26014c1b9801b1bd6022c03f87ff101201e4356825b007a037405880d31c9d014e0ae816103223c4c1c9815f1dfe02cc08b813503363c7427b81e3078a014c1eb801b1e3627341df85c10ea2169c38c8f1906ea10ec2be8f230c0218344c48f1e80a705740b0815f1dfe02cc08b813503363c740cc819d09ee07ac0f185dd00ea345468880011bd6022c03f87ff101201e418886ad0d66096c35387b1007a014c02885a101620a840fe82ed04de1c840994191872605840ae8135072e3c541c6838f0a5206441aec40f07f106460b0815d022e0e5c78a839302be3bfc09a838f091e393c1ce8f19066e11fc35784871e2e02cc0cd81eb009207b4088846509ee078c03a819106ba10ac3b3908d00f201ec03e81271d3614e403f8dea8a73077c08d8066832320e443b80b1104104d60b0815d02be3bfc0138f15026a0e5c33e8f12826b05840ae815f1dfe02cc29c80271e2a1ee41e2813503220e043a487550e8a096c0ca819d000a000401f807d00fe37ac03181150b5e3a6a33ec16102ba057c77f8539004e3c543dc83c5000a0e4c1b9455d872e0d9229cc135032205840ae815f1dfe009c78a80231c9e11942378f17087213141e1816102ba057c77f80231c9e009c78a846f1e2e119408b8435087602cc2fd8601026a06443a98751202e1c641be83971e26114c78f85c51e4618b478d413582ba05840af8eff004e3c540118e4f022e02cc0f6813508ca11bc78b85ff087210262928642826b05740b0815f1dfe13dc0f180271e2a008c727807507021d24132807900f601fc0938deb1d361a5c204411782c205740af8eff1e42045c0f18f1d09ee14e401180271c9e3c5409a89968a7305740b08f2302c2057408b84f71e3a078c79087a90f621acc03c807f04ef1b246f5411782ba05840af8eff1e42045c0118e4f0166440c78a827703220e043a2825b00ea00040ca819d017221e441d8867016201b401e430180da206a13bc0b300ea05840ae815f1dfe119423b80db1c9d06460ae816102be3bfc05991030da5045e059816102ba057c0cd8efe81fb132c33e40cb8a4614a421c40b382ba058407e8f151e3a0fbc0af8eff0166393c1468287019605740b08f1d1e423c8c31f8300819703f405c40b382ba058407e8f1500ea02cc06580b9107502ce0ae816101fa3c540658117016504e62628106822f05740b081271d360b4403a811701fd032e0b0815d0d8d02ce0b0815d015e032c07e8f1504ae057c77f8049016604e423784771e2e3c8421a828904f210e408884c51e460f0c3ab87e1032207ac817881c8323078c0368191058a18a432485f5097602e435788228323072c10780b9101d04e61c0855d017902ce06580fd0166226c09c806d1022105420388a70322444c455419182c205742cc8f1c827305740b080fd1e2a0e043a482650196057c77f886900f2062c01a884c819705740b080fd1e2a095c0af8eff0092119436c83810e921d2c132893d21321adc0f181eb03da062c03d80791e3a25242d182030a3e0c640c88e9b019602bc05e813905a209da09cc15d02c2057c77f8049027209de08882790a723c8209cc15d02c2345468882dd068a0a4c2f88035108e214416482af0f89032e0ae81611d363454688815f1dfe0124727813904ee032c36f86e102221c9c16e82d105920ce442382ab103d06460b0815d01fa3c5423286d907021d2413286b703c601ec0c881271c9d1ade0ae816101fa3c5423286d907021d2c3e486db017205840ae80751076219c451806d101e1adc78e46db88ca095c0ae81610c9217cc2f58f208db305740b080fd0da73c54363c3ef1e390646232815d02c203f478a825702be3bfc1468f2103221b1c1f383810e961f242f585391e391b1e0ae81611e2a05840ae80751e3a0fbc1c0886710761d2c03687c9101e17ac35bc5990766227a203c2170b6906460ae816102be3bfc1468f2108ca03f478a81e31e3a0fbc1c081358e9224f40c840fd81fa05840ae840702ba058409a8e9b08ca095c3c18f170912393c09380bf0d721d542d7c5531e4504d6232816102ba) (ReplayFast.packedGroup 6 0xd0414980d508ca1bec651848919420dfc48c874a8ae305540ab82c501ce03fc64743e583061b840ac89930dba05fc002854d009615c41418cb10dca12541f246e582b226c41c7847719410f960ac86e11326055449a8157014e08944d180e702aa055c1f28c8e8dc3060c00282570f761b7e00e801f193a0d041a9834f06920cd664b800900920cd400481590092055c11880a70876280236cc43b014d060e00f8c9d000a00241a7815b02aa0d241a9834102b2326436c801d192e067c4718a5912a601b436f818304ae02c40698c8a8dbf055c0ac86f50dda1394827836702d210ec11880a68dbb05640aa893502ae04044d980e9191d1b661a783530db91b4e1a7815b02ae0d4c0ac88d1124600d450286d30db2062c36ec01d036d1b660ac8157124605544f4800501a6286c0588c8a8da7055c0aa89e902b623440368a168d5b0ae415881988cfb133c217449b8406103424e44978936151c24b45c18a6605222c6c4cf08590f5625c84b1071d0c1601384e109be148c2408390850f17fc2fb847f0c3509be2a2855107f108e652b8238826b094c0bd407d80460a1c0cd405f8876029202dc11501fd014e0cc83230562016a000c26f00fa014c34a8161026a383c02f80010b1a0f547d981eb0b6601240f681db0222022c03f8815101e20042b480b9102e009c15b8198826b09bc02f800103da07ac2e0804902c219f409a811084df01f402f800103da07ac1ea8053009216cc137802703320c1408882b10c4307140bb430583b61a540bc817700420bf417b811684df0f5402f800103d616cc03e805302c202e414e81c502ee0cdc13782fd21c901f602f800103da07ac0298049035601f214ec3ed07d63e9a048c32d0a66051a000c0530da6075c0ed805f0b8201240b08091053a0c1431086d91f8a0f4400087510782131426584d11f5a3b2c08384a1087100061e881cd00021ab236cc6d30122012402f805303b6075c14e83050c420f542d981cd00021a141f383d1077e1d44356c6a70f251a3e19281108c430f5402981d70b6607740ed85c102c238447068e130b4e1ab4310859189fe131a182c3270b2218fa14ec3d500a61b4c0eb85b303ba076c02f85c1009205848818195035605b404580b902220c1414e811b065a01fc3428e10853b05840af88051016201c40a880f101207e416f86710b360a740f48d6d0d1d024602986d303ba075c02f81611c1e0244881808b0b1a02e403f880e8123014c36981d703b6017c0248091022206ac1588197000a05ea048c16100a61b4c7df805f1f76077470783d503ae16cc14483271f7a1a1432586d9082a024236cc07f10351b4e0e585c180be014c0e381c90da605c40bc81a900a6071c02f81c90da605c42e082f307aa01240b085b302220c6c18f8321220602e408d8685011e3eec7d3841b07d609ba0b8c00502e2065a369c1c720da014a08dc6d31076046c3ff46d38da62014039880e8da701b408d886687ab014c02f81ad0db215fc35b8581097e012436e870107aa0654002817902f6075c36946dd80a6017c0d686d90afe1adc34a804902c207ac0f681c5039204440bc817705fa008417b8117026b163409a46d980a6017c0d689c30092014c02f81ad03b6075c0e285b50e0206542ab841d000a19dc0bd82b70da70444144825312e91ade0d682bd056e13de27b817a8d5b221c45b861f11691a9630f862311611a1634286a510da167444f46a58b32165c4334685914622dc2cd887087bf228c422806f1035099e290826680bf057c0b0805f07da3d8208ec52d1395046e038806f106501f61ef811080bf057c0b0807d1d5e3d9c2a9805f0e321d4203ec16102be014c342801903ba012435286ad0ea20efc1e2806500d2046c08e807d03963d7c18182d7022e1a542d78215022101f603e81e300f11a960af81611ece1c6402fc16102be1b4c7ad80530d0a00640ee86a50d6e05f47af805f0462114c7b1862d0b911b4e0b0815f0d4a3d9c34bc4cb12611a16352816102be014c6fd86971eae008402f8f5f07a20efc3a890ad0e321b640e6817d04621a147b186d30b911b661e8816102be165423086d88db727fc31c46d99ec61b4e3168f668d8f132c21646a58876017c363815f02c23d5c6fd83cf0d4a0efc3a887190d4e0bdc447816102be0e4c6fd80530da61b6400e816102be014c7af817902fa06cc49c823110b205840af8893022e15f42c486010b9a171c7b146d9800207343c946d382c2057c1ce8f5c8d8f10ec02f86b782c2057c0298695003207740be8f570d6e1b1c7af86d90cca084c0b0815f00a61a5400c81dd02fa3d5c35b86c71ebe1b6436986648db3142c1ed8303081e106419b46d382be05847af80530d2a00640ee817d1eae1adc363841b07b616d42a2850907f20cda363c053003205840af81dd111e0194034821305f63d7c49c81170a1a131a35bc16102be0f347af46a58002240202fc16102be014c01086c306ee0e4c1e283bf0ea61d4480b871b215a0df47ac815f02c20e947ae839300a600847af805f0b4e3d8234bc001079e1f0c1b446858986014a33ec053003a17060be82b902f116be0ee80190d2a0ae40be43df80a6076c1ef87988323064401f458d87da3eea2c5c01d02e914e6281816689ef00140cc43e3804e0e421efc01d00a50f560ed80050f31)) (q (ReplayFast.packedGroup 6 0x206086815b02aa052c0ab83310616039c17188e1010214dc29f853b0952129425684af153e2a845478aa5060e0ccc087811307060db40ff820314c6127455143838ab6055415582a714c629cc2e784a28227156c1a781550ff61fc432b85dd0c2e16ec2e58112866715341a085ed0c810c1e0aa8157060e0c3453b8447021d02060aa830b01ce056c4708331010200d4531408182aa0c2c073815b11c20cc4086814b02ae0d242aa847501020ccc15082af054e29dc5528a730aee2a8c2068447021e11242ee85f11542145c32b87f90f0a0e0c23cc5cd08e511260aa815701ce111c087815b11c21034171855b069e052c233861912ea0e0c55385650b76373431c87ed0fde1bdc3c286530935111e2a683410bde1902040c15502ae02041868443821e0d8e2a683410c85025e1a48555098d020618580e702b60554470855f06a60204101836281030c2c073847502b6055447082e3066204342ad814b06da1fc401b8a8f012e29cc0408aa5094616ec2e68383022718e455340818616039c0aa809714e60cc40ad88e1029611d41718339006e2a3c24e8aa308860fcc23c836d0eea1fc402483490aaa020423985bb0ba22a7c2798113089200ac4a5408186160b8c073810d02aa055c1c18aa7088e18e42df85890b7629cc040866104320b2a24ec55f06a615e42dc447582aa19c43378aa30aee2a9204bc1550616039c2af8353012e19c41b1c5b51545025e185815501ce0124198815b11c200ac0018743006e2a3c11882e3021a052c0ab83390886044c04b8475153e0d8c1b58d8688eb055c0ac86d8861715541a481570616131c522430b82aa055c4f8830b06620b9424e8a43055e12bc23a40df8256037a23ac66d02ae056c46a815513e204342a6814b0abe0d4c1a08dbd08ea1904087851f094e15942dc8a410406169c32c44a782aa055c4f8851f0cda056c46a814b093e2904101840d06da0ff43eb86330c15127e2af83530b6911d6336815702b623540a5855f0bba11d42b286090fae0db40fd8203142a265452044758bba04346de866d02ae056c46a855b02aa052c2af855506a616e46d98a410b4e080c2b385690b0e16241b68a311416025c50a87fb0fae195430384a708ea043c2dd8a3d143219841b58463045e17cc21c449d85ca19b40aa815713e20c2c0ad88d5066204342ad834f0296157c1a9849d021e36f424f85b90c32186c6d98a410bba16ec2d382030caa1fdc3fd851b06da18e415384f11432173c51e449f82ae056c46a8037006a28c42bd8a0a893b15341a0864102aa055c4f88331021a05642f785ed143e035c0588cdc821b15341a086430219102e0aa8157150203a451440f782aa055c07b440382aa055c0ac892101d224ca1c1c0e709f22a9a198c15502ae056449f80e7124d04362aa8349098e056c0aa81570abe043c086871111fe1cac19881fb04061b044ca8bf68663055c51285550692131c5fd84f905e2055453f851f063205644d4815b11fe19ac0a5855f06a6127419c836d0ff61f5c86485dd093e2fdc2dc856506622fe42ba8bd3081612b41fe433182ae28942aa8349098e2fec27c815514fe147c0ac89a902b623fc33580490296177c2578bef0f0a182c20584030c5a2f4c1988be30706363a24fc14b06da1efc0ac89a902b623fc2ad834f081a126c1fe8565095e18645fc449d82aa29fc28f831902b226a40ad88ff0cd6156c1a7814b05560a8415782a715da2e6c5fc8b810aee2fdc206849d0c3211742ee85f117d643245f7849f0ef512762b2857b093a2f4c3de84ad0f0915de2af83530aee16e2395c5550692131c0aa8157021e0434388854d0abe0d4c2da8bf70b2e0fe45f1410d82aa055c311861f02191c460aa81570c3a03de07b8a828e1f056c0ab834906a6078400d80628e1b323c1e88cfa8dff0ac414b45bd8dfe1d3c1be44a7894e16f430347038a02048a0a2c0cf0a5a051222ec2bd0b9e186a22cc45908ba059a37fc15f00051bee1f683c30dca1d4c056871c84470fb40f382228df30e3c20883908ddb115434e46e981d608822aec00f0ab91b961f690408dc30b644da46df8e221da4110842d046210ec05546dd8a66190236bc2470bb10f6600d83d88da708b4158822e8c7b0fa43fa90270aa50e8e1d183748ae3112c1ba4519874a1602148c34f02aa0d040ac802501a60a4406a446b81a6035c012849087cb0b1407f4335a10e0df20d2c39719e106460ad8157002e018a0c1c397010505ae0aa81590a3104ce316895a8107005c04140a181be11ac099408382b6055404188db07ca00d436f408387ca007c64e86d30ae2020c01a80a082cb25dc4ab40a186820d4c1a78349003a0cd2041c6d30dc200741f280050012056c47988fd02ca23c4050890309e612a404182251935020e0ad88f111e60d041a9834f0692325c10c900504aa1c3c38686a1209e00fc0b5819d055606941768ca701061b5c2c1846b0c1a037c057829282cb060c00f8c9d003a0014004815702b208c4053843b02ca06441b3416586820d4c1a78349192e056c0ce819702ca070c47443e5803e3274002800902b605540ac88c3126a060c370899307ca0a3464586dd08ca0e3c650846f194610d421d863d00de0df236ec00900921eda1f2c15902ae248c0aa89350ae21b844c983e519361b742628005069e) (ReplayFast.packedGroup 6 0xdf433981848e7f10ec2ec473d87a6381239dc583042a16d2398c01300051b1630685d288df11bc362435f899a41c41af90308e570fa40dc47258c961892388c15f02ba3a62386c4cd07851c06109808e8d6b13343b7875b12fe0f0a339c19d13891696118819d0d6916862d285a08c8b191433946f784c2418a1afc35f12251bbe0d681788aef15dc0b090948dcf049c07a46dd82c2244a36dc4cd125e11f20b2c16102c916160b0825f033e161236cc19d0d291b562209070865b0d042aa834905b60cb2360c52b0c851876131861c8c27049c3608686874f0e9c309857c8bdb049c2f686868ba317442fa46c1a13202fa05dd0510f9202ea337c60d0bad19861f383588cb3077426146578c1a17d232ac26500f1194e16b81ca8c73049c325884480a71c040d6817b00a605e2319c16120d218ca31ac4d1220918ce12f89f9131e061a314c5d90ba60af4277462382be244a30ece4904be3af2305c53107f1182612f87ae80f7079c03d460783ce25c20b2c25f02c915e6007839d129514fe2bc895686d314fc1b4460587da40da2f9c6f5030d17be0af815d1e0517b636680f48bbf08c44fc45d18bf60c9c03a45cf84c602ea2e5c4cd2065170615b861a8b770fac81545b78a8e05222d1c4410eb103c608480f08b2b058426782c70f1d163684680768af303d436787148aef1c541104575833e1b9c0b445738c0215ca2b3c1a104be061a2a5c39706f90b8626682e0870311bc1c0453f930a1cfa29dc5450a9e124a29bc52313a1147e23283e28a370e4c232823a8a2f045405245158aa2140c1a8451380c21e8403444f9857a186a27ac2bb096e1aba279c15702b60182278c10901e513ae179822e893f0bec17c849f09d513b639785c889d70d1c17d82f9011e0182273c2830329138e20d83da89c318b431344af822212b6191822e895308fc08844a78e9e0dfa252c55709470f6c1a8449f80d2106c03041378c0604da24ec15902ae028a24dc209011d125619586428197032c1fa447d899a0f0223cc283045511d6140822a88e708240f7445d82ba147400a80028893082c0f74447804a1b22221c233133d103623e844d0869102e30283668807121c21a43fd899a410a1c1c2330f990db616c822c86d7123c012838e86c7192431440b5879a02d219cc2cf02210cce2659070866342041be432d89ba00aa186c6af0f3e12dc1c5430b814640bc05543078ede1632170c2e1085904de0b08136816b005405a4121802e0482181c15d0fd506f60f68196837706f41a681ba85e3005c3bc42e98a421252081c02302050b961908408828b0c940a242e3897611720b5c02502d50aae19686dc85430cb42e04203896a13d20ffc3210b6d069628483b882df008c4a2414b8a1a0c0a098c54b0ae504ae2628465087104a616782410451044e19f834d051d043e271854509c104360f390630b46042e49e86f082070a340cd40f7850a08aa076c15502b2001406a40df82b6055454c890d00da2d9205dc64b0bd5025e124822c810733b42ad855f034a0ebc041402b82aa055c081802b1a1605540ab81030056025c040854d069215541a084c701be190c05d8c270c4630d206fc54d06822f7432180bb89da187430f8bda814318342be40978aaa157c1ed809707c2006c0ab81590da9025e0ab855f0aaa0f841ed801b02b601840e68155020600ac67d808102b2340c685862d0b2a1e8c3978561087602ec051408199f6056c0ab83c50e1a0f3403386650e1e33b2015c0a102ae020401580ed02b6055407588c9093e27cc20682030ce2056448d810d0692157c2aa809708e627dc27582e506c6043c1868dbd0b0e27ac06f84a9095a27b44f4836b07b5037e0aa815902ae246c2ad814b0dde0ff488a82a1055e195c4f389f50bba25d204bc0a102ae020401580ed02b6055407588c9093e27cc20682030ce2056448d810d029616ec04b89f709d60b9431c87ef0f0a12a425284af13da27bc4fa85cf0666279408782a709cd0286040815702aa15341a085130c86043a015c08108060554050815b11b201240158912814315541a484c702b6055c04080e9119e127c513840d040605541b1810f0cd6028428a8403021a052c07b84eb1b7a37142d38db301be102c15784af07fa1e1431a87d50c15037e0ad8157119e00dc01a8a230af6280a050c15702aa0c6422140818102157c1a980a10b6a2fda050c159010226a406f8bf90226055c512815b11fe055453f814b0692155405084c70ef9028610184af055e0bc4085813102560282085c2f109f2103410184af055e0ff4094810a81bf044c04081591352055c512815b11fe055453f810d0ab60d3c0a583490aaa07fc06f82ab05420a9c5768b9b170215dc2238bf7021e103428f82e308e6185c251877d0bba2f4c27c84ad02dd0b8e0ac89a902ae28940aa8a7f029616ec2e785cd17d61df427984a90db5044e0868c8881bf02040ac89a902b623fc06f803515d9037e04082e303fe044c0ad88ff021a15dc06f840d17ed0b8e0aa8a7f02ae0c64188810f088e2e6a0ffc157010228940aa8a7f0692155417482f1170211e43be40df82b226a40ab8a2502b623fc0aa8a7f0ab6052c19c82590e4a146c01b8bd3094607fc5f584f30952037c1fe41ff8b76172c3be84f90c71044e0ad88ff03fe080c576857717ed))) (q (q (ReplayFast.packedGroup 6 0x57c2558f0a80af00d4000804902ba057c079812f0efe08b411786d305f2015c29383250222190c0ec821102920a041428f111e123c2c6f48f0f0d0a0f4432583f9081e226202bc0010efe08b417c80f301fe015c0b0809a80af083c02b81e08137140404d84d8828b192c43883011089026e08d80b9013e026c2028434825f00d4000822f045a0ac409781450092072c17c8111041e054c0b0c5230235054e26f826f023505161178527028a043c4e88434825f0cec079800102ba057c117822d0b220c9c13d827f1e223c247858f0f0c9622ec31682491e1904a608b86851f1103ce4da800081cf03fc192822e819f090411640c382da08b203ac1a9019d01c61168000806b000401a80c3025200d40008245018602dc038804900020b4c088803500ea070c11e906c818701c403a83230092000401a80c3022208f4159862081870c8c12089510c4102de1148000816305740b082eb0b7e08e201ac0e700ea078c038800100920574079803504e20a041418111059e221405882fd0c7e22cc3528f511cc212ac09381250a863ab2058c00100e2039c02480f3006a09c408882cf045900d607980e7018601d40388001009205740b0887b025e20fc18882ad059e070c088885d053602c4391871f0d32436401a887505ce08d201ac29b02ba057c15d82bd05722094457884f034e00d42b480b6825f039c0388001009204bc1138153048604420a9c23f000104be00080e710f601d4038804902ba0b64167853d023a272c0488111004605bc45285490a6222cc06c85b9113a179416188ad0bf2165c7a740f381ce01d403881ee81cf01d4000815d02be0b4c19481ed065622142a1883f0e2222cc073882d02961a9478840c38186204c0fd885d038a01d2061c07102ea22b40fe820110ba213c06181dd0115030e03a81c300020124061818b03da075411340c380ea070c0388001036e0634159822680eb21ac03a81f903ee02de4568175102501d643580f300ea204c061817081630a6c000816102be09ac13680b7016217744528825058622bc2f088b30a561902061c86b01e601d4409815300e20004024829f018604143bf82ff045e1b4c34740c382be024445980c303d216642ce88ad113a104c30540c3812222cc3358885000201240b087090e0e04bc3908727054a0ab419290d1028e044406182850a8e0b7441283f305960abc15386a5115e119c43a42ad845e0002152c00102c2057c19e829b21a202bc1398792853f000416c82d306f503ce000831706120c544598885107e0b64048407581e621ac0af807503d105d6038817481e701c4079886a80eb21ac038807501e703cc4568175884216d2079c5990b3622cc44e84150a5e0fe203ac12f0f661c1c288807100ea03cc047414d85b20412079c55107fe106c2108891115a16ac2c383b9116101d60008071009221743bf81cb058a0b3c16981110116057402085af03a23a9c7a882ef05da1a240794071800205740af833f03e20d1c0ba886b00e2204c10b820f04261dfc4278075029a20fc86887830122064c29888b3113a0c5c7858d4b03d20fac14f8f7b00321ac20a6c0010efe2174435815d02be053418a81e90e0e0a7c288804103a20bbc17688b1029620b203ac0711026085c456817510d60cfc2cc859b116601d444e429f915a19c442e815d0e0e04bc288829f105a0bb41f981d103a60a94156804f0b1221d4457889111621734331429f90ba0574091850b0a1a22c408b82ef03a501c60ba886b000201c4427820d0efe164c0b8c06d107d01c61a68071006a1e7441240cf83ae05c2038c29f02ea21ac038806d113a20fc29880cf019a0fe437c80b8853f02bc0ba886b03e205740b0815f10f60c3c14f826b0e461a640d3803500721594038806d104a222c44e883f01820e142088085076d064e01182810325164e0ba886b067e0dee0a3853100e222720bac33f02ea0dec32188b28a673c3c788864b1e150dee19f81750412204c103884f0f0a051c41f83190a66000410282091026081c427820b115a19c40a9885d03d60d1c0ae815f0f321e6c43a8249048a024c2c985ef1e1211a41bd479d80721e7c445479b83e205740b082a50fb51e6617382ed10ea024c416479384d621ea3c2c00105b2150c0a4822f018614ce01a882482eb00040ba85430a621e120bac2091026081c10281eb00021e4c2c98533107e1b2400b8799048a05d23ccc15d02be1c440378127113a393401280b88f27151442e8347000205740af8123105a011c6f482450b1514ce19f90d10a8a0d1c29981228f0b2274104881300021b843c285ef82ba057c0f583ed1e1514ce29688a5000210e429988b30a6222740ae815f0f321e4c2f2887b050203340038019072217bc782479980021e5614285fe8f27057c3c281eb07da3e423c2c07110d51e0e19f8209041e051c3bfc2d9039517be23685ee8c830b4c320477d886a0014133477b897e18523bcc063082a0d42133c26706e91dd61e783c08c4b132c312426786ee099c21b453986ea0dcc25885388ee70454289404b8046012a3b3c2bb04a902f605e8767200516960be85a502f11dae00786dc883b10744ca417182ee05c40bc47678462037405447618d5e153c091460982c218223a2c231015519ce01390528b43168433947418d222502339d0172012) (ReplayFast.packedGroup 6 0x10e411785290a5602dc19181cb132a057c3428088818701ac0278001048a00041698049059e044403a8035098a057c115806f016f10e42428483052d01ae01a84c5000201240af86d7048e175425d8057059e0b4c08881d700ea05040d9806f0c3208ac2f8843880af0004123822c809f0004024804f03ae076c08882d300ae0c8c12280b680af000416981d7006a05cc061800100ae09ec0ca4057898a00040af806f011210e421b822f000e12c413e8203078e09fc24c8389070e1a142c185b2809f000402782cf019d013e0278001009201d408882d30d35013e01a84c50092057c02b806f087210dc05884b102ce013c207841b083201ac33282f7004205e4000815f006a012404480f30392081c25740f38002072c34282d30c8502267c984d11d7101ae0008123003209140be404f816200040278123003209144da8065045602240e7404f806a057c035804f1f1a381c08b83d1084204a2058c035098a057c4b2806e809f057c2688eb71bb618b4027406f80de3e1c2688eb480df132c2668ebe80af00d40af8f9509a23aea01ac0010092057c01a805705b20b3c169806f01f203d40e9870302c203cc0a780b10222075c0bb81931c0a3e2c7b883d3022e085c094419382ee03e4000805700de0b6401a89d10dad05de000805700de0b6401a84ff09bd02c60008057059e00d42c8800101f200d402b82d900de053c0b080f3059e074c38180f5039202c20a7c0f513a21dc2058c001047a0a6c0af8193045607fc15982b704e6156405885d51f161cf47b840b1912e20ac43988651132212444a88390cda053c18c81f50161058607c800100ae0b4c167804900ea044411e811b8356071c0bb404f905e225c027886081e7046c02b80f303a60f9c162815f1c0e380c0b084e083a700d4000805705b201bc07a80f903ba006403481718a02137a094c8590b5a20aa08dc00100ae0b64167803500821c0c07c806f000209144e8905681e7000402b82d3059e01240798111006a0b6407c823d04560acc15a817703ba1c0c051801d01f103ce0b8806f0002015c16c803509be000402b82d305b201bc0a380f900ea075c01a80f303fe13fc27e811b02be04a2079c0f90002015c16982cf0092064c08881d701e5064e11e8275045503ce02b800105b20b4c0378147006a043c0e282e501e6000407c805705a60b3c0248075050617dc23c82bd022103ce01a800100ae0b64037817105ca0b4c0a382c5023603ca07ac4fd09bd03ce0af868501ea20c407981f3106505c60e480568283091c0bb40f59d72049c73440f382ba057c41d80f3106221047c98eb9080203d436787e30c4e162417783cb0282074a07cc06f0002015c16982d9006a05740af80f90e22051c0c9810f05ca3c2c0ea8171038a3934093883b01e61674224883283ab211445183df00e611cc43841938002015c16c806f01f20b140c98034838b1324245828501ee026406b419387ce05740af871113a2043c26f84350aa20f0c1fa875709121b343738e4c82a709d40a941618cb60f0a07cc06f0002015c16982d9028e03e402b82e5006903e602b81c901f1054e11f822a81f301bc000805705a60b3c16c80350092054c07c9103004e09c426f8197022209bc0e2415380de000402b82d3059e0b6401a80490502008c0698193057e054a07cc16101f201bc000805705a60b3c16c80350092126414184790bee065415e81538222084c0a9416180de000402b82d9006a05162a784de81f301bc000805705b20b140ae83ad035203e41f383f908261054208823b02c207840a28e5f1d56423c09388450b3221020b0c83d10d201b4408414582ba07840b081451cc105860ae84771d3e18e479d40f9800206a41d6815d07c603e2037c00100ae0b4c16782d9006a01240ae85450a461494293852103aa0584115806f060a0eb40d48271022207ac07cc0f903c21a1408dc3b30235078672d8f4f08ee3cd2037c057006a148c29285270a4207542a4800105a60b64162871100de0784203811a82c3000402b8225047e015c01a85230a4a149c29081d500020b4c16782d9058a0124088816103d207ac037871083d306540f08217023507860ae815f0d0a3c2a0b0c527040e084c0b041d58002091400082d3059e012411581c70b160acc0888207038b084c08d407583d601d20d4c2830bfd03e641e889b00e621a2037c15d02be3c2c00081e303de082c10480f91c9a03cc03788a30f2a05c2037c15d02be3c2c1f7806f1e06206c1ac817081e72114079883a81f3049c847884501e7165c420409b915222ac30f888280e308bc37f822c80af01c401a8057013603cc0ae815f01f2393478581e3035207bc1a3820b040a17bc25581271d3203fc2808f09098e0cdc08b852306b906a6256800081f3015c079815d02be01c4785800101f212b40f740f9800203e402b80f302ba057c03881e3045e17bc14286811e1e069e3a987810f5103e6079815d02be3c44038c00100ae07b40f5804900e2044413880f880e301c41218000831b3a943168ea883173aac3258ea682eb000411e8271016d05c60ae815f0a6503e611f82268137015c19480350a4e05244e5817101f204940f1815f03de026c1a381d704160824103866502f2164401082f7022e12ac7c44171800204be140822e8137015c09281e302ba)) (q (ReplayFast.packedGroup 6 0x34b20e2c37f0e961d3c837829081cb055402e81c501ca1d3c1a7815b02ae0d241a98341060a000c005800d134e1994691430582aa01740ac828501ae1194072874b20de405c3a7829103f20b2e02e85e302b6055c005800d191e1994671429182b6055c33e80030016003465a86651a65060e02e804b0bc633a46a0867d1aad039602e8155050a05644b980d6814f0c3c0c2405d814e039464d815b02ae0a446af818300c60f141f584f3077e1d4482786651a2607343c4805d1a71060e64d801b0306356a148c0a702aa05640b580251ac60354003827f08ca00241888cea81cb0a4426280a70a9a056c0aa855f02b20394675827f02d6357c1fa83eb05960f0c06b80d50ea6095c0119017201234e40c3807f060a0df2072c2910a9a155407284de8523029c0aa815905f233ac1488d3900460354232831302d6358c39a87690eaa35bc1f6870c8627029c17c8ceb0a9a157c1894291814e0be4675854d0abe05fc14883139abe0fd41f5807f02b605540ab88d311ba03a44864311899a0a5a187d00903f10c2631d8d22860b00ec46242fb8eaa0752170d01703a10b3600a816885971194053816b0b76357a0c1c55b0abe0de40c14297859a10ba0c1c3af030503b61658956814f0b8417d829702aa056400280d301da10c412b800902ae029c118830183521eaa14bc2fb05c205540ab8159052e095c2ef849c852f0a5c06b42fb84320d241a0802b05b60be60aa815702010bbe0ab815908aa15ba176c3eb0e66409c1de42eb80460212173c00d033e1b8a02fc15702b208c402f8a2e85c309fc10c82bc85bb0e941ba42cd80061dba165c1a90e290af62a6832c856f000c25342b18a9a05540ab8555005603fc26d42af87860ab63aa81f48553180c1cd42a793160a963e481e8853f0df4001874e81bf056c0aa866701bd0a6e1f5837c852f10c4052427f8a9a05540ab855509b2040213ec34f06a60b3202ec02300ba001c00f855f0aaa0f72000c0010d1509ee000831284eb00043ec427380021a7a136c0010b4509ae00087308177000405d425980020cca123c00106bd09060008578847f000436a423d8002184a11dc0010c0908e6000901c846b00041fe422580020b82099c0010265085e00086fa84230004489420b80021b92104c00120e1081e0009036813b000404e420580021d620c4c0010311080e00089c6825b0004096420180021d920ffc0010eb907f600087dc83f7000449d41f9800219fa0fbc0010cf507d6000868283e7000434341f1800214720f4c00120a10786000875e83ab000480941d38002158a0e8c001214506a6000909480070004001419980021f420c9c0010f1d05de000908a82eb0004818417380021ed20b0c0010bd9057e1ad815d8abe15541ed414f80021aa2039c15b02aa01ca0a5c00120fd01ce269814b11d601cc46d414b82b6055431b414782860f641d181668287116c22f81668283000432841298582048e10681be823706ac11e84f6822f11842eb40f9850613ac23c40f58c3213bc25d843481e70664103819a81df17dc0d484b509f103ae0d682a2819f05b42ec40c3816e3f942688ee0816f13342658ee880b3106c02c850b07c1026e0ee81ca812308944ce843680d700144cc4057814602a42838122809f13ec2928166809306bc0ca40478dd210b201ac035099a13447ec40359dbe132c7694001806a1314000804902ba013c02b806b016210e4023822b045e0b3c16980912206065415c8111042a026c36080b90d0902460008047045e0b4c167822b00d601240f584a8808f057402b804f008e3ab405b8001006a02c42628439078e01ac14180910136062c1f6884510e2228c036852907f2105440d4047806a134405b800102ba00d402780570162131421c83c700d60a0c140827b04e2095c2328091009234c469a8f551cc2049c05f884510661ae484c86bd062e1b2c3a587cb0e6617a479d8027032e030c16282cf044a19e40778111106a20c417681f104260aa412c87ff0a22011c0e840c3800200d4262815d009e015c0588437012208b441b80eb013e209a05bc06b000209ec138804903d604441678243045902c631a8ead09963a82048c06b00ae0004048827b05024342048c05700d602dc296809103da07ac868802301b200040248475045e0aec19c409180ae01ac05b85490162057401a804f0136024434280c309d24342061c33f0b6902de0a389cb00fa050a058c0b90a1e14c44e5910281373d442688ea680d7015c027803502ba057c38884d11e21015e0af815d009e01ac00082d9006a131408280570162027c21b406b80020b6401a84c5020a015c17d80b70092150c03583250222013c0ae81eb05020a0c3bf82ab041a08440a581970a1e128401386851ea2078404d40b7800208fc02b40b19e22132c782405786da0002027c0010dc2013c000823d00ae02c4159858a8163013c000823d0455015e027834500ae02c40ee8123000208f411582b5003a028a044c02102f5015e000823d023605d2027c0010092013c0448057059e0b4c0888075098e00d4262815f0a0a030a02bc04f0002015c05b40c3886e01ba05bc0cf08d102263708000809f0004370804e80d725ac000404f800201ac02780c3011201d4156827b019e2b42044c03502be01bc061806b009e152401a84c50002) (ReplayFast.packedGroup 6 0x17443f414787da069c1e14143881e0ea41b94111886a14dc21c40ed868a0ae402b40e98996081a06fc3eb01f900ae21a802b04cd03560158538818b00ac0a140a78056051a051c02b0ef9013e015804e810700ac32240538056014a040c02b08b101b6015867880bf00ac10f405d80560792026c02b02cd012e015811080870814108843b00120dd201ec285045d00ee81181e0806f121426b8438805f067401e402b806e00ac2a6855f005e0ac416281c907f2017468580df19e900e617083808063132c1e0402f85de00ba015c031001213cc017854d0aaa0bbc01b84db038e00aa01bc02f05de09fa018c00b0062003464a4031805e00241a7815502ae0d241a9834102b20bbc31d800b1936269c15e805f014500be0ae802f006e00c401c803b018a012c65a84d102c20054021403b807200c401785e3191e00ec0408009000a08040414039807200c401b83cf00260d3c1a483530682013402e8d0b134a019e26580a680bb012c033805d1b4d019e02584cd02c101362a6855509be10dc21d804c80bb13440b0404d8026052a01cc5e3005d00c601b802f0bc6064464e803919da361c26880308073004401c40438c76325201cc63b1a3100de162806c805f05540ab80d507ca00bc00780d5009a00bc02183cd006e06440768c9a806f035401c804b04ae32a401b8d6904be351a01bc15b02ae019c01b80630386001413e404d81aa00bc00983cf00870174053402f81aa012c017834f02b6055c1a08d5b01d20a3c69d825f00720b140b2800900c6327402688f500862872026c15b02ae013402288cc81d303540748d7f03c6012c17c84c5042d03a606a802f069e0d04074802722060a4c13f848705f2001c1c884c500120f9c15740e982b603540ab8d7707d60be426283c30eb6000c00480630016327206fc54d0aaa109426584d901bd03562a683490aaa0d0416d84df0055032e21d8368814f0ab41e0404b819600bc02580a6819700bc05383c502b6055c06a8ccf0e1e0f4406540d5805e029c1e2815b02ae019c64583d1199d031600b803b82b6055c01d40a7805e0314662802f19ba029c0bb40cb8cca322a062c02f018a029c66e40c587821d4c3aa8781005e031401389e1197d03160178cdd0a9a157c1a08cd307f2190c06583ed018a3362065c54d0aaa0e4424384d90056072406f40c582b6055432589910f51029e01784c509a20be465c407380220842036c54d0aaa00ac01c84de80bf03fc08082c5098a017a02ec4c505f1012e66183cd199d00ee0af8062807305540ab80fe806f056c0ab8664806300bc6768161198500be02e804b0bc600bc01b8ce90062350401c8d3b003e158421d8224807300bc01b805d009600c4039815502b20e5c69e802501aa1b242328c9904d61dbc0c1403180e60174025816b05de34f41cb8d3a805f01cc02e804b069e056c1a98159006200bc01980a7118100de02e85e3007200dc01d819f0c76338a01bc07300ba012c2f1854d02b6157c1a9834102b205ac6788cff07f607bc1f781e712f200dc476403b807201742f1815502b201b467880c50076035c232808105d900ee02e85e319ea095c14281871a0e1bd4236876d0075031602e85e319ea132c685406d80ba178c039839302aa0564012836b01aa034c683846504ae061c37987c90bd6342c3258cfe807701742f1842f19e900e601c802500e60e4c2a6855f0ec500e6039805d0bc615340ad815502ae15540ac80cb00da00e401d88bd117e03a446384dd018a18ec68f40c580e601741cb80c480db0174025834f06a601b4053c63b036d01b602e85e30a9a056c0aa81570aaa07cc039815502b200dc494806d014d032e039819f06a60174025834f02c606dc2f1854d02b605540ab8555019600dc0f9c8cb11ae03a426f88e6819701742f1854d02aa055c2aa8159123a24a407484df12b901ce02e80730c76032c00b849d09e608c40e686c9004a347c072c00d0471032e02e804b0c7601cc0728ca11a7a032c68f807f033e00fa072c05d0c76012c0aa8159004a034c12b80e5193232540e2c19f001a000201fc03f04b607da072c07f001605540ac805d004a034c12b80d508ca05ac072863b04ba07140f9906f030507160cf81c484bb05640aa802501aa11940b58d23052e133c69941c584ba061a072c05d0c7601cc02585e302aa05646748cf1191e0b2c671802500fe067c069803f04ae1a8c2f940cb9942004468f407381ca05540ac807304ae035c232837f0e9e156c2a6846b00060174006800f018b18ec1778d1880e7017402580730c76343c00680c508ca0ada062c07300ba012c0e28d4105de34ec31d8d0f001a10d421d840b07de3532039c0c508ca0714065874f06fa0fbc03981c505de367a039c05d00960714062846501961d3c1be83e706f2156c2af835306820ebc0f78072819701742f1854d0aaa1a440c3819f0612137c21c40c5838a0de402e855b0abe0dfc062874f033e1a4480380cb05220ebc17783088523056c0aa890500da2a32065c55b06f21534072849106fe1d3c348900703c6157c17783af019601ca0e2c0e506f2017402585e30ab615340ad815502b21094248846b04ae071467482cb1a0e11b44c6874f0d22401c46f85bc838b0174072804b038a11b46a9829107d616f2148c15b02ae002c0068cb10cca)))) (q (q (q (ReplayFast.packedGroup 6 0x3b621ddc1731dba3ac474e8ed3085a3b447698edd1dbe074480b8ed70776131421c84650fea3b621ddc1d3206a07a43f081d10f023b6432583e90e4a167c2c383ba885b0b0c2168e3e871f0e3c23289fc84f71094058827a837306e474f427b84f63a92218c0150c450e560e984e50ab9051621b81450869056e74f839502b510b613481c482e705cc0e944219d3e1ce4752441984c209a471e4415925a1bc21d9c6c91bbd0cde76384431de904760cf80d984c203ea069c0d3023a036206ac43b019d02862fb85fb01421254081819b066e0ecc06a441187ce147a099c1330c5a0f144d7412984a611843378128863f0c7c4da41b78c1a06dc2c1833d0566028432185f6881f0e941b5439b88c21a74362839b21c9102e0d180fa8813008425e425d804a0972203c43907e217fa172c43905ca08ba146c23305190e76243848108f6114c1e9839100990c3e18790628587122401282c3201d014e013801d00a50e161d2838487330e640adc15b1d4d09d61ce8274880b00ac74e44038f0e0a5a200c399073a38521ffc3ed07d63f9a1fec39314250fee26584d11d890cd61cc83350c5d0fd626583a5003e0dcc1f9c2dd078a10ec1e087770d8d0fc629289d087cb17d42e085fe809f17d4027843886df03143b8405f88a6253c02f836e80d3006c03443df858e0882154c26905510e2e207841707150f7627e850308650bf620d849a834b069426382fd0e8d0f6622a843282d71f941bd800502d5035600280d487ab169c71243d38c5213fc19643cb87ae273a1e4c44f07b10e461d0837506de001420788fa870f009c0424381891a0e1a1bdc3a506f502ae27880aa86470e940c0430d8eb60e02065c48701961aea150c2a10721055e35d848702ae10d2052c0ab061a0292179c22f05e608aa18dc00b001a37b2186c2bb06190b360cf82cc81c70c8c18d833f0676038a1e3c2910a360a9a0c1c20d03050b3e0f582cf0095046e00e811a82af009c0ab43bd88ca0e7a193c32708710236124808c83730fac0dc43b9802e1dca1c0c74313790ad625b838083630ad4357416f82de06c430885fb0142160c1d9c4b30925080610086c8875f0b4c0a9804a854b180c15285e685570aac07f8107032314040c843ab857e19d21d4c4cd09a23ec2181c30303a50e9e0d18a0686f71cec2be4205840a02aa1b2c3cd12f60d9421d839306f50c9e30686570bf60c9c20443a3804e0592098c39903461c6c098428d801a15d2027c4b9009d036e14680da82af13ec1ea815680db0074122806d13690e1600f896085ab007c08a825b020215242988351071642fc8674241879e0902165c2d507090b0600582ca82cf0b040b340ef850603ba053c017014d0b56057861c811b11840464157804e055a073c2d501cd020e00e8082856f0d0415b4061802e018208bc249022d0ade27e82b6810701d4041439b8c1a174c17e866e814317ec29585f681030dcc04080a10c1a152439d43918bfe17dc29d83370a5a12d4026406787a2019a1c6c41307f10e1e23f804c812b025407f43859c760984724438189fa1484026437b8d8a1c2c0504369890e0e2a1b0c91f03a50b9617285fe82cb11e4141816486bf0fa434987f4828b14840a2849886a713341054279851209e40254205840a10d20aac1e702a9080e1e88202813b0e4c04e429f872e0fa414f434f84a6415a0b5c4bb02d50d26010863280c3045403041a7874a15f41d3860f0976069a0a1c3a502850d1e26581768683151c2a784d886730c9402543378a92155c24943338ef615c430a41b78c1a02842c18215036d05960b2822e865b114c21b412984a6130c09a81290bad0cae2fd85f706421b020b2c0f303361ab40b24329822a0d8218fc01f048a01b6036822a863b1b0c20b83e08633008416e408186ea028420c8080852716a41e4858e82870e3c1c6814305250c46013825c845b106406a41cf833a022208dc11b048a0c44116822b061601d40e74317849211e218ac49f04a90c4e17087328623091423a430989a209ea182c52109bd0be618d832501fd0bbe0ee800901360b143c842ed824e088a08dc271023505661f5815906ed0b6e3a690350352002414c42cb80fe16340fc42c3886a0e4437c852309f60f5402642bd8642190a15bc523081e0132158c4bf0c2d0a4e29480d480bb0e94243838f0716001416e805d087102f684c8713017901b618d817d02f60acc036425d8fca23bc1d2852904b902362eb801f030202a411582c3011a1e7a148c60313ba0742147c3ed079e0efa13fc4d102e909f600e864702f605f4106804a826b007409a426b8426022a133c26112d906fe15f81be84bb007c1b98375081e0312082c1010292041212dc11507ee052408040cb886a1314065415b87d2056a100c005040108e61eb82f0843f13544b2421788aa100a102c4f50149080608a877883e7265c23b874b0f92173a0f7c281220507961e881328387107c04740cd819a1e5a0d3c2dd20d6146400282c10f8e1f920c8c52509b1060e160804a82d70eac1ba4149863e05220b3c61b037606fc10684c282cb0bcc18e804a82c3132c0ba415f8e2641bc3f08221085a170c31340a388a6028a0aeca0903d1056e170837c82b30f140ff402b803e1154015415787c61be4291804c82ab1fa409383f080bb148c27d844b009a) (ReplayFast.packedGroup 6 0x25ac071807081eb007422b824d04a603d42eb4197804e066c0cb8257033a0f1a13dc1b3077109662a7825882d7155c0b540ed857e03b20d2c509034906c6007831a818f031c0d8427589821bf2116c00f053d017602e823f034e1204116423f814608fa116c22d000a0e34477422d874a08b44b44273834e0dec49c834d0c2d09be17d81a080bf009c02f425982320d2a082c04d09aa10cc283810484931344103423f8fca23bc229848107220fe202fc90b11de1204137835d07f2104c02f81a6846b1524251422b801637c2112c24f0f3d07ae26681e184121f7c0ba41c5846a1f7c11241bb87d20a420a5c0030eb60f3c3ba89bb029506e60158fdc8273049409c41b785b61bd20d7c3e90e1906861f683be833f1b246ea415587da055200ac01503a504c61f781e7026105de0128084815710ec21380aa828f079c0a3416f83ce1ea205ac2e10a9500461818010811b0a0c0b2822b016a0014171837506ee105c25f83b4802300440bb808c809305bc179822f05a60b3c02483ae81a70a040f580d30c620eac0e040158e9a067a008c015070e0042050c60d014105de015801082c3008c0b240d988e227f2008c01501b210940bb80351dbe004476880811db10046013816100223a720bbc45d02ed062e1f584cb055d05de13d80d882d311b41394161855e104414b415b87da03a207cc28301f208bc05a82d30c22012c16781af09cd04b61f58273025704ac10340d986063a747508ea5019707840e99023206a003c4de4015802a04b204ec25713f100560b0801506061094046ce9f016205da040c3e901d1005600a80d9011a058421280810376043c0b4809d03420744804871b0196056c12c84cb08760e442d88b110316159c72385a71c89062e76485a71d95027674d8ea71d4a068c04e80fb06d6097c71c41699d463bdc779800d02a7132c105408d81b205840408015011a0e7475183991d3d02361ce84251d46068c0588ead011a278407d90c504ae054c1178287058a0d8a0b0c01506060cb20aec227090e1aec21a83f108960f92040c081002a03640ae81690736062c12c843b02c20f141bb80090c45062e0c582191dd1067e81a82988317103c0c5819f04be0fd41468efc833f0fd47674169810200542128ead01620fd40bb8e9e82bb020400a80d902ba0e740b4418b87ea392a0b4c4251d5a02c475483f51d3e3a94753819308de0b1401e8e3882bb023400a403987d200e2040c01501b20cb40ae802b1d8a020477881d103d2074c80b8713206a0e0c721840f03723b82040c0811dc20e940db415d802a0e7419640b5865608ba040ceed03a2074c80b90351dde0fa41be87370726378c00d8080802b00540ae80b501b2062c74e8edf1daa3b040d081e103a207a4382900920de159c4fe8e3f08ca032c768835704ae17ec30089a081970dac06583930ae5057605a8015084a03640b48e9d006a3b7c76a81e920de0744804835713fa095c23285ff0c920574162822e82d300540b4839d084a02c411f8ea882d300541ce84251d5a02c40ea90c50492025c16286270c561cfc10440b5802a03640c58e9d016a3b040b48edb04660b9a0b4c1691dbd062e00a845d04f505a60e981d50eda431412c89fd0876119436286570c561924312415b9d9e161472540cb86b2123c2e8401581b2005474e8ed301963b540d0815b1d8203ec12b825f1c7e1324245840682b7005405a40cb9da63a7405a8ec103e21bac0cf800d038a05a412f82331c7e0b2476d40b5873a3a7200ac015016a3bac13a8eec816b005406c84311d460a4c0ad401581b202d47508eed073a3b1400a80cb06463bc2065c9e10316074a05ac0d9016a032a164c48b064d02d6164839d059a0f341ca8ec3002a074c0f081e9016a1394856871308760d942648ee707063902166c39d1dc63b240f0904f066e3bec11982cc866f074c3a68ef9077a1fd2164c4870591032e75280cb03c2408c21043238466078482782cc8527121c14942c9886a044421d83fd06d10a4e21c8435022227441b489c90a920eda008c01107650a4609881d081970f3400780ca83171cb4272836482631e042d040d981b204b61818e98823b119426283d881b303641818eaa81b304b40c580d90592047414981f10e2e0cdc0d0832303d241bc0e890090262071413384191d9a00941488393071d0a4e00f81f10e2e0c8c26581e920de0744804819f038a26e4149841904ba3b0a191cecf08863bf208ec11d08c21a741e28160823b047476742df82c21f7c12c42c9873a062a149c46d06c21f042144131838a09840e88ec702623b0a0c6c6ed08aa43041aa84350902137a06cc12d031606341ce82931dd63b140d080d8852700ac096418d831a00ac770821985b6074a0dcc01f05310636015819f01f609a412e8e42831704b475683bb03163a8c0c68e9b04c2102a0c6cea3011a3aa40f4872f0432132c4f090c50e5a180c6728ce11d4a06340c9899b052618942e282df0c9a193c21e843f0e520b220c5cead03160c8c0dc418b9d5a06340f487e1031618920d3c51920d6069c4af43bb825a0cb6750835b08090c16229894f065a0f4c182439d83e21bac0cf800d038a28b40b44227873a253a096c1731d3a3ac41dd8edf09963b740f081f1209e1a440cf800d038a05a44dc825704623b0411382c5025a)) (q (ReplayFast.packedGroup 6 0x11bc7974081821602047288f2f07d23c9c26580df0d020abc3a9901720120df40dd8f010066281a0ddc10304ee078c09284aa8103042c0dd8e55010239820ddc3e903e6099478281e704c206ec79e42658206008c0f18007003609920f9c3e903e6006c0038023052e020478882611e910a5e14b84cb02821f7c10442998d2e10ec0ac429787d23c4416d826303ce04c437a807903f200b450341f385d60a5c0f9813103a10a5e0888de904c237ca14ac00b055d07ce0888de88217042c01c8f471e8a0fa40f9426584ca37c2149c3e90331042e10880090522001c011810b02d305a40408f5485230a4472a410b9e8e3d140858f048523397c3958e60851b0b1c373403b801e0e5c0e8901706fe26dc01d4287855a0a3a085c6f7021605ba140c0391ca109de23280db1e4e11b47964273824a11941d642698a2e0aec18a4265801601fc38e81f884c7099484687490ea60a620afc15f0ead05be1f7816e84c30fbc0f38334849b119485f422388ca0f9c85f421788060aba0aac4cb02a908064a181b10421068e130821700820c0c10082231e8a068c2078e5504be0932130c21700820c0c10082231e8a068c2078e5504be3d1c004800b12d20b746f883d70a060a1c1c08011217e0adc16a41a380820c0c10b82011e7a068c07d825f02ee3952111c0410606085c1118261049b0c3c7a04223840201041818217044600244b483c5033e3d02111c26108163cf210bc04106063c141c3820180820c0c0b98f2682730b0409c82ae834f0b440e5419f8dee14d40d0419387da1a5a000c001131e0c020c6c04b03da01f20abc7170e8105561e881748297068c3464019803241ea090c013029504761e7827e8223002c108410d8e2607a2038c2b10afd0106015804100da084403881b0820b0e841e540718422002403884550dda43040c684350a2e0f5c15a4087824e1344111407180e201b40204071928608440298087004a01c435d8105098a0044006878d05da013a038c2110082250c0438025021a01c4008410d80a600343c6804f02aa0472073c2c50325023e007810c80bf0b1404d404f801e3ca2020c1210082085c16184870422002421a81570d76114402f80e7022227441b485490a4a013c2ff857b022605ec047809f124a010424386bb086a017c4e885250bfe095c161821704220164052800f021a0a1c0cb405f8082055c090821705860844004810500b2017c0078633021904860208217042205cc0d3805d0362010416184870242055c35d8053020a004426f85250bfe095c0cf41a7801a3cba0cfc2870ad639ea082c487086a113435d82c30422002408a84d7020a067c1008063083e0da20cfc4870499065e0058dde83130984071c0fb131e27e202fc00f001637f2020c21100121ac4020405d801e00347894053801a0a32020c21100a6010473a80090016003c6e98e710dda065c1e2827f1c790106029805f042200240c4804101c601740f8869105023a2c1d38e9281c70a040078e7e80830624020805300be0844004819f00ba069c07186731cd9038e339800906660f2422282951cde399c7328e6b0c5a180c5e486ed032e038c165419f8422098c013800f033d098e0078e628313014c108802b00b3003c0058dd480a7014c02f8211001201647e4800b001e384c7cf8455032e19cc18c86c3060a3d9c7dc839305523f1a02cc05300be084400480590312098c02e82691f6e068c0a88fc284d309a436c80fa84c7014c1088263001e3e72131c05900a609a4108800f0ad63e6a0c4c0530422003c015810c80b3014c02f82110012062413183c900ba069c222833304e609dc33980091ebe3d8c056862d03d2180c39789150b8e115437680590e8909de3398f6484e719cc7ae42638422250c0078f5683130844339800b1bf504360058e0880a7014c02f810d0421050e005800f1c3d0436004863280a700ac02940f58016381a02ec14301460172029c0530422029400789431ee90296007800b1c41014e02f80530422002c0078f731286387a029c263050e0844005800f00a602943398eb0814b077405240539c3637f4325805301ea38641528e1c814b0294139405f8422017c006878d1cc200240058dd10dda065c1e2827f0021017e108805f021a003478e8f231e420fb40f384150fd10436086825f0311065e22a856d0a2e13d421a41898012115421a8465017a07a2086c00d021a04de0078f2e821b0034086811d801e3cb2086c00f001a097c79483ed0c96043202fc211023a04dc1818eff1e3a3c8c790805f07da069c78c81891e3e078c0cb4137801a3c4c148801304ed0476108829306060a5c7888f511eaa017c0d38f491ea608ec08e8136852f08440048297215e3c3a14bc00904c6001c01380a31e163c3432582a5070a3c1a149c00d010e0a46013828d801e3c02143c127058e134429f42818032077413085a484e70934178423f803207742d241cf8a82073c304412382f6048c0be403b80760d9a0e7c231039d089e12582a280f70fb403d40a58902005c003825b022a0e2417480a4834f08fc113416b87da079c20a86f680bb01740d3816b217e104c139424d87ba0e2c1ed40bb854e3a4405d8e96833739fc1538e7c82bb3a3c1538e8c81cf057414940e3878a09fa038c071022a1b84071407181ce0b6403840e385b2) (ReplayFast.packedGroup 6 0x2fc058404387a209fa016c011008600b406980d9003e03cc061801505be06247f140c3802a030a06cc17f0111034e0168043002205fc04480b1003e03e406c81d105be402407782671ff2034c7fb40ef9fe205ac7f940d982fe02c4044801f01de07a4069906f1f863eb406c81551ce6111c70840f983a207c4804878101f203f413383a7200103f60ab8ffc81f33f147dc83ed0c0d022600f86e1048a022400c80ed024502c62618135016208340df402d8086004401680f302fe04a400f80f9002a0b7c7f040f9803e034c00a82df1fbd03ce00f80151fd2074480483a71fdd03be7da8fc1014f079c0a5402d802205fc094831f0086007c01680a7010e03bc7d78e2f07a218cc0ff86611d0d03be0bf80a7063e007c0698fad0692074c81a80ef0e6e0f9c1ac8e8481df05dc6eb40a7863e1a5408284470032029c4c18547091a044c0b385fa805b0c7c07781d10692084484680f307da079c0a8802d00f103ce0bb8e9481df3ee40a581e71f89010e021801081d3002c31140db80161b72069c1e902a21cbc0ce817b02f208c40e6813280d71a5400c81dd0366027c289404380860c7c03540bb85ae012a035c01f0176005400f80c305be07a40e88713201208440058e2303ba416c17781e300d5030e0748fa08177007c05d80910692007c4b483c504ba07fc1f68e848177007c4b483c5012207fc1f68fac80870c7c021801f002a07c47f2800303c2030c0058e2b03ba02ea021c01f12d209741e2804312d20f1416e843b03d218cc0ff906f1d120f9c126842a80870e947d88043044607fa05fc461030204d411b82530af606942ed40bb84f605e201fc00b007d02de00781968163094c20440ad802e145a04cc0051e0900e60da82268067151411a40118422004401980051e0a00e4798822b088e39540568f4103ce0fb432a89e0806700140198f1102b63c2a027c2ad034100ce0198211009e056c09b40338066021c7a881e707da05dc73089e1042202b432a409189960fcc4b44087803e0b7a024c3ed052900ce01c8f3b02b63cd2013c0db0012062a008c02b008200e4013400580220014019808707460122019c02b00230044043810306060104013c1731e49004608180050506004418180ef07463cc2008c303000a0244212803300220e8c7924011884a00cc1418165045e009c00783171e6e0b642208f3b01320042048c425010f02c41818039000a02dc7988f391e6a3c9400783531d3e024416c878b012e021a05bc201016302c41818039000a0e1c79a809107da3ce4798878b01fa3cea058c303007202c47988f35016e08ea058c01101760f8c1f383030162081a05dc465000a0c44013830301a602fc12b8271017613bc08b40bf804e440c31880f30382072415c8228817702ec36480be8177395c05d8e5e817f08f4093822b017e1afc35a40ef85ca120c141822f08f203e415e831701dd02362008e1880930a0c024808c81a7009c00281ef0122034a002c00502070c0c01c40db87d60a62057c3eb0e6d02161f5812b0625020603f8e2c80cf0fa40ff405d8a4205c2002c30300ba040c04080051e620214007800b1e4a019c6f7408586060174057830300ba001479881f50eaa082c0d084c521823c941e68f32800b0c0c02e8f150102008c72980051e760214007800b1e4a37bc06d81d2810b054c0574081815e0214792800f0d920202081c30300ba3cec78a8e9f058e134408580231ca6049c08190b8821701741818f3b1d3e13443648def052a040e1f680ae80bb0c0c02081031e2e3c8c2658027042e00240f0805c8207250c08180270346132c04281b1042d040e1818df91ea2002c001875b004e0a3c0428f2e81ef005c28b87670ad903a614e80e881cf005c23081810ada089428b40a388ae0812033c115002e028c03340df89b2154427e835081b7132c36790350eda0a341e086c700220f1421d856d0a2e0dc415d879e81a30f3c7e6403f80fe00fa057c0391e6902867cb8e0b04823e8a038c0710b010266001830681230b64097408784da3cda040c2871bdd01ee28084d8807b1b2416c896b06da024402d84d7019900e601e83eb00723ca40fe8f4a80cf1154134904a807b04b40194039805600ce01c83e9016a00cc01ccf4107d603a47a84033810200e47938f1301be0fa47288f2f0e56132c796868102c21d4c3ad8f01202e4024503837d0066000a01cc08100723d1c78b803d1caa019c7828087002225ac12b81b720c5019e1bc80b9007a3d1c0338283011a02844b5822f1e7e3d0c05880e680cf39541f48f4706f23d1424b84770c9618f461f801105b20aaa01ec3e91e8e0de405c80671e0a079c03d8f45050a00f44b580b1021e034203dc16f028e1ec426280b10d66150c092807a80cf008c1f480070012006c6f8819904e60b0201cc03900ce39841f484cb052a374400d8099078a050204cc37706e610ec1c983310d8d019e0b48067015e0a144b580b1050a25ac008803d058a03dc00f83e9035e42e43a9835f024a405c232837d01ae0e4c04c8374815f3c8c77f84cb04c21a0478c81310ea5019e1bc8067015e02340b08283014239841178e5d0996039c72c40af9e46393c08184cb03c616ec2558465024a036a033c2910046001c004801b052611b47aa8f4d00ce37da040c081015e08641408f2681bf))) (q (q (ReplayFast.packedGroup 6 0x454014803300d100de014802d006e04f4062823907ae005c08a806303b2070c3f340378052416c0038115010205242a48037007b19943808694806f001c014905b01020b440168461004e00cc01b8255007a0ca201bc017022a0d3428940338052001c82d81c7010100b6014905b004e02b42b682bb005a030413a803d01ce1b0c0ef80f6805b02b42b682bb0052416c0018007022a016c08082d105ae0d04025808903b20f141eb80610e020bf40638947032a09bc02340298052001c01b4029805a00a40038115002e02b4194803303b2077c025824f0a2a12942314033815a0bc4048850307b500b6014811501c200b4168804b0112076404883db09fa1b240608100805b016c06086c880530b5c016400780b211342288455002e0454019804d0122077402c844d08a2005c22a8115012600cc0268091039a01040038029012a0ca411880e50021025607080c100b60bd40ec80ba8127005c0028059089a114422a8115006601340ee809180c2106c1784059802e001c013809100b20454056839f0192028a048c11503ba1994178802b043e138a01ec0c1022a005c28986af067e16da013c03d004d022608a801700c6083c1784081822a005c1fb805b0a4e13642a784fb015a03041a14027822a0b640a6805b0a4e136427d84fd0ada0bc412181d9004d016600b80f7093e15b201cc0590d5d00260408f7d00823e1401c8009001e3dc416f8f94807302047be804100723e12040c08104323dc2040cf8f07da07f47c5403980723e3a03cc245003101ae1e68f8080bf155c30b867680bb0084376845504b20c7202cc2bb057e05ea024ce2b008238c2009ce0700263dd2023c3031e1500e60a98f94806f005c08a803301be096a01ac3d101a1009e16c896b0da60ce2012c62d09da07a2000c06d000200940138041000600d47cb8f9f1d820fac1244035804e0094000804100a23b0c7d483091f490096013800100820074001817f014e001c0148025003a010400380290c8e00d414e804b05ae04ec08384c5040d009e013805902fe009c0b9801d0072048c1188003000201040f88717006e3f541ef8ed08073009c0b980d90006000401c8041006e03a470a4039803a07740358513086e017421a4037810a0002013c00100820074001817f014e001c0148027004b0d3401c824b01c2009404583b1008d009e0018173000205fc020801d000e00a43238035004e012a01ac0a705ee010405c80d9076200da013c003014e000400e817f0082001c01482d7006a04ec024810701fe131426b85fd07d616ec1e184650ea64024013819d02f6027c21a40598b5e024a023c17b089a114415982f7008e01342d980b90845011e242813d01ad00de00e80a703ae05e413582150846087c2068037009900d602082d7000e00a424584c9051604ec04a80d6805f115c2618135043a020406782ff0b2100060368000804b007412580c28003000400c82310d2a06740b980a70136000c01a802f088e009201ac1511f35009632c8003047e097c012402f800602240f8868d0e2e078c02f8220804b39e473e8e3f0b2a3a02000c647000605cc00e8001004a3e647ec8e171da601fc00582c703f215dc350823100ae05ec06e802e804b000c03c800302e6000401a801d000607c40e9821101c6009410486d10eda02dc118821b015610ba012c1f104221c5c05283df016d00060018173003a011c7cc8e1700b23f2c8298025000239da02cc00302e63f5c0e99035015d011e0239053004a0162023c04700b3000c03c81d3003a000c31980590351023e1f583ed1f9d011e0018173008e02267cf83471f2d011e0e9876d03e21c5c00e80030c8e055c0718257011205f40bd819d012209f40c180e1015210ec215846501ae04f432185f9008d0226323801d0462092c044822100960b14047409b83e21c5c00c82310d2a067434681e301360b1411081511f59029e0ee801d00c20ee41098178810f021c02b4093803a092c076817a80f70a84197810701fe197403d409185ae05fc34680fb03c6095c00380290276041c07f8191065d023e0eb8a3302f1022609d82d7020e03fc280809309b2148406b40878ec20c2a040c457069d01e6047821080a30fac05a40499f9a3f4c7e78e1507a2067a023c1430db900fe23e89db0cd100b609d805a804f061c0c2825703c60cba00fc00b1c55000e015817f01a602c40698163005a007c0bf8003004e00547ee80891f5618cc0bb8e82804f034c0b1802d0006021c7fd80a71ffd000e00180d3063e058c016801f1f563fd41f681e7004e01ac18c81590371009e00f8e2d0102002c03c81cf04c63a0c12e8fdc8007034c0b1802d003e000c34a806b033a0c640ac81511fd5000e069864700720c7c06c804b02c600b400f800305ae009c01f80471ffe0fb40058138808f02447f584cb009100fe71a80911c4d009e0698163005a009a001c0d3063e058c016801f00060f143b889690876009c7f681931fd5009e01f802701b63efa01fc0271c69000e069831f02c600b40778003039a053a001c01f0e8e08c40bc819d001600fc03f81a903ee000c1c986f50e2a1a9c3b786c3140e014421d8fbb008e3be2077ce331c1e38d46f2847d09960b1c0af40d983ae06cc4e140d386060042061c0e1015102fe1e282368003097c00580008163) (ReplayFast.packedGroup 5 0x12c0f682890166065419090f280170014004808300420024002801d00ea022c011833b067a00bc00580eb02fa021c18581cd00ba04242d980850082004c007801b0242389a00dc04101720f3418686ab002e01541f68e28802738547e68fd503ca3f42005c0050042002419e802f03da0094011801d008201d400d800b00ba0b5c0b6819504ae0c9414482f9020e004c04f84c5010a074c0f48435040e0284272846507fe02f40ae89870335006e015808500350096002811b0011008682980048037010400d83ed011e38a4772811d1fdd005e17b8017004200d403f89088043389c1ea8e28803707543aa8041084a07fc01a8de10aa6012200bc2f7183600d471383cd1c29001600280088027004c0d68071083a017c4ca401380361adc20e8676801700dc329804a8013002c013800906060262004c00b004e3e0c004802500cd002e00483470025002606980290016009c0048163006201ac00781f50eaa06847c1400b804200b40148017004e380400580331f0100b60138f830043004c01082de802f008401381dd0d2a0414380801700c900a601481111bfd00a601483031e0500a600980030059009e0208029007604b40158f6e803706ac0134013802601047bf803f04323dd2009cf870026006c7888021007a07ac75f401b8026006c10c8f7e8037006c0398e068037006c009cf751f0e004c00182471d7d004e1ad8013042100fe1168f92807b3e347c980031c0e03d4019c3d1009d006e0018ebf00823e1c00d800d002204140378033088e1a547378701024e03c4332401b80360712018c009002201b43b58f5f079a07ec3aa800f009e00c47c9400980123dd401e806d00a500f60208f6b02a63dba004c03d1d6201040048f6a807b000c0208f6b1eda37f40aa8f7480133dd40048f6c802f0f1400b40338d961b34019403783b6069a019c7690eae00fa004c3031e023d5c2ca80090cb205546fe402d9d663de40198f7d006e0b14163802c806f00cc7be802f1eee00dc3f184c304a604d426886270c5600646ff83d101aa1b6a01bd0350eda172c01f8f688067134401984e10fc640d43b683c1078a0f347b486ed007e3dda019c2c71eb201e40218dfe805b025c7ac4029805200ac7b4402981963de2013c6b70afd005e0018016804b0f140358f6b0ee210ec7c083d11c02006405f82311f0e0094004401780de05d2003c10d0441000e0038115005200b422f8037020213642a4803d005200b42308027000e00dc02d811502021314162843b002e000c0028011001200cc1e283c10ea21d5c3aa87190fc2011c11986df0b923e043168f86808f3d7c2708f668067)) (q (ReplayFast.packedGroup 3 0x5c0138557007202a421d801503a600943b686c7003e06a2013c3e106dd005e05c802703a607fc00b874d0d6606a414d807700a20114046402782e6023a011c009000a19cc03a8647010609e40f6807d05ae01ea010c005003600748758005003a006c0108023001201d40c640259fbe388c7ee82031fb5008e1a280e100ad008600480050cbe001400d801d0c8e021a00dc005048a002c125800900ea094402581ed0ce6006c14e8013040e0b5c32984c502da041c0de8195027e033200dc005001201d41258251009607b4118801b039605b404e819480370b140034013853a081c1fd83a91d9d003e004800500ea) (q (ReplayFast.packedGroup 2 0xc00080108007001400e800900ea002c0ee80030cb201e433986ef0a26047c00a82310496027c02581ed0396003c03e82c5028a001c009401580320012005c009000a01d4010808b0ce6007400d80eb0016008c041865f02f607b416b82ab0b6601f4829830b031e04641978125027e03ac00e817d039a) (ReplayFast.packedGroup 0 0x211001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30845 : (runProg 6 (evenMask 217) (s30845,get4 s30845 0) p30845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h7 h9 h37 h50 h51 h57 h68 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u71 := (R u7 Z300 7)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s30845 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R (R Z7851 u119 119) u125 125),(R u1 Z6 1)⟩,⟨(R u32 Z1219 32),Z5076,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5748,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,Z6964,Z3052,Z3052⟩⟩,⟨⟨(R u7 Z356 7),Z4521,(R u7 Z356 7),(R u7 Z356 7)⟩,⟨Z1400,Z5265,Z1400,Z1400⟩,⟨Z2226,Z5930,Z2226,Z2226⟩,⟨Z3320,(R Z7361 u125 125),Z3320,Z3320⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4860,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5390,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z6336 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,Z7491,Z3531,Z3531⟩⟩,⟨⟨(R Z957 u3 3),Z4975,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6556 u119 119),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3760,(R Z7613 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5137,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),Z5805,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7000 u125 125),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z505 74),Z4641,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1419 32),Z5298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6066,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,Z7404,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z715 74),Z4910,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1602 96),Z5459,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z6368,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3575,Z7520,Z3575,Z3575⟩⟩,⟨⟨Z993,Z5001,Z993,Z993⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6640 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3813,Z7698,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4237,Z247,Z247⟩,⟨Z1338,Z5183,Z1338,Z1338⟩,⟨Z2144,Z5828,Z2144,Z2144⟩,⟨(R (R Z3206 u118 118) u125 125),Z7298,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z543,Z4735,Z543,Z543⟩,⟨(R u96 Z1457 96),Z5336,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6250,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3432,Z7434,Z3432,Z3432⟩⟩,⟨⟨(R Z771 u71 71),Z4933,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u96 Z1646 96),Z5504,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),Z6422,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3639,(R Z7548 u119 119),Z3639,Z3639⟩⟩,⟨⟨(R Z1041 u68 68),Z5029,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5700,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2962,(R Z6692 u119 119),Z2962,Z2962⟩,⟨Z3842,(R Z7727 u119 119),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4361,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1375,Z5202,Z1375,Z1375⟩,⟨(R u74 Z2182 74),Z5856,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7319 u125 125),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u74 Z594 74),Z4779,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1521 32),Z5360,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6293,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3465,Z7454,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4949,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5557,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6500,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3675,(R Z7584 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R Z1147 u118 118),Z5057,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5726,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z3006,Z6937,Z3006,Z3006⟩,⟨Z3870,Z7779,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,⟨(R u96 Z1235 96),Z5082,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5765,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,Z6982,Z3077,Z3077⟩⟩,⟨⟨Z395,Z4549,Z395,Z395⟩,⟨Z1404,Z5269,Z1404,Z1404⟩,⟨Z2230,(R Z5951 u125 125),Z2230,Z2230⟩,⟨Z3324,(R Z7382 u125 125),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4868,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5396,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6344,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3539,(R Z7496 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4979,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1809,Z5624,Z1809,Z1809⟩,⟨Z2749,(R Z6568 u125 125),Z2749,Z2749⟩,⟨Z3764,(R (R Z7623 u118 118) u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4129,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5145,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5810,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7005 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4685,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5306,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z6082 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3375,Z7408,Z3375,Z3375⟩⟩,⟨⟨Z736,Z4921,Z736,Z736⟩,⟨(R u96 Z1606 96),Z5476,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R Z6388 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3596,(R Z7527 u119 119),Z3596,Z3596⟩⟩,⟨⟨Z1016,Z5007,Z1016,Z1016⟩,⟨Z1856,Z5671,Z1856,Z1856⟩,⟨Z2852,(R Z6652 u125 125),Z2852,Z2852⟩,⟨Z3820,(R Z7704 u125 125),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z262,Z4277,Z262,Z262⟩,⟨(R u74 Z1343 74),Z5188,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2162 u10 10),Z5832,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3211,Z7305,Z3211,Z3211⟩⟩,⟨⟨Z547,Z4751,Z547,Z547⟩,⟨(R Z1487 u21 21),Z5344,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2307,Z6268,Z2307,Z2307⟩,⟨Z3443,(R Z7439 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R Z775 u71 71),Z4937,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1650 96),Z5526,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6432 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3645,(R Z7556 u125 125),Z3645,Z3645⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5033,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u37 Z1927 37),Z5705,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6704,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3855,(R Z7732 u125 125),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4397,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨Z2197,Z5862,Z2197,Z2197⟩,⟨Z3264,(R Z7328 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z622,Z4803,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5366,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3495,(R Z7460 u125 125),Z3495,Z3495⟩⟩,⟨⟨(R Z907 u50 50),Z4956,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5565,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2646,(R Z6514 u118 118),Z2646,Z2646⟩,⟨Z3701,Z7588,Z3701,Z3701⟩⟩,⟨⟨(R Z1170 u21 21),Z5063,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1989 37),Z5731,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6946,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3875,(R Z7786 u125 125),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4025,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1242 96),Z5087,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5779,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3087,(R Z6988 u119 119),Z3087,Z3087⟩⟩,⟨⟨(R Z405 u68 68),Z4601,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1408,Z5274,Z1408,Z1408⟩,⟨Z2236,Z6043,Z2236,Z2236⟩,⟨Z3328,(R Z7392 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z695,Z4899,Z695,Z695⟩,⟨(R u32 Z1578 32),Z5408,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6357,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3557,(R Z7500 u125 125),Z3557,Z3557⟩⟩,⟨⟨Z979,Z4991,Z979,Z979⟩,⟨(R (R Z1817 u97 97) u115 115),Z5645,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6584 u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3771,(R Z7628 u119 119),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4193,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨Z2110,Z5814,Z2110,Z2110⟩,⟨Z3167,(R Z7021 u125 125),Z3167,Z3167⟩⟩,⟨⟨Z518,Z4701,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5317,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6094,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z7413,Z3385,Z3385⟩⟩,⟨⟨Z740,Z4925,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5484,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),(R Z6397 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3616,Z7532,Z3616,Z3616⟩⟩,⟨⟨Z1024,Z5015,Z1024,Z1024⟩,⟨(R Z1867 u68 68),Z5683,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6668,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3824,(R Z7717 u125 125),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4301,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u74 Z1350 74),Z5194,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),Z5837,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3225,Z7310,Z3225,Z3225⟩⟩,⟨⟨Z558,Z4758,Z558,Z558⟩,⟨(R u85 Z1500 85),Z5349,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u37 Z2315 37),(R Z6276 u118 118),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3449,Z7444,Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4941,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5543,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6440,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3661,(R (R Z7563 u119 119) u125 125),Z3661,Z3661⟩⟩,⟨⟨(R Z1116 u21 21),Z5042,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1934 37),Z5711,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2991,Z6918,Z2991,Z2991⟩,⟨Z3860,Z7738,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4417,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1388,Z5237,Z1388,Z1388⟩,⟨Z2205,Z5866,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7343,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4828,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5370,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6314,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,Z7471,Z3501,Z3501⟩⟩,⟨⟨Z923,Z4967,Z923,Z923⟩,⟨(R Z1760 u97 97),Z5577,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6520 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3708,Z7594,Z3708,Z3708⟩⟩,⟨⟨Z1201,Z5068,Z1201,Z1201⟩,⟨(R u7 Z1997 7),Z5739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3035,Z6952,Z3035,Z3035⟩,⟨Z3879,(R Z7819 u119 119),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5122,Z1254,Z1254⟩,⟨(R u112 Z2070 112),Z5788,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3103,Z6995,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z501 74),Z4617,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1412,Z5287,Z1412,Z1412⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨Z3337,Z7398,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z704 74),Z4903,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1582 32),Z5415,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),Z6362,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4996,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u4 Z1828 4),Z5653,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2796,(R Z6600 u125 125),Z2796,Z2796⟩,⟨Z3794,Z7690,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4217,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1331 u10 10),Z5164,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5824,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3181,Z7293,Z3181,Z3181⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4721,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5328,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3425,(R Z7419 u119 119),Z3425,Z3425⟩⟩,⟨⟨Z747,Z4929,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5499,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2459 48),Z6406,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3620,Z7537,Z3620,Z3620⟩⟩,⟨⟨Z1037,Z5019,Z1037,Z1037⟩,⟨(R u37 Z1873 37),Z5696,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2892 u118 118),(R Z6680 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3829,(R Z7722 u125 125),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z288,Z4333,Z288,Z288⟩,⟨Z1363,Z5198,Z1363,Z1363⟩,⟨Z2176,Z5852,Z2176,Z2176⟩,⟨Z3235,(R Z7315 u118 118),Z3235,Z3235⟩⟩,⟨⟨(R Z562 u73 73),Z4773,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u85 Z1509 85),Z5356,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R (R Z2342 u101 101) u125 125),Z6286,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3455,(R Z7449 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4945,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5547,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6448 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3668,Z7579,Z3668,Z3668⟩⟩,⟨⟨(R u85 Z1124 85),Z5052,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨(R (R Z2997 u114 114) u121 121),Z6932,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3866,(R Z7753 u125 125),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),Z4481,(R u7 (R (R Z323 u3 3) u5 5) 7),(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,⟨Z1395,Z5255,Z1395,Z1395⟩,⟨Z2210,Z5871,Z2210,Z2210⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7357 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z648,Z4846,Z648,Z648⟩,⟨(R u96 Z1556 96),Z5379,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6328,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,(R (R Z7479 u118 118) u119 119),Z3512,Z3512⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4971,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨Z2673,Z6544,Z2673,Z2673⟩,⟨Z3733,(R Z7600 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z5744,(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨(R Z3048 u121 121),(R Z6958 u125 125),(R Z3048 u121 121),(R Z3048 u121 121)⟩,⟨Z3885,Z7830,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3989,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u32 Z1221 32),Z5077,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5752,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,(R Z6966 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u7 (R u4 Z359 4) 7),Z4529,(R u7 (R u4 Z359 4) 7),(R u7 (R u4 Z359 4) 7)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨Z2227,(R Z5934 u118 118),Z2227,Z2227⟩,⟨Z3321,(R Z7378 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z668 u69 69),Z4861,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1561 96),Z5391,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6338,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,Z7492,Z3533,Z3533⟩⟩,⟨⟨(R Z958 u51 51),Z4976,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1796,Z5610,Z1796,Z1796⟩,⟨(R (R Z2678 u114 114) u115 115),Z6560,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3761,(R Z7614 u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5138,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2079,Z5806,Z2079,Z2079⟩,⟨Z3121,Z7002,Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4645,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5303,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6074,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,Z7405,Z3357,Z3357⟩⟩,⟨⟨Z721,Z4911,Z721,Z721⟩,⟨(R u96 Z1603 96),Z5466,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z6374,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3577,(R Z7521 u125 125),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z999 4),Z5002,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R (R Z2813 u51 51) u53 53),Z6644,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3814,Z7699,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z258,Z4245,Z258,Z258⟩,⟨(R u74 Z1339 74),Z5184,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2158 u10 10),Z5829,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3207 u125 125),Z7300,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z544,Z4741,Z544,Z544⟩,⟨(R u96 Z1458 96),Z5337,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6254,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3433,Z7435,Z3433,Z3433⟩⟩,⟨⟨(R Z772 u71 71),Z4934,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u96 Z1647 96),Z5505,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z6424,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3641,Z7549,Z3641,Z3641⟩⟩,⟨⟨(R u85 Z1070 85),Z5030,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5702,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2965,(R Z6696 u119 119),Z2965,Z2965⟩,⟨Z3847,(R Z7728 u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4377,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨Z2183,Z5858,Z2183,Z2183⟩,⟨(R Z3260 u125 125),Z7322,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z616 u68 68),Z4789,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1522 32),Z5362,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2347 u101 101) u125 125),Z6294,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3467,(R Z7456 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z883,Z4950,Z883,Z883⟩,⟨(R Z1734 u33 33),Z5560,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6506,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3677,Z7585,Z3677,Z3677⟩⟩,⟨⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R (R Z1975 u101 101) u118 118),Z5727,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z3009,Z6939,Z3009,Z3009⟩,⟨Z3871,Z7780,Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4005,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1236 96),Z5083,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5767,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,Z6983,Z3078,Z3078⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z4569,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1405,Z5270,Z1405,Z1405⟩,⟨Z2231,Z6038,Z2231,Z2231⟩,⟨Z3325,Z7386,Z3325,Z3325⟩⟩,⟨⟨(R Z692 u10 10),Z4875,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1575 32),Z5397,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z6346 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3540,(R Z7497 u119 119),Z3540,Z3540⟩⟩,⟨⟨Z967,Z4981,Z967,Z967⟩,⟨(R (R Z1812 u97 97) u115 115),Z5630,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2750,Z6576,Z2750,Z2750⟩,⟨Z3765,(R Z7624 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4153,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5146,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5811,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R Z7008 u125 125),Z3158,Z3158⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4689,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5308,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z6084 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,Z7409,Z3380,Z3380⟩⟩,⟨⟨Z737,Z4922,Z737,Z737⟩,⟨(R u96 Z1607 96),Z5478,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z6392,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3613,Z7528,Z3613,Z3613⟩⟩,⟨⟨Z1017,Z5012,Z1017,Z1017⟩,⟨Z1858,Z5678,Z1858,Z1858⟩,⟨Z2864,(R Z6656 u118 118),Z2864,Z2864⟩,⟨Z3821,(R Z7713 u118 118),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z263,Z4281,Z263,Z263⟩,⟨(R u74 Z1347 74),Z5189,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2164,Z5833,Z2164,Z2164⟩,⟨Z3222,(R Z7306 u125 125),Z3222,Z3222⟩⟩,⟨⟨Z548,Z4752,Z548,Z548⟩,⟨(R Z1488 u21 21),Z5345,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u37 Z2312 37),Z6270,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3445,(R Z7440 u119 119),Z3445,Z3445⟩⟩,⟨⟨Z777,Z4938,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5529,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6433 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3647,(R (R Z7557 u118 118) u119 119),Z3647,Z3647⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5034,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1929 37),Z5706,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2984,(R Z6708 u125 125),Z2984,Z2984⟩,⟨Z3856,Z7734,Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z299,Z4401,Z299,Z299⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨Z2202,Z5863,Z2202,Z2202⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7329,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z628,Z4816,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5367,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6306,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3496,Z7468,Z3496,Z3496⟩⟩,⟨⟨(R Z908 u50 50),Z4958,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨Z2647,(R Z6516 u118 118),Z2647,Z2647⟩,⟨Z3703,Z7590,Z3703,Z3703⟩⟩,⟨⟨(R u85 Z1175 85),Z5064,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R u7 Z1990 7) 37),Z5733,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6948,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3876,(R (R Z7787 u118 118) u119 119),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4029,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1244 96),Z5092,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5784,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3092,(R Z6991 u125 125),Z3092,Z3092⟩⟩,⟨⟨(R u74 Z497 74),Z4605,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1409,Z5275,Z1409,Z1409⟩,⟨Z2237,Z6044,Z2237,Z2237⟩,⟨Z3331,(R Z7393 u119 119),Z3331,Z3331⟩⟩,⟨⟨(R Z697 u10 10),Z4900,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1579 32),Z5409,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),Z6358,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3559,Z7512,Z3559,Z3559⟩⟩,⟨⟨(R Z983 u81 81),Z4992,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6588 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3773,(R (R Z7629 u119 119) u125 125),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4197,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1316,Z5154,Z1316,Z1316⟩,⟨(R (R Z2131 u73 73) u97 97),Z5815,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3175,(R Z7028 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z519,Z4705,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5319,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6096,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,Z7414,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z741 7),Z4926,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R u32 Z1628 32),Z5487,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R Z6398 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,(R Z7534 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z1028,Z5016,Z1028,Z1028⟩,⟨(R Z1868 u68 68),Z5684,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6670 u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3826,(R Z7718 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4305,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u74 Z1353 74),Z5195,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,Z5843,Z2170,Z2170⟩,⟨Z3228,Z7311,Z3228,Z3228⟩⟩,⟨⟨(R Z559 u73 73),Z4760,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u85 Z1503 85),Z5351,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2318,(R Z6278 u119 119),Z2318,Z2318⟩,⟨Z3451,Z7446,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5544,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6442,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3663,(R Z7565 u125 125),Z3663,Z3663⟩⟩,⟨⟨(R Z1117 u21 21),Z5044,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R (R Z2993 u114 114) u121 121),Z6921,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3861,Z7739,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4433,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨Z2206,Z5867,Z2206,Z2206⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7349 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4839,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6316,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,(R Z7475 u119 119),Z3503,Z3503⟩⟩,⟨⟨Z926,Z4968,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u114 114),Z5580,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6528,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3710,Z7595,Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5741,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3044,Z6953,Z3044,Z3044⟩,⟨Z3880,Z7821,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1255,Z5128,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z5792,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3104,(R Z6997 u119 119),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z502 74),Z4625,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1413,Z5288,Z1413,Z1413⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3339,Z7400,Z3339,Z3339⟩⟩,⟨⟨Z705,Z4904,Z705,Z705⟩,⟨(R u96 Z1599 96),Z5416,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),Z6363,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,(R Z7517 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4997,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1832,Z5658,Z1832,Z1832⟩,⟨Z2797,Z6632,Z2797,Z2797⟩,⟨Z3795,(R Z7693 u119 119),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4221,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1333 u10 10),Z5171,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,Z5825,Z2136,Z2136⟩,⟨Z3182,Z7294,Z3182,Z3182⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4729,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5330,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6236,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3427,Z7420,Z3427,Z3427⟩⟩,⟨⟨Z762,Z4930,Z762,Z762⟩,⟨(R u96 Z1643 96),Z5500,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6410,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3632,(R Z7538 u125 125),Z3632,Z3632⟩⟩,⟨⟨(R Z1038 u68 68),Z5020,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5697,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2946,(R Z6684 u118 118),Z2946,Z2946⟩,⟨Z3830,(R (R Z7723 u118 118) u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z289,Z4337,Z289,Z289⟩,⟨Z1368,Z5199,Z1368,Z1368⟩,⟨(R u74 Z2177 74),Z5853,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3236,(R Z7316 u119 119),Z3236,Z3236⟩⟩,⟨⟨(R Z564 u73 73),Z4774,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R Z1515 u125 125),Z5357,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R Z2343 u101 101),Z6288,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3456,Z7450,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4946,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5548,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z6494,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3670,Z7581,Z3670,Z3670⟩⟩,⟨⟨(R u85 Z1126 85),Z5053,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5720,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R Z2998 u114 114),Z6933,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3867,Z7776,Z3867,Z3867⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z4493,(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨Z2217,Z5872,Z2217,Z2217⟩,⟨Z3317,(R Z7358 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z654,Z4848,Z654,Z654⟩,⟨(R u96 Z1557 96),Z5380,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z6330 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3527,(R Z7480 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4972,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5586,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2674,Z6548,Z2674,Z2674⟩,⟨Z3756,(R Z7601 u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1215 32),Z5073,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u71 71) u119 119),Z5745,(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6960,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z3886,(R (R Z7836 u118 118) u125 125),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1229 96),Z5078,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5760,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3073,Z6968,Z3073,Z3073⟩⟩,⟨⟨(R u7 (R u4 Z360 4) 7),Z4533,(R u7 (R u4 Z360 4) 7),(R u7 (R u4 Z360 4) 7)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨Z2228,Z5942,Z2228,Z2228⟩,⟨Z3322,(R Z7379 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4862,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1572,Z5393,Z1572,Z1572⟩,⟨(R u112 Z2386 112),Z6340,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3536,Z7494,Z3536,Z3536⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4977,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1798,Z5611,Z1798,Z1798⟩,⟨(R Z2680 u114 114),Z6564,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3762,Z7615,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1281,Z5143,Z1281,Z1281⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨(R (R Z3126 u53 53) u57 57),Z7003,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4673,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5304,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z6076,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,(R Z7406 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z724,Z4913,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5467,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z6380,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3589,Z7522,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z1005 4),Z5004,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1847,Z5668,Z1847,Z1847⟩,⟨Z2840,Z6648,Z2840,Z2840⟩,⟨Z3816,(R Z7700 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z260,Z4249,Z260,Z260⟩,⟨(R u74 Z1341 74),Z5185,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2159 u10 10),Z5830,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7302 u118 118),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z545,Z4743,Z545,Z545⟩,⟨Z1466,Z5340,Z1466,Z1466⟩,⟨Z2295,Z6258,Z2295,Z2295⟩,⟨Z3434,Z7437,Z3434,Z3434⟩⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5508,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6428,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3642,Z7550,Z3642,Z3642⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5031,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6698 u119 119) u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3852,(R (R Z7729 u119 119) u125 125),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4385,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1377,Z5205,Z1377,Z1377⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R (R Z3261 u119 119) u125 125),Z7326,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5363,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,Z6295,Z2348,Z2348⟩,⟨Z3488,(R Z7457 u119 119),Z3488,Z3488⟩⟩,⟨⟨Z894,Z4951,Z894,Z894⟩,⟨(R (R Z1735 u33 33) u50 50),Z5561,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2628,Z6508,Z2628,Z2628⟩,⟨Z3697,Z7586,Z3697,Z3697⟩⟩,⟨⟨(R u7 Z1165 7),Z5060,(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨(R Z1976 u118 118),Z5728,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3018,(R Z6941 u118 118),Z3018,Z3018⟩,⟨Z3873,(R Z7781 u125 125),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4013,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1238 96),Z5085,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5771,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3080,Z6986,Z3080,Z3080⟩⟩,⟨⟨(R Z403 u71 71),Z4581,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1406,Z5271,Z1406,Z1406⟩,⟨Z2232,Z6040,Z2232,Z2232⟩,⟨Z3326,(R Z7389 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z693 u10 10),Z4878,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1576 32),Z5403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),(R Z6348 u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3553,Z7498,Z3553,Z3553⟩⟩,⟨⟨Z968,Z4983,Z968,Z968⟩,⟨(R (R Z1814 u97 97) u115 115),Z5643,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2754,Z6580,Z2754,Z2754⟩,⟨Z3767,(R (R Z7626 u118 118) u125 125),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4169,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5147,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5812,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3163,(R Z7017 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z511 74),Z4693,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1431 32),Z5309,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z6088 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3382,(R Z7410 u125 125),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z738 7),Z4923,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u96 Z1608 96),Z5480,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z6394,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3614,Z7529,Z3614,Z3614⟩⟩,⟨⟨Z1019,Z5013,Z1019,Z1019⟩,⟨Z1865,Z5679,Z1865,Z1865⟩,⟨Z2865,(R Z6660 u119 119),Z2865,Z2865⟩,⟨Z3822,(R Z7714 u119 119),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z265,Z4289,Z265,Z265⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨(R u74 Z2166 74),Z5834,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3223,Z7307,Z3223,Z3223⟩⟩,⟨⟨Z555,Z4756,Z555,Z555⟩,⟨Z1489,Z5346,Z1489,Z1489⟩,⟨(R u37 Z2313 37),Z6272,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3446,Z7441,Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4939,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5541,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R Z6434 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3649,(R Z7559 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1095,Z5035,Z1095,Z1095⟩,⟨(R u37 Z1930 37),Z5707,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2985,(R Z6710 u125 125),Z2985,Z2985⟩,⟨Z3858,(R Z7736 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4405,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1382,Z5225,Z1382,Z1382⟩,⟨Z2203,Z5864,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7330,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,Z4818,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5368,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6310,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3498,(R Z7469 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z920,Z4960,Z920,Z920⟩,⟨Z1753,Z5574,Z1753,Z1753⟩,⟨Z2648,(R Z6517 u119 119),Z2648,Z2648⟩,⟨Z3704,(R Z7592 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u85 Z1185 85),Z5066,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 (R u7 Z1993 7) 37),Z5734,(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨Z3031,Z6949,Z3031,Z3031⟩,⟨Z3877,(R (R Z7790 u118 118) u125 125),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5785,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3099,Z6992,Z3099,Z3099⟩⟩,⟨⟨(R u74 Z498 74),Z4609,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1410,Z5280,Z1410,Z1410⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨Z3333,(R (R Z7394 u119 119) u125 125),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z702 74),Z4901,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1580 32),Z5413,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),Z6359,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3560,Z7513,Z3560,Z3560⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4994,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1821,Z5649,Z1821,Z1821⟩,⟨(R (R Z2759 u50 50) u53 53),Z6592,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3774,(R Z7631 u125 125),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4201,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1328 u10 10),Z5156,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5816,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3176,(R (R Z7030 u118 118) u125 125),Z3176,Z3176⟩⟩,⟨⟨Z522,Z4713,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5323,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z6098 u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3422,Z7416,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z742 7),Z4927,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u32 Z1632 32),Z5489,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),(R Z6399 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,(R Z7535 u119 119),Z3618,Z3618⟩⟩,⟨⟨Z1030,Z5017,Z1030,Z1030⟩,⟨(R Z1869 u68 68),Z5686,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6672 u125 125),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3827,Z7720,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4313,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1355,Z5196,Z1355,Z1355⟩,⟨(R u74 Z2171 74),Z5845,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3233,Z7313,Z3233,Z3233⟩⟩,⟨⟨(R Z560 u73 73),Z4763,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1504,Z5353,Z1504,Z1504⟩,⟨Z2328,(R Z6280 u119 119),Z2328,Z2328⟩,⟨Z3452,Z7447,Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4943,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5545,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6444,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3665,(R Z7566 u125 125),Z3665,Z3665⟩⟩,⟨⟨Z1121,Z5046,Z1121,Z1121⟩,⟨Z1950,Z5713,Z1950,Z1950⟩,⟨(R (R Z2994 u114 114) u121 121),Z6922,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3863,(R Z7740 u125 125),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),Z4449,(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨Z2208,Z5869,Z2208,Z2208⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7352 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4840,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5375,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6322,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,Z7476,Z3505,Z3505⟩⟩,⟨⟨(R Z930 u81 81),Z4969,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5581,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2671,(R Z6532 u125 125),Z2671,Z2671⟩,⟨Z3715,(R Z7596 u125 125),Z3715,Z3715⟩⟩,⟨⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5742,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6956,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3881,(R (R Z7823 u118 118) u119 119),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4065,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1275 u9 9),Z5129,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2073 112),Z5797,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,Z6998,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z503 74),Z4629,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1414 32),Z5291,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,Z6062,Z2242,Z2242⟩,⟨Z3341,Z7401,Z3341,Z3341⟩⟩,⟨⟨Z706,Z4905,Z706,Z706⟩,⟨(R u96 Z1600 96),Z5417,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z6364,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3572,(R Z7518 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z989,Z4999,Z989,Z989⟩,⟨(R u4 Z1834 4),Z5661,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2807,(R Z6636 u118 118),Z2807,Z2807⟩,⟨Z3800,Z7695,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4229,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨Z2139,Z5826,Z2139,Z2139⟩,⟨Z3184,Z7296,Z3184,Z3184⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4733,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5332,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6238,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3428,Z7421,Z3428,Z3428⟩⟩,⟨⟨Z763,Z4931,Z763,Z763⟩,⟨(R u96 Z1644 96),Z5501,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2463 48),Z6414,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3633,Z7546,Z3633,Z3633⟩⟩,⟨⟨(R Z1039 u68 68),Z5021,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5698,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2958,(R (R Z6686 u118 118) u125 125),Z2958,Z2958⟩,⟨Z3831,(R Z7725 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z292,Z4349,Z292,Z292⟩,⟨Z1372,Z5200,Z1372,Z1372⟩,⟨Z2179,Z5854,Z2179,Z2179⟩,⟨Z3256,Z7317,Z3256,Z3256⟩⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨Z1519,Z5358,Z1519,Z1519⟩,⟨(R Z2344 u125 125),(R Z6290 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3460,Z7451,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4947,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5551,Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z6496,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3671,Z7582,Z3671,Z3671⟩⟩,⟨⟨(R u85 Z1127 85),Z5055,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1972 u101 101),Z5723,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2999,Z6935,Z2999,Z2999⟩,⟨Z3868,(R Z7777 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z353,Z4505,Z353,Z353⟩,⟨Z1398,Z5258,Z1398,Z1398⟩,⟨Z2219,Z5914,Z2219,Z2219⟩,⟨Z3318,Z7359,Z3318,Z3318⟩⟩,⟨⟨Z660,Z4849,Z660,Z660⟩,⟨(R u96 Z1558 96),Z5381,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6332 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R Z7487 u125 125),Z3528,Z3528⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4973,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5588,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6552 u118 118),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3758,Z7602,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1216 32),Z5074,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),Z5746,(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨(R Z3050 u115 115),Z6961,(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3977,(R Z7842 u125 125),Z3977,Z3977⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3997,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1232 96),Z5080,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5764,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,(R Z6970 u125 125),Z3075,Z3075⟩⟩,⟨⟨(R u4 Z372 4),Z4537,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1403,Z5268,Z1403,Z1403⟩,⟨Z2229,(R Z5950 u125 125),Z2229,Z2229⟩,⟨Z3323,Z7380,Z3323,Z3323⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4865,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5394,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),Z6342,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3538,Z7495,Z3538,Z3538⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4978,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1800,Z5612,Z1800,Z1800⟩,⟨Z2748,(R Z6566 u125 125),Z2748,Z2748⟩,⟨Z3763,(R Z7617 u125 125),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5144,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,Z5809,Z2084,Z2084⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7004 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4677,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5305,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z6078,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3372,(R Z7407 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z735 7),Z4916,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u96 Z1605 96),Z5470,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),(R Z6384 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3591,Z7524,Z3591,Z3591⟩⟩,⟨⟨Z1011,Z5006,Z1011,Z1011⟩,⟨Z1852,Z5669,Z1852,Z1852⟩,⟨Z2841,(R Z6650 u125 125),Z2841,Z2841⟩,⟨Z3818,(R Z7701 u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z261,Z4269,Z261,Z261⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨(R Z2161 u10 10),Z5831,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3210 u118 118),(R Z7303 u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z546,Z4746,Z546,Z546⟩,⟨Z1485,Z5342,Z1485,Z1485⟩,⟨(R u37 Z2303 37),Z6260,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3437,Z7438,Z3437,Z3437⟩⟩,⟨⟨(R Z774 u71 71),Z4936,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1649 96),Z5511,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6430 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3644,(R Z7551 u125 125),Z3644,Z3644⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5032,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u37 Z1925 37),Z5704,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6700 u119 119) u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3854,(R Z7731 u125 125),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4389,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨Z2193,Z5860,Z2193,Z2193⟩,⟨(R Z3262 u119 119),(R Z7327 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z621,Z4794,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5365,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z6296,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3489,Z7458,Z3489,Z3489⟩⟩,⟨⟨(R Z906 u50 50),Z4952,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5563,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2645,Z6512,Z2645,Z2645⟩,⟨Z3699,(R Z7587 u125 125),Z3699,Z3699⟩⟩,⟨⟨(R u7 Z1167 7),Z5061,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),Z6944,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3874,(R Z7783 u119 119),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4017,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1241 96),Z5086,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5776,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3086,(R Z6987 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z4589,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1407,Z5272,Z1407,Z1407⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨Z3327,(R Z7390 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z694 u10 10),Z4882,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1577 32),Z5405,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3555,Z7499,Z3555,Z3555⟩⟩,⟨⟨Z970,Z4985,Z970,Z970⟩,⟨(R (R Z1815 u97 97) u115 115),Z5644,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6582 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3769,(R Z7627 u119 119),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4181,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5151,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5813,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3166,Z7019,Z3166,Z3166⟩⟩,⟨⟨Z512,Z4697,Z512,Z512⟩,⟨(R u32 Z1432 32),Z5312,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6092,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z739 7),Z4924,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1624,Z5482,Z1624,Z1624⟩,⟨(R u112 Z2435 112),Z6396,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3615,(R Z7530 u125 125),Z3615,Z3615⟩⟩,⟨⟨Z1022,Z5014,Z1022,Z1022⟩,⟨(R Z1866 u68 68),Z5681,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2866,Z6664,Z2866,Z2866⟩,⟨Z3823,Z7715,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z267,Z4293,Z267,Z267⟩,⟨(R u74 Z1349 74),Z5193,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2167,Z5836,Z2167,Z2167⟩,⟨Z3224,Z7309,Z3224,Z3224⟩⟩,⟨⟨Z557,Z4757,Z557,Z557⟩,⟨(R u85 Z1497 85),Z5347,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2314,(R Z6274 u118 118),Z2314,Z2314⟩,⟨Z3447,(R Z7443 u125 125),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4940,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5542,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6436 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3651,(R Z7562 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z1114,Z5036,Z1114,Z1114⟩,⟨(R u37 Z1931 37),Z5710,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2988,(R Z6712 u125 125),Z2988,Z2988⟩,⟨Z3859,(R Z7737 u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4413,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,Z5230,Z1384,Z1384⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7331 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4821,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5369,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6312,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R Z7470 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z921,Z4966,Z921,Z921⟩,⟨(R (R Z1759 u97 97) u114 114),Z5576,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6518 u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3706,(R Z7593 u119 119),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5067,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u7 Z1996 7),Z5738,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3032,Z6950,Z3032,Z3032⟩,⟨Z3878,(R (R Z7793 u119 119) u125 125),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4037,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1247 96),Z5105,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z5787,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3101,Z6994,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z499 74),Z4613,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1411,Z5284,Z1411,Z1411⟩,⟨Z2239,Z6048,Z2239,Z2239⟩,⟨Z3335,(R Z7396 u125 125),Z3335,Z3335⟩⟩,⟨⟨(R u74 Z703 74),Z4902,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1581 32),Z5414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z6360,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3561,Z7515,Z3561,Z3561⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4995,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u4 Z1822 4),Z5652,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2795,Z6596,Z2795,Z2795⟩,⟨Z3793,Z7688,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4209,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1330 u10 10),Z5160,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5823,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3177,(R Z7036 u125 125),Z3177,Z3177⟩⟩,⟨⟨Z531,Z4717,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5327,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z6100 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3424,(R Z7418 u118 118),Z3424,Z3424⟩⟩,⟨⟨Z743,Z4928,Z743,Z743⟩,⟨(R u32 Z1635 32),Z5494,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2457 48),(R Z6400 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3619,Z7536,Z3619,Z3619⟩⟩,⟨⟨(R Z1036 u68 68),Z5018,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1870 u68 68),Z5692,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2891 u119 119),(R (R Z6676 u118 118) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3828,Z7721,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z287,Z4325,Z287,Z287⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u74 Z2172 74),Z5849,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3234,Z7314,Z3234,Z3234⟩⟩,⟨⟨(R Z561 u73 73),Z4768,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u85 Z1506 85),Z5355,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3454,(R Z7448 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4944,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5546,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6446 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3666,Z7578,Z3666,Z3666⟩⟩,⟨⟨(R u85 Z1122 85),Z5047,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨(R (R Z2996 u114 114) u121 121),Z6925,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3864,(R Z7749 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z4477,(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2209,Z5870,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7355,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z647,Z4843,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5377,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6324,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3506,(R Z7478 u125 125),Z3506,Z3506⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4970,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5582,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2672,Z6534,Z2672,Z2672⟩,⟨Z3716,Z7598,Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z5743,(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6957,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3882,(R Z7828 u119 119),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4077,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5133,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z5801,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,Z6999,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z504 74),Z4633,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z5293,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z6064,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,Z7402,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z714 74),Z4907,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1601 96),Z5453,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z6366,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3574,Z7519,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z992 4),Z5000,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u4 Z1837 4),Z5665,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6638 u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3810,(R Z7696 u125 125),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4233,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u74 Z1336 74),Z5179,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2142,Z5827,Z2142,Z2142⟩,⟨(R (R Z3205 u118 118) u125 125),Z7297,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4734,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5334,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6242,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3430,(R Z7422 u125 125),Z3430,Z3430⟩⟩,⟨⟨Z766,Z4932,Z766,Z766⟩,⟨(R u96 Z1645 96),Z5503,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6416,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3635,(R Z7547 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R Z1040 u68 68),Z5028,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5699,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2959,(R (R Z6688 u118 118) u125 125),Z2959,Z2959⟩,⟨Z3832,(R (R Z7726 u118 118) u125 125),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z293,Z4353,Z293,Z293⟩,⟨Z1374,Z5201,Z1374,Z1374⟩,⟨(R u74 Z2180 74),Z5855,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7318,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R Z588 u10 10),Z4778,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1520 32),Z5359,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6292 u125 125),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3462,(R Z7452 u125 125),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4948,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5554,Z1730,Z1730⟩,⟨(R u112 Z2485 112),Z6498,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3672,(R Z7583 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R u85 Z1129 85),Z5056,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5724,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z3005,Z6936,Z3005,Z3005⟩,⟨Z3869,(R Z7778 u119 119),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z354 4) 7),Z4509,(R u7 (R u4 Z354 4) 7),(R u7 (R u4 Z354 4) 7)⟩,⟨Z1399,Z5263,Z1399,Z1399⟩,⟨Z2223,Z5926,Z2223,Z2223⟩,⟨Z3319,Z7360,Z3319,Z3319⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4854,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5389,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z6334 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3530,Z7490,Z3530,Z3530⟩⟩,⟨⟨Z936,Z4974,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5597,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6554 u119 119),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3759,(R Z7604 u125 125),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1218 32),Z5075,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5747,Z2030,Z2030⟩,⟨(R (R Z3051 u115 115) u121 121),Z6962,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z3981,(R (R (R Z7845 u118 118) u119 119) u125 125),Z3981,Z3981⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30845 ok30845)
