import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18912 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7896107275837910876200) (lf 2113540) (lf 2113540)) (node (lf 16980091067) (lf 10066509838) (lf 16980091067) (lf 16980091067)) (lf 1925349) (lf 3539297)) (node (node (lf 13745439023113) (lf 9298140900131284402234) (lf 13745439023113) (lf 13745439023113)) (node (lf 179226167328839) (lf 90170020102166) (lf 179226167328839) (lf 179226167328839)) (lf 1957999) (lf 7895918115857467949080)) (node (node (lf 127005338443943) (lf 141297176494100) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107619411) (lf 945846089620799524) (lf 6107619411) (lf 6107619411)) (lf 115457138711701987074490430) (lf 7822347312344609701912)) (node (node (lf 12483739828) (lf 141303082745930) (lf 12483739828) (lf 12483739828)) (node (lf 6241869909) (lf 127557442535506) (lf 6241869909) (lf 6241869909)) (lf 3326245) (lf 6862945487022662680606))) (node (node (node (lf 1417361) (lf 9371729710346070769708) (lf 1417361) (lf 1417361)) (node (lf 12819325087) (lf 14093533198) (lf 12819325087) (lf 12819325087)) (lf 16040911047) (lf 3408249)) (node (node (lf 51129237069845) (lf 9372081006510169096264) (lf 51129237069845) (lf 51129237069845)) (node (lf 114912455614661) (lf 115454224187418) (lf 114912455614661) (lf 114912455614661)) (lf 140203773255855) (lf 8043537104443686584344)) (node (node (lf 128104984289445) (lf 141300398063642) (lf 128104984289445) (lf 128104984289445)) (node (lf 117112149942421) (lf 115459861659686) (lf 117112149942421) (lf 117112149942421)) (lf 3219847) (lf 6420178592157042720796)) (node (node (lf 12148056213) (lf 17248911468) (lf 12148056213) (lf 12148056213)) (lf 14832803997) (lf 3440941) (lf 8043591150937750011934))) (node (node (node (lf 10035389090458612408334) (lf 7600959373956556062766) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564861) (lf 9932324884) (lf 1564861) (lf 1564861)) (lf 136904835670185) (lf 3408255)) (node (node (lf 104464343359638) (lf 9298276019115222040654) (lf 104464343359638) (lf 104464343359638)) (node (lf 12249052440094493458500) (lf 966682) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16980582581) (lf 8855220865286147522584)) (node (node (lf 11068532865974057410596) (lf 141298250989604) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 999917878962176198) (lf 127551268519978) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293449) (lf 6862963500321660567580)) (node (node (lf 3825639449) (lf 129749620047880) (lf 3825639449) (lf 3825639449)) (lf 14967070879) (lf 3227973) (lf 9298059819944828796958))) (node (node (node (lf 116560313417877) (lf 9372080992216517935150) (lf 116560313417877) (lf 116560313417877)) (node (lf 46734412161093) (lf 882786895791685652) (lf 46734412161093) (lf 46734412161093)) (lf 1639378441399271468) (lf 6198808653873847435288)) (node (node (lf 1315079681179164676) (lf 141300532297736) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130856783577295) (lf 8781532974780047196196) (lf 130856783577295) (lf 130856783577295)) (lf 7986667575) (lf 9371765728147973521432)) (node (node (lf 1071961176731410598) (lf 141303216980010) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564368585) (lf 13288161350) (lf 14564368585) (lf 14564368585)) (lf 3473689) (lf 8043681221830785957916)) (node (node (lf 1414164371881811994) (lf 107760058925064) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1827037) (lf 3391821) (lf 7379481348182792060968)))) (node (node (node (node (lf 2483200005) (lf 8855355982071061905448) (lf 2483200005) (lf 2483200005)) (node (lf 16980091037) (lf 11006148622) (lf 16980091037) (lf 16980091037)) (lf 1908965) (lf 3244397)) (node (node (lf 828750302635278484) (lf 8855355999663247949896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1035945575865450695) (lf 108861718052886) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 69826438094895) (lf 9297870665461944008728)) (node (node (lf 126456052433063) (lf 1157532866306408468) (lf 126456052433063) (lf 126456052433063)) (node (lf 14631469267) (lf 1071946879187402788) (lf 14631469267) (lf 14631469267)) (lf 2105473) (lf 9150512885654113337368)) (node (node (lf 1482805) (lf 2105418) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 14093828178) (lf 6241820749) (lf 6241820749)) (lf 3260711) (lf 8043537107742221467678))) (node (node (node (lf 1679533) (lf 9150485875051465343020) (lf 1679533) (lf 1679533)) (node (lf 17114325175) (lf 15972810766) (lf 17114325175) (lf 17114325175)) (lf 66528037642313) (lf 3539321)) (node (node (lf 10478164998020239958036) (lf 8855392030659290234956) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128107668906183) (lf 13153894426) (lf 128107668906183) (lf 128107668906183)) (lf 9372026984762097385646) (lf 9371702677753190219800)) (node (node (lf 1044936280432255142) (lf 2105370) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1761367) (lf 11141038118) (lf 1761367) (lf 1761367)) (lf 3285391) (lf 7526983236581629083676)) (node (node (lf 34638307581975) (lf 2105462) (lf 34638307581975) (lf 34638307581975)) (lf 6376087639) (lf 3424565) (lf 7822257243650597011486))) (node (node (node (lf 1220629) (lf 8855337970971087274030) (lf 1220629) (lf 1220629)) (node (lf 2105535) (lf 7748371182666264117268) (lf 2105535) (lf 2105535)) (lf 9150666052579047833768) (lf 3539327)) (node (node (lf 1318945) (lf 9150666042126304673878) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 7748380198661611896868) (lf 1695823) (lf 1695823)) (lf 138555109966036) (lf 6715425574329711493144)) (node (node (lf 130304812884133) (lf 141298384584742) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777753) (lf 130849803452458) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 8043564128240474112028)) (node (node (lf 8120639513) (lf 891802890870751240) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 3211591) (lf 8855364983772758523934))) (node (node (node (lf 47832447000599) (lf 9372080995515052818484) (lf 47832447000599) (lf 47832447000599)) (node (lf 1459212463857246212) (lf 8781596016378737475604) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 130307900154029) (lf 7600761203478323494936)) (node (node (lf 98967590600869) (lf 1318920) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436465169) (lf 7748524313849688014884) (lf 5436465169) (lf 5436465169)) (lf 13872528070709319761976) (lf 8043618169236979400728)) (node (node (lf 130854635823270) (lf 107762944655428) (lf 130854635823270) (lf 130854635823270)) (node (lf 14564270233) (lf 130855172161606) (lf 14564270233) (lf 14564270233)) (lf 3244315) (lf 8043735265026314502172)) (node (node (lf 4094124077) (lf 7919452168) (lf 4094124077) (lf 4094124077)) (lf 1826977) (lf 3391829) (lf 9150368779262130241576)))) (node (node (node (node (lf 22541129293829) (lf 9150548923247225389096) (lf 22541129293829) (lf 22541129293829)) (node (lf 8523341883) (lf 1062957271447273486) (lf 8523341883) (lf 8523341883)) (lf 15906676933) (lf 3309935)) (node (node (lf 32437673631771) (lf 9371873840927309676616) (lf 32437673631771) (lf 32437673631771)) (node (lf 126458200178887) (lf 129752439291926) (lf 126458200178887) (lf 126458200178887)) (lf 132507192058031) (lf 6641584554839210524696)) (node (node (lf 57727112241189) (lf 1157554856539291668) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762089264516544363790356) (lf 91264431505446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1056881) (lf 8043744270026546003992)) (node (node (lf 12416622757) (lf 1157554862176436328) (lf 12416622757) (lf 12416622757)) (node (lf 6241755165) (lf 15838658668) (lf 6241755165) (lf 6241755165)) (lf 3506473) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 8855364991469339918380) (lf 25840603766799) (lf 25840603766799)) (node (lf 9371806279240076607646) (lf 747678904554307604) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1621357445551554600) (lf 3391869)) (node (node (lf 17044242358287) (lf 9150666036628746534988) (lf 17044242358287) (lf 17044242358287)) (node (lf 1044953874766045382) (lf 115456640434202) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 111225898279995991730552880) (lf 6715398552731947221016)) (node (node (lf 163830319906859) (lf 1157532867380150308) (lf 163830319906859) (lf 163830319906859)) (node (lf 65427317907479) (lf 13153894442) (lf 65427317907479) (lf 65427317907479)) (lf 3350935) (lf 8043492070646436053020)) (node (node (lf 12416639127) (lf 114696) (lf 12416639127) (lf 12416639127)) (lf 8523604055) (lf 3408193) (lf 9297996769550045495326))) (node (node (node (lf 99516339658901) (lf 8043708253324154880046) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515697) (lf 747678904822841364) (lf 1515697) (lf 1515697)) (lf 1941613) (lf 6862900443329807499280)) (node (node (lf 1319071) (lf 9372026973210245202010) (lf 1319071) (lf 1319071)) (node (lf 61028197523471) (lf 891802890870800420) (lf 61028197523471) (lf 61028197523471)) (lf 138553767657652) (lf 6863008534118911098904)) (node (node (lf 25841409253391) (lf 107762944606250) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385241) (lf 107760058974276) (lf 5973385241) (lf 5973385241)) (lf 3490065) (lf 7379535384781250838556)) (node (node (lf 16711622839) (lf 1071946878649925640) (lf 16711622839) (lf 16711622839)) (lf 1056863) (lf 3342663) (lf 8043744273325080887326))) (node (node (node (lf 1252047979033067543) (lf 9372080996614564446262) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 116561924391109) (lf 9933078548) (lf 116561924391109) (lf 116561924391109)) (lf 132507057627309) (lf 6420178589958019465240)) (node (node (lf 125356406571173) (lf 141298250317838) (lf 125356406571173) (lf 125356406571173)) (node (lf 7583965201) (lf 108862657576996) (lf 7583965201) (lf 7583965201)) (lf 1711438235534327868) (lf 7896107267041817853976)) (node (node (lf 3288670225) (lf 13154656324) (lf 3288670225) (lf 3288670225)) (node (lf 52232909905995) (lf 14093533258) (lf 52232909905995) (lf 52232909905995)) (lf 3440925) (lf 9298140883638609985564)) (node (node (lf 4094074909) (lf 14093533192) (lf 4094074909) (lf 4094074909)) (lf 1810593) (lf 3359067) (lf 7600878305864728363048)))) (node (node (node (node (lf 40134926082057) (lf 9372062974519473537064) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341871) (lf 108859570569230) (lf 8523341871) (lf 8523341871)) (lf 15369543845) (lf 3457393)) (node (node (lf 1270046982769180699) (lf 9298239987019668127816) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 40136939708425) (lf 90167872618522) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485263) (lf 7527028270378879615000)) (node (node (lf 97318121824421) (lf 141297311465494) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311307530389) (lf 107763280150566) (lf 119311307530389) (lf 119311307530389)) (lf 2105585) (lf 9372062965723380514840)) (node (node (lf 12148056213) (lf 17248878696) (lf 12148056213) (lf 12148056213)) (lf 16980353243) (lf 3309867) (lf 7600842271570151194654))) (node (node (node (lf 1216014783430770703) (lf 9372080991117006307372) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1056829) (lf 81368826724372) (lf 1056829) (lf 1056829)) (lf 128108474212521) (lf 3506557)) (node (node (lf 52231030431771) (lf 9372062994310682837068) (lf 52231030431771) (lf 52231030431771)) (node (lf 181425459003467) (lf 129750291808282) (lf 181425459003467) (lf 181425459003467)) (lf 9445818464106941382832) (lf 7600842268271616311320)) (node (node (lf 26941055131685) (lf 1157540563961659428) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748119) (lf 7919452202) (lf 119311441748119) (lf 119311441748119)) (lf 3514795) (lf 9371657643955939688476)) (node (node (lf 1515577) (lf 9932275720) (lf 1515577) (lf 1515577)) (lf 8523603999) (lf 3522881) (lf 7822320294045380313118))) (node (node (node (lf 98966516727957) (lf 8855401021365870575662) (lf 98966516727957) (lf 98966516727957)) (node (lf 2105521) (lf 81368826855444) (lf 2105521) (lf 2105521)) (lf 68726792233005) (lf 9371864802941729341456)) (node (node (lf 29140078370853) (lf 9372081032898448162936) (lf 29140078370853) (lf 29140078370853)) (node (lf 131406606491847) (lf 11006197796) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511223) (lf 7822239225953552613400)) (node (node (lf 61026049777679) (lf 17247584298) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384981) (lf 1044942873609175108) (lf 14564384981) (lf 14564384981)) (lf 3277079) (lf 8855274910680699322396)) (node (node (lf 12416524441) (lf 1071947978161569800) (lf 12416524441) (lf 12416524441)) (lf 1056857) (lf 3244363) (lf 9371927861033094037534))) (node (node (node (lf 100066162573463) (lf 8043708259921224646714) (lf 100066162573463) (lf 100066162573463)) (node (lf 1630279) (lf 7231862349700968775702) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 7379409281792660979736)) (node (node (lf 161631296618535) (lf 141302814277646) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027432137) (lf 90167872929828) (lf 14027432137) (lf 14027432137)) (lf 1153060608667254972) (lf 9298059816646293913624)) (node (node (lf 16174686383) (lf 1157554859894734918) (lf 16174686383) (lf 16174686383)) (node (lf 122060556427474) (lf 15838576714) (lf 122060556427474) (lf 122060556427474)) (lf 3178789) (lf 6346436652957855711262)) (node (node (lf 8389107741) (lf 966664) (lf 8389107741) (lf 8389107741)) (lf 2105553) (lf 3440993) (lf 8043618178033072422952))))) (node (node (node (node (node (lf 1409359877) (lf 9150485872852442087464) (lf 1409359877) (lf 1409359877)) (node (lf 12685058221) (lf 882795691481792526) (lf 12685058221) (lf 12685058221)) (lf 1925351) (lf 3211625)) (node (node (lf 84628054252200188107210772) (lf 9371927876426256826426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 91269531746326) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574799) (lf 8043492068447412797464)) (node (node (lf 100067236446375) (lf 1157515274120101908) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410953392339) (lf 115459727441956) (lf 120410953392339) (lf 120410953392339)) (lf 140754603065566) (lf 7896134288639582126104)) (node (node (lf 1491124) (lf 141303216980042) (lf 1491124) (lf 1491124)) (node (lf 6241869901) (lf 1062964968700084306) (lf 6241869901) (lf 6241869901)) (lf 3162407) (lf 7379454321087469649950))) (node (node (node (lf 1679505) (lf 8043618180232095678508) (lf 1679505) (lf 1679505)) (node (lf 17114325179) (lf 15570108430) (lf 17114325179) (lf 17114325179)) (lf 16040911015) (lf 3424633)) (node (node (lf 10478020867438799962132) (lf 8855365009061525962828) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 119310502125765) (lf 7919190042) (lf 119310502125765) (lf 119310502125765)) (lf 9372026984762366017742) (lf 8855193843688383250456)) (node (node (lf 828759099802173604) (lf 141301337702426) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295916693) (lf 127554489745446) (lf 14295916693) (lf 14295916693)) (lf 3227907) (lf 6641539521041959993372)) (node (node (lf 1499191) (lf 15973228654) (lf 1499191) (lf 1499191)) (lf 14832738461) (lf 3457325) (lf 7379535385880762466334))) (node (node (node (lf 82209907429036952849072136) (lf 7822320302841473335342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564857) (lf 6125057704176870785044) (lf 1564857) (lf 1564857)) (lf 9150666052579048063176) (lf 3441023)) (node (node (lf 122056529404054) (lf 9372081009808703979598) (lf 122056529404054) (lf 122056529404054)) (node (lf 12249124504285802504260) (lf 747687700915863588) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16711852213) (lf 9150368770466037219352)) (node (node (lf 11879686309) (lf 11007172644) (lf 11879686309) (lf 11879686309)) (node (lf 8191327264458147414166) (lf 15570108458) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217) (lf 8043555121041219354652)) (node (node (lf 8120639541) (lf 7919058952) (lf 8120639541) (lf 8120639541)) (lf 14967038159) (lf 3293509) (lf 8043699237328807100446))) (node (node (node (lf 1237015) (lf 8043618184630142189620) (lf 1237015) (lf 1237015)) (node (lf 11953868503918762827780) (lf 107762072190996) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 132507057873101) (lf 6420169582758764707864)) (node (node (lf 1315079681447600132) (lf 141302814277640) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1071978771065200838) (lf 882795694837497892) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 69826975031351) (lf 7379535382582227583000)) (node (node (lf 130853696299174) (lf 17247944746) (lf 130853696299174) (lf 130853696299174)) (node (lf 16711885013) (lf 115462009143366) (lf 16711885013) (lf 16711885013)) (lf 3490073) (lf 8043699236229295472668)) (node (node (lf 12752224443) (lf 13153894408) (lf 12752224443) (lf 12752224443)) (lf 1827033) (lf 3457357) (lf 7600842277067709333544)))) (node (node (node (node (lf 4630683653) (lf 9298077839840896450600) (lf 4630683653) (lf 4630683653)) (node (lf 1564735) (lf 11140382734) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3211631)) (node (node (lf 972865490711134356) (lf 9150503904843137646664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 117661570236615) (lf 10066935830) (lf 117661570236615) (lf 117661570236615)) (lf 1648379043718479918) (lf 9371657641756916432920)) (node (node (lf 1384489) (lf 88520618754068) (lf 1384489) (lf 1384489)) (node (lf 14631485651) (lf 130852890460196) (lf 14631485651) (lf 14631485651)) (lf 1056895) (lf 9298086838244058185752)) (node (node (lf 11363464596172608667668) (lf 1157552661676752978) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8389369941) (lf 1062977063327989864) (lf 8389369941) (lf 8389369941)) (lf 3309863) (lf 9150341752166807830558))) (node (node (node (lf 11611119761) (lf 9371846803936382615596) (lf 11611119761) (lf 11611119761)) (node (lf 12819226783) (lf 966670) (lf 12819226783) (lf 12819226783)) (lf 66528037642281) (lf 3187075)) (node (node (lf 12684861589) (lf 8855401037858544992332) (lf 12684861589) (lf 12684861589)) (node (lf 128107132035269) (lf 108859570569242) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946281) (lf 6420241640352802766872)) (node (node (lf 1044936280432255140) (lf 90170758348836) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 48934106488855) (lf 107757106135082) (lf 48934106488855) (lf 48934106488855)) (lf 3293443) (lf 7600770212876601507868)) (node (node (lf 65425170161687) (lf 81365202747400) (lf 65425170161687) (lf 65425170161687)) (lf 6376087631) (lf 3359035) (lf 8043618172535514284062))) (node (node (node (lf 29139004497941) (lf 9150485876150976970798) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548465) (lf 8781388850795878055956) (lf 1548465) (lf 1548465)) (lf 9150666052578913616040) (lf 5829873768000938803216)) (node (node (lf 270365) (lf 9298239994716249522262) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 747687706016137252) (lf 61028197556295) (lf 61028197556295)) (lf 138555109966004) (lf 7379508360984463310872)) (node (node (lf 15906218149) (lf 1157554857747251238) (lf 15906218149) (lf 15906218149)) (node (lf 5973401685) (lf 15972810794) (lf 5973401685) (lf 5973401685)) (lf 3408145) (lf 6862999529118679597084)) (node (node (lf 12416639157) (lf 90164919828488) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 3227975) (lf 9150512888952648220702))) (node (node (node (lf 47832447049751) (lf 8855337975369133785142) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111747322053) (lf 115458653700116) (lf 117111747322053) (lf 117111747322053)) (lf 132507057823917) (lf 8043483061248158040088)) (node (node (lf 1026919682631073957) (lf 2105352) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7583965261) (lf 8560181053094384680996) (lf 7583965261) (lf 7583965261)) (lf 1153058409375531192) (lf 7527172385566955733016)) (node (node (lf 3288719377) (lf 141300398112836) (lf 3288719377) (lf 3288719377)) (node (lf 16711884953) (lf 13288521798) (lf 16711884953) (lf 16711884953)) (lf 3277083) (lf 8043744272225569259548)) (node (node (lf 4094124061) (lf 606216) (lf 4094124061) (lf 4094124061)) (lf 1810649) (lf 3424597) (lf 9371729708147047514152)))) (node (node (node (node (lf 40133315338245) (lf 9150666016837537234984) (lf 40133315338245) (lf 40133315338245)) (node (lf 4228309023) (lf 107760058925070) (lf 4228309023) (lf 4228309023)) (lf 15906676901) (lf 3342703)) (node (node (lf 50029859676187) (lf 8855401035659521736776) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 130851950936086) (lf 1646665) (lf 1646665)) (lf 140203907735759) (lf 6715371531134182948888)) (node (node (lf 57727112241161) (lf 10805739540) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544200348022960848916) (lf 945847186716180518) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2105599) (lf 9150548914451132366872)) (node (node (lf 1515701) (lf 1157555961688080488) (lf 1515701) (lf 1515701)) (node (lf 8389369885) (lf 15972876398) (lf 8389369885) (lf 8389369885)) (lf 3195179) (lf 6862972508620426952734))) (node (node (node (lf 43432789811215) (lf 9298086849239174463532) (lf 43432789811215) (lf 43432789811215)) (node (lf 516145) (lf 81366679240724) (lf 516145) (lf 516145)) (lf 1621361843598065704) (lf 3416479)) (node (node (lf 52228882915351) (lf 9298239989218691383372) (lf 52228882915351) (lf 52228882915351)) (node (lf 1044953874766045380) (lf 14093533210) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 111225898279994892218925104) (lf 6862972505321892069400)) (node (node (lf 163831125213227) (lf 1157533966891794468) (lf 163831125213227) (lf 163831125213227)) (node (lf 65426780905495) (lf 1062958370958917674) (lf 65426780905495) (lf 65426780905495)) (lf 3416479) (lf 8855148809891132719132)) (node (node (lf 12819292327) (lf 738671705165299720) (lf 12819292327) (lf 12819292327)) (lf 6376054815) (lf 3440961) (lf 9371783745845017919518))) (node (node (node (lf 117108525703317) (lf 8855364992568851546158) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515681) (lf 747678906970325012) (lf 1515681) (lf 1515681)) (lf 68727060930637) (lf 8043492064049366286352)) (node (node (lf 1319069) (lf 9372081016405773746266) (lf 1319069) (lf 1319069)) (node (lf 61029271330831) (lf 90164919877668) (lf 61029271330831) (lf 61029271330831)) (lf 1135043460841767092) (lf 7379517368183718068248)) (node (node (lf 61026049810471) (lf 141300398063658) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901705) (lf 13153943620) (lf 8120901705) (lf 8120901705)) (lf 3522833) (lf 7527109337371195686940)) (node (node (lf 12416622761) (lf 90167872618504) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3490121) (lf 8855419026968287068190))) (node (node (node (lf 1252047979033116695) (lf 8043681238323460374586) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 125358017413317) (lf 82466190868502) (lf 125358017413317) (lf 125358017413317)) (lf 139104127590605) (lf 6641539518842936737816)) (node (node (lf 1368103) (lf 107762944606222) (lf 1368103) (lf 1368103)) (node (lf 14027448525) (lf 945846087204814884) (lf 14027448525) (lf 14027448525)) (lf 14020102025498287898684) (lf 8043681219631762702360)) (node (node (lf 7583703057) (lf 17248583748) (lf 7583703057) (lf 7583703057)) (node (lf 52232909840411) (lf 1071984262045827146) (lf 52232909840411) (lf 52232909840411)) (lf 3473693) (lf 9371927859933582409756)) (node (node (lf 8389107765) (lf 15570108424) (lf 8389107765) (lf 8389107765)) (lf 1777873) (lf 3318163) (lf 8855256902879259574312)))) (node (node (node (node (lf 9740205152083120300036) (lf 9372080988917983051816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8523341855) (lf 13288128526) (lf 8523341855) (lf 8523341855)) (lf 16040927463) (lf 3482023)) (node (node (lf 1270064576834289691) (lf 9372026963314640552008) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 57729259986953) (lf 11006148634) (lf 57729259986953) (lf 57729259986953)) (lf 140203773485231) (lf 7600815246673852039192)) (node (node (lf 101716168335525) (lf 90170758299674) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330785989) (lf 108862791794726) (lf 121510330785989) (lf 121510330785989)) (lf 3162371) (lf 9372080980121890029592)) (node (node (lf 1482917) (lf 1157555961956515948) (lf 1482917) (lf 1482917)) (lf 14832853149) (lf 3326251) (lf 8043564129339985739806))) (node (node (node (lf 1187857) (lf 7600878309163263246382) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 1044916484389945364) (lf 466993) (lf 466993)) (lf 136905372803273) (lf 3539325)) (node (node (lf 34636696838159) (lf 9372081008709192351820) (lf 34636696838159) (lf 34636696838159)) (node (lf 181425459019851) (lf 15838576666) (lf 181425459019851) (lf 181425459019851)) (lf 9445818463007429755056) (lf 7822203197156533583896)) (node (node (lf 33538124898341) (lf 1157552658589745188) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609976631495) (lf 606250) (lf 122609976631495) (lf 122609976631495)) (lf 3547567) (lf 6862945485923151052828)) (node (node (lf 3825655861) (lf 738672804676943880) (lf 3825655861) (lf 3825655861)) (lf 14967070935) (lf 3547567) (lf 7896107270340352737310))) (node (node (node (lf 116558702772373) (lf 9150548926545760272430) (lf 116558702772373) (lf 116558702772373)) (node (lf 2105505) (lf 1062930883167993876) (lf 2105505) (lf 2105505)) (lf 1639378441600868428) (lf 9372026932528314974224)) (node (node (lf 10773132750418941878276) (lf 1319041) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1071978771065200838) (lf 882795691884707876) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 66528440148023) (lf 7896026202248525037592)) (node (node (lf 131403519221927) (lf 141301337702442) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384969) (lf 1071964471373447236) (lf 14564384969) (lf 14564384969)) (lf 3375385) (lf 9150422815860589019164)) (node (node (lf 16711622825) (lf 11140382728) (lf 16711622825) (lf 16711622825)) (lf 729121) (lf 3260747) (lf 9372026940224896368670))) (node (node (node (lf 117658348617879) (lf 8043735281518988918842) (lf 117658348617879) (lf 117658348617879)) (node (lf 1468220762757857351) (lf 738672807227195414) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298240007368016167084) (lf 7526983234382605828120)) (node (node (lf 161631833489447) (lf 2105358) (lf 161631833489447) (lf 161631833489447)) (node (lf 16174948553) (lf 11006459940) (lf 16174948553) (lf 16174948553)) (lf 69826975227999) (lf 9371846792941266337816)) (node (node (lf 11879686313) (lf 1157555959406379078) (lf 11879686313) (lf 11879686313)) (node (lf 14899970267) (lf 130849803452490) (lf 14899970267) (lf 14899970267)) (lf 3195173) (lf 6420223629252828135454)) (node (node (lf 12685107381) (lf 738671705165299726) (lf 12685107381) (lf 12685107381)) (lf 1712289) (lf 3473761) (lf 7527172394363048755240))))) (node (node (node (node (node (lf 2483101701) (lf 9298059825442386935848) (lf 2483101701) (lf 2483101701)) (node (lf 12685058205) (lf 90164919828494) (lf 12685058205) (lf 12685058205)) (lf 15705358564) (lf 3309929)) (node (node (lf 84628054252200188107210760) (lf 9372026955618059157562) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 10066673686) (lf 127007486189767) (lf 127007486189767)) (lf 69826572574767) (lf 8855148807692109463576)) (node (node (lf 126455515512999) (lf 88520618491924) (lf 126455515512999) (lf 126455515512999)) (node (lf 119861130461395) (lf 127554355527716) (lf 119861130461395) (lf 119861130461395)) (lf 140754602934462) (lf 8043708241229526974488)) (node (node (lf 1523892) (lf 17247944778) (lf 1523892) (lf 1523892)) (node (lf 8389369947) (lf 129756465823826) (lf 8389369947) (lf 8389369947)) (lf 3211559) (lf 7527028273677414498334))) (node (node (node (lf 1417373) (lf 7527172396562072010796) (lf 1417373) (lf 1417373)) (node (lf 12819292335) (lf 129750291808270) (lf 12819292335) (lf 12819292335)) (lf 15503777959) (lf 3449251)) (node (node (lf 10478164982626875818004) (lf 9298086866831360507980) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128106595147973) (lf 344090) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762366017710) (lf 9150341748868272947224)) (node (node (lf 8560118009301034123428) (lf 17247944730) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14295802005) (lf 129753513033766) (lf 14295802005) (lf 14295802005)) (lf 3252619) (lf 6862900449926877265948)) (node (node (lf 31339772698647) (lf 17248927854) (lf 31339772698647) (lf 31339772698647)) (lf 16980353181) (lf 3506477) (lf 7527109338470707314718))) (node (node (node (lf 10035389090458612408328) (lf 7896107279136445759534) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1564849) (lf 738671705568083988) (lf 1564849) (lf 1564849)) (lf 9150666052579048063144) (lf 3473791)) (node (node (lf 122058542678175) (lf 9372026969911710318676) (lf 122058542678175) (lf 122058542678175)) (node (lf 15906480325) (lf 7231871364596804927524) (lf 15906480325) (lf 15906480325)) (lf 16980287669) (lf 9297942723055982067736)) (node (node (lf 130304007577765) (lf 17248321572) (lf 130304007577765) (lf 130304007577765)) (node (lf 999917878962176150) (lf 129750291808298) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211535) (lf 9297933718055750565916)) (node (node (lf 3825541145) (lf 213000) (lf 3825541145) (lf 3825541145)) (lf 17114587351) (lf 3342661) (lf 7896134291938117009438))) (node (node (node (lf 30238650343447) (lf 8855355988668131672116) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459208065542299652) (lf 108861583835156) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 132507057873069) (lf 6862891440528599253016)) (node (node (lf 99517413531813) (lf 141303082745864) (lf 99517413531813) (lf 99517413531813)) (node (lf 130856783569094) (lf 107763145932836) (lf 130856783569094) (lf 130856783569094)) (lf 13872528070710259286072) (lf 7600896311467144855576)) (node (node (lf 130854635831471) (lf 2105386) (lf 130854635831471) (lf 130854635831471)) (node (lf 14564368537) (lf 127556637229126) (lf 14564368537) (lf 14564368537)) (lf 3522841) (lf 9371864809538799108124)) (node (node (lf 1548349) (lf 13288128520) (lf 1548349) (lf 1548349)) (lf 1827025) (lf 3490125) (lf 7895990182247599030312)))) (node (node (node (node (lf 4630814725) (lf 9371864816135868874792) (lf 4630814725) (lf 4630814725)) (node (lf 4228341815) (lf 344078) (lf 4228341815) (lf 4228341815)) (lf 15638241445) (lf 3244399)) (node (node (lf 972878685320454294) (lf 9298077857433082495048) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 126457663258823) (lf 115458787917846) (lf 126457663258823) (lf 126457663258823)) (lf 1648386740299874350) (lf 6346436649659320827928)) (node (node (lf 31338833174565) (lf 141297176887316) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 11006820388) (lf 1744981) (lf 1744981)) (lf 1056893) (lf 9371873814539030609944)) (node (node (lf 1387141674337476628) (lf 1157554860700041298) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 6241820701) (lf 130857453863016) (lf 6241820701) (lf 6241820701)) (lf 3326247) (lf 6862963501421172195358))) (node (node (node (lf 13758734493) (lf 7600977387255553949740) (lf 13758734493) (lf 13758734493)) (node (lf 17114325167) (lf 6051207677487115059220) (lf 17114325167) (lf 17114325167)) (lf 62129453998121) (lf 3219847)) (node (node (lf 14832345237) (lf 9298122895628379537484) (lf 14832345237) (lf 14832345237)) (node (lf 8560262142083443769540) (lf 13288128538) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946257) (lf 7379472332187444281368)) (node (node (lf 32438747504683) (lf 141298250367012) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426781003847) (lf 945863679390810154) (lf 65426781003847) (lf 65426781003847)) (lf 3318163) (lf 7822131141761518780444)) (node (node (lf 65424633159703) (lf 90162369511432) (lf 65424633159703) (lf 65424633159703)) (lf 8523604059) (lf 3350935) (lf 8855274911780210950174))) (node (node (node (lf 46731190542357) (lf 9371846805035894243374) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548449) (lf 738671710668357652) (lf 1548449) (lf 1548449)) (lf 16040960235) (lf 6862891436130552741904)) (node (node (lf 270361) (lf 9372026971011221946454) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 91270471270436) (lf 43435743043599) (lf 43435743043599)) (lf 138555109834932) (lf 7600869289869380583448)) (node (node (lf 1062952877965025444) (lf 1157555957258895398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120901719) (lf 966698) (lf 8120901719) (lf 8120901719)) (lf 3440913) (lf 8043591149838238384156)) (node (node (lf 12416639145) (lf 945846087204503560) (lf 12416639145) (lf 12416639145)) (lf 778333) (lf 3260743) (lf 9371873817837565493278))) (node (node (node (lf 1252030385236410391) (lf 9150485880549023481910) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 125907840344261) (lf 127553281785876) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091597) (lf 6198817661073102192664)) (node (node (lf 125355869667493) (lf 141297176444942) (lf 125355869667493) (lf 125355869667493)) (node (lf 5436448785) (lf 8707755005684329529380) (lf 5436448785) (lf 5436448785)) (lf 1711438235534458972) (lf 7600959361861928157208)) (node (node (lf 7583703087) (lf 1157552660737228868) (lf 7583703087) (lf 7583703087)) (node (lf 1794139) (lf 1071972167417741386) (lf 1794139) (lf 1794139)) (lf 3375389) (lf 8855419025868775440412)) (node (node (lf 8389107771) (lf 1044950569250865160) (lf 8389107771) (lf 8389107771)) (lf 1810641) (lf 3539285) (lf 7379508369780556333096)))) (node (node (node (node (lf 22541666230281) (lf 9298239969427482083368) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341879) (lf 13153894414) (lf 8523341879) (lf 8523341879)) (lf 1876165) (lf 3375473)) (node (node (lf 50031738724379) (lf 9150548940839411433544) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120453701) (lf 10067296278) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727) (lf 6862945483724127797272)) (node (node (lf 57727112224777) (lf 17248190484) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544200349672429617172) (lf 11140415526) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2105597) (lf 9371909843336049639448)) (node (node (lf 12685058213) (lf 141302814392424) (lf 12685058213) (lf 12685058213)) (lf 14832853205) (lf 3244331) (lf 7379481342685233922078))) (node (node (node (lf 43433863553039) (lf 9371873825534146887724) (lf 43433863553039) (lf 43433863553039)) (node (lf 499769) (lf 882786895388688404) (lf 499769) (lf 499769)) (lf 136904835915977) (lf 3441021)) (node (node (lf 34636696870927) (lf 9372026965513663807564) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081294923) (lf 127551268519962) (lf 50033081294923) (lf 50033081294923)) (lf 132507192107241) (lf 7379481339386699038744)) (node (node (lf 163831125229611) (lf 90168611127332) (lf 163831125229611) (lf 163831125229611)) (node (lf 103367511432038939215151174) (lf 13288128554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251) (lf 9150296715071022415900)) (node (node (lf 12282290327) (lf 945837291111350280) (lf 12282290327) (lf 12282290327)) (lf 8523604047) (lf 3473729) (lf 7527172388865490616350))) (node (node (node (lf 117110136316053) (lf 9150512897748741242926) (lf 117110136316053) (lf 117110136316053)) (node (lf 2105529) (lf 7748380189865518874644) (lf 2105529) (lf 2105529)) (lf 68727060930605) (lf 8043618164838932889616)) (node (node (lf 1319065) (lf 9372063014101892137072) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 945846087204552740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523817079) (lf 7527091320773662916632)) (node (node (lf 34637770743823) (lf 141300532297770) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973286937) (lf 8707809066472044118084) (lf 5973286937) (lf 5973286937)) (lf 3211543) (lf 7822257242551085383708)) (node (node (lf 12416622745) (lf 11006148616) (lf 12416622745) (lf 12416622745)) (lf 761937) (lf 3162443) (lf 9150566932148176764958))) (node (node (node (lf 118209782161559) (lf 8043699252721969889338) (lf 118209782161559) (lf 118209782161559)) (node (lf 125358554284229) (lf 1062931982679490582) (lf 125358554284229) (lf 125358554284229)) (lf 139104127590573) (lf 6715326495137909162008)) (node (node (lf 30239724216359) (lf 141300398063630) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448521) (lf 1044925280483360804) (lf 14027448521) (lf 14027448521)) (lf 14020102025498287898684) (lf 8855337958876459368472)) (node (node (lf 11879702701) (lf 141300532330566) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 127551268520010) (lf 50033349713947) (lf 50033349713947)) (lf 3490077) (lf 9372026939125384740892)) (node (node (lf 4094009373) (lf 15838576648) (lf 4094009373) (lf 4094009373)) (lf 2105561) (lf 3375457) (lf 9150404808059149271080)))) (node (node (node (node (lf 9740205152083657170948) (lf 7600842279266732589100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819325111) (lf 7919452174) (lf 12819325111) (lf 12819325111)) (lf 15638257863) (lf 3506545)) (node (node (lf 1286173) (lf 9298276015816687157320) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 91267384262682) (lf 57729259970569) (lf 57729259970569)) (lf 131407411798191) (lf 7822176175558769311768)) (node (node (lf 128104447402149) (lf 141298250317850) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832804051) (lf 91267384557606) (lf 14832804051) (lf 14832804051)) (lf 3187075) (lf 6198817663272125448220)) (node (node (lf 1482901) (lf 141303082827884) (lf 1482901) (lf 1482901)) (lf 14832804045) (lf 3375405) (lf 6862999530218191224862))) (node (node (node (lf 26939175854089) (lf 7600896323561772761134) (lf 26939175854089) (lf 26939175854089)) (node (lf 1056825) (lf 1062930883167862804) (lf 1056825) (lf 1056825)) (lf 136905372803241) (lf 3359103)) (node (node (lf 52228882882575) (lf 9298239990318203011150) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679437) (lf 130849803452442) (lf 1679437) (lf 1679437)) (lf 974931) (lf 7895990173451506008088)) (node (node (lf 59926403964965) (lf 1157554857613033508) (lf 59926403964965) (lf 59926403964965)) (node (lf 122609976631447) (lf 1062964968028782634) (lf 122609976631447) (lf 122609976631447)) (lf 3383707) (lf 7379454319987958022172)) (node (node (lf 3825655833) (lf 882787994900283400) (lf 3825655833) (lf 3825655833)) (lf 14967070927) (lf 3178821) (lf 8043681222930297585694))) (node (node (node (lf 954862087519273109) (lf 9150666020136072118318) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9445588753034933305504) (lf 81371779645460) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639371844329504812) (lf 9372080975723843518480)) (node (node (lf 1315079681447624741) (lf 17247092744) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 122059751022790) (lf 7748515306650433257508) (lf 122059751022790) (lf 122059751022790)) (lf 8523800663) (lf 8043600154838469885976)) (node (node (lf 131404458746023) (lf 141302814277674) (lf 131404458746023) (lf 131404458746023)) (node (lf 16711885015) (lf 130855037943876) (lf 16711885015) (lf 16711885015)) (lf 3408153) (lf 9297996768450533867548)) (node (node (lf 16711622809) (lf 344072) (lf 16711622809) (lf 16711622809)) (lf 1056849) (lf 3293515) (lf 9372062969021915398174))) (node (node (node (lf 117659959279767) (lf 8855419042361449857082) (lf 117659959279767) (lf 117659959279767)) (node (lf 179225630408775) (lf 7748371183765775745046) (lf 179225630408775) (lf 179225630408775)) (lf 9298240007368015970476) (lf 7600770210677578252312)) (node (node (lf 161631833538599) (lf 88520618360852) (lf 161631833538599) (lf 161631833538599)) (node (lf 1728595) (lf 8560235096289913225252) (lf 1728595) (lf 1728595)) (lf 14093889002893308837950) (lf 7600977376260437671960)) (node (node (lf 16174686377) (lf 17248600134) (lf 16174686377) (lf 16174686377)) (node (lf 14765744338) (lf 15972810826) (lf 14765744338) (lf 14765744338)) (lf 3227941) (lf 6641584558137745408030)) (node (node (lf 12685107373) (lf 882786895388639246) (lf 12685107373) (lf 12685107373)) (lf 9445732885817342951584) (lf 3490145) (lf 7600959370658021179432))))) (node (node (node (node (node (lf 4630585349) (lf 9371846801737359360040) (lf 4630585349) (lf 4630585349)) (node (lf 12684992669) (lf 1044925280483049486) (lf 12684992669) (lf 12684992669)) (lf 15906709733) (lf 3178861)) (node (node (lf 84628054252200188107194376) (lf 7600977402648716738632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127008023060679) (lf 107762206408726) (lf 127008023060679) (lf 127008023060679)) (lf 62129856700463) (lf 9150296712871999160344)) (node (node (lf 126456052383911) (lf 141297176625172) (lf 126456052383911) (lf 126456052383911)) (node (lf 14363033811) (lf 1062939679932645412) (lf 14363033811) (lf 14363033811)) (lf 1153061708313116862) (lf 8855364980474223640600)) (node (node (lf 1523894) (lf 1318986) (lf 1523894) (lf 1523894)) (node (lf 6241869853) (lf 130855977467986) (lf 6241869853) (lf 6241869853)) (lf 3227943) (lf 7822176178857304195102))) (node (node (node (lf 1679517) (lf 8855337969871575646252) (lf 1679517) (lf 1679517)) (node (lf 12819292319) (lf 15838576654) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3506553)) (node (node (lf 10478164998020239958042) (lf 9371873843126332932172) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 128107132035271) (lf 107760058925082) (lf 128107132035271) (lf 128107132035271)) (lf 9372026984762365821102) (lf 9297915701458217795608)) (node (node (lf 1044936279962468516) (lf 1318938) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8117540287063797563540) (lf 130853024677926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3260675) (lf 7379409283991684235292)) (node (node (lf 65424767508503) (lf 1319030) (lf 65424767508503) (lf 65424767508503)) (lf 1826911) (lf 3391797) (lf 7600896314765679738910))) (node (node (node (lf 114361021759633) (lf 8043681231726390607918) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564833) (lf 7231862348601457147924) (lf 1564833) (lf 1564833)) (lf 8855486620552901755048) (lf 3506559)) (node (node (lf 999903581619609750) (lf 9372081013107238862932) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1062970472298815684) (lf 747687703063347236) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 15369674933) (lf 9371729699350954491928)) (node (node (lf 12684992677) (lf 91270269976614) (lf 12684992677) (lf 12684992677)) (node (lf 999917878962077846) (lf 15838576682) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244303) (lf 6862972507520915324956)) (node (node (lf 8120639529) (lf 882795691481792520) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 3162439) (lf 8043708244528061857822))) (node (node (node (lf 47830836387863) (lf 9372026952319524274228) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463588810756) (lf 9932718100) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 139104127639725) (lf 7379400274593406222360)) (node (node (lf 125906229469349) (lf 141303216979976) (lf 125906229469349) (lf 125906229469349)) (node (lf 7583965263) (lf 891802891139465252) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445145505848) (lf 7896044216647034552344)) (node (node (lf 1071961176731410598) (lf 1157533969039278148) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711885001) (lf 129755660517446) (lf 16711885001) (lf 16711885001)) (lf 3195163) (lf 8043708243428550230044)) (node (node (lf 4094124085) (lf 115454224449544) (lf 4094124085) (lf 4094124085)) (lf 2105567) (lf 3359055) (lf 8855220874082240544808)))) (node (node (node (node (lf 13745036271621) (lf 8855401018067335692328) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228341791) (lf 945863679390810126) (lf 4228341791) (lf 4228341791)) (lf 1941733) (lf 3285391)) (node (node (lf 972878685320454292) (lf 8855365006862502707272) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 126458200129735) (lf 127553416003606) (lf 126458200129735) (lf 126458200129735)) (lf 132507192058063) (lf 6420223625954293252120)) (node (node (lf 22542605918217) (lf 1157552657516003348) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 882796790993469478) (lf 46734814781461) (lf 46734814781461)) (lf 1056889) (lf 7896161310237346398232)) (node (node (lf 11363464596172608667668) (lf 17248698450) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8389369933) (lf 15570223208) (lf 8389369933) (lf 8389369933)) (lf 3424553) (lf 7379472335485979164702))) (node (node (node (lf 112161730035856) (lf 9371864818334892130348) (lf 112161730035856) (lf 112161730035856)) (node (lf 17114325151) (lf 738671705165348884) (lf 17114325151) (lf 17114325151)) (lf 66527500509225) (lf 3375485)) (node (node (lf 990895282853224596) (lf 9371927886321861476428) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 972891882211819716) (lf 606234) (lf 972891882211819716) (lf 972891882211819716)) (lf 111225898279995991998988336) (lf 6641611576436974796824)) (node (node (lf 1342104577880981547) (lf 882795697723179044) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 47834326425623) (lf 107760058925098) (lf 47834326425623) (lf 47834326425623)) (lf 3326211) (lf 7895918118056491204636)) (node (node (lf 12416639143) (lf 115454223958024) (lf 12416639143) (lf 12416639143)) (lf 6376087583) (lf 3375425) (lf 9150422816960100646942))) (node (node (node (lf 46732801155093) (lf 9371864819434403758126) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105533) (lf 90169885884436) (lf 2105533) (lf 2105533)) (lf 15973843179) (lf 8043483056850111528976)) (node (node (lf 270353) (lf 9372081014206750490710) (lf 270353) (lf 270353)) (node (lf 61028197556239) (lf 882795691481841700) (lf 61028197556239) (lf 61028197556239)) (lf 136354744402100) (lf 7896017195049270280216)) (node (node (lf 1433647) (lf 17248337958) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 108864805060676) (lf 8120901717) (lf 8120901717)) (lf 3457297) (lf 8043600157037493141532)) (node (node (lf 12416639129) (lf 1062939679260966920) (lf 12416639129) (lf 12416639129)) (lf 778321) (lf 3293511) (lf 8043735266125826129950))) (node (node (node (lf 1252047977422454807) (lf 9150666024534118629430) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 125908377215173) (lf 1071938083094380564) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091565) (lf 6346391613663047041048)) (node (node (lf 125356406538405) (lf 90170758299662) (lf 125356406538405) (lf 125356406538405)) (node (lf 5436416017) (lf 8781541981979301953572) (lf 5436416017) (lf 5436416017)) (lf 1711438235534458940) (lf 7822320290746845429784)) (node (node (lf 3288702993) (lf 1157554859760517188) (lf 3288702993) (lf 3288702993)) (node (lf 51133398212635) (lf 115456640434250) (lf 51133398212635) (lf 51133398212635)) (lf 3391773) (lf 9150566931048665137180)) (node (node (lf 4094074925) (lf 1062964968028782600) (lf 4094074925) (lf 4094074925)) (lf 2105565) (lf 3359063) (lf 7379517376979811090472)))) (node (node (node (node (lf 40133852274697) (lf 9372026945722454507560) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243487) (lf 945864778902454286) (lf 4228243487) (lf 4228243487)) (lf 1876133) (lf 3441009)) (node (node (lf 50031738740763) (lf 9150666034429723279432) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 882795691481792538) (lf 57729259987013) (lf 57729259987013)) (lf 132507191861423) (lf 7379454317788934766616)) (node (node (lf 89464347826477860678582280) (lf 141297310711830) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119311307530437) (lf 882796791396335654) (lf 119311307530437) (lf 119311307530437)) (lf 2105593) (lf 9372026936926361485336)) (node (node (lf 1548469) (lf 15570575464) (lf 1548469) (lf 1548469)) (lf 14832853197) (lf 3260715) (lf 7527055295275178770462))) (node (node (node (lf 1216014783430656015) (lf 9372026947921477763116) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 499761) (lf 891794094777647124) (lf 499761) (lf 499761)) (lf 128108608430249) (lf 3473789)) (node (node (lf 52228882915343) (lf 9298276018015710412876) (lf 52228882915343) (lf 52228882915343)) (node (lf 181424653697099) (lf 15570108442) (lf 181424653697099) (lf 181424653697099)) (lf 9445818464107209818288) (lf 7527055291976643887128)) (node (node (lf 1417261) (lf 141298250629156) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 129749620441130) (lf 119311441748167) (lf 119311441748167)) (lf 3482023) (lf 9297870667660967264284)) (node (node (lf 855785096552431766) (lf 81371779465224) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989279) (lf 3506497) (lf 7600959365160463040542))) (node (node (node (lf 117110136348821) (lf 9298086850338686091310) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450145) (lf 882786895388819476) (lf 1450145) (lf 1450145)) (lf 62129722466349) (lf 8043681215233716191248)) (node (node (lf 1319057) (lf 9372081028500401651824) (lf 1319057) (lf 1319057)) (node (lf 131405666967751) (lf 90167872667684) (lf 131405666967751) (lf 131405666967751)) (lf 69827109511255) (lf 7600878297068635340824)) (node (node (lf 61026049810447) (lf 10805133354) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120901657) (lf 115461874925636) (lf 8120901657) (lf 8120901657)) (lf 3227927) (lf 8043618171436002656284)) (node (node (lf 16711622837) (lf 945847186716147720) (lf 16711622837) (lf 16711622837)) (lf 1056861) (lf 3195211) (lf 9298140884738121613342))) (node (node (node (lf 118209782210711) (lf 9371864826031473524794) (lf 118209782210711) (lf 118209782210711)) (node (lf 125358554316997) (lf 10066542614) (lf 125358554316997) (lf 125358554316997)) (lf 139104127393965) (lf 6862900447727854010392)) (node (node (lf 1324087980348211239) (lf 17247584270) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16174948559) (lf 1071946878650236964) (lf 16174948559) (lf 16174948559)) (lf 16980484317) (lf 9150485864056349065240)) (node (node (lf 11879702697) (lf 1157552660871446598) (lf 11879702697) (lf 11879702697)) (node (lf 12765570287955625001034) (lf 129750291808330) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3359007) (lf 9372080982320913285148)) (node (node (lf 8389107757) (lf 15972810760) (lf 8389107757) (lf 8389107757)) (lf 1777825) (lf 3408225) (lf 7527109343968265453608)))) (node (node (node (node (lf 1286289) (lf 8855220876281263800364) (lf 1286289) (lf 1286289)) (node (lf 12819325103) (lf 606222) (lf 12819325103) (lf 12819325103)) (lf 15638257831) (lf 3252619)) (node (node (lf 33537051025429) (lf 9372062992111659581512) (lf 33537051025429) (lf 33537051025429)) (node (lf 99135754527527676485877828) (lf 11140382746) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140203773452495) (lf 7895963151853741735960)) (node (node (lf 128104984289447) (lf 107762944606234) (lf 128104984289447) (lf 128104984289447)) (node (lf 14295916741) (lf 11140677670) (lf 14295916741) (lf 14295916741)) (lf 3195139) (lf 6346391615862070296604)) (node (node (lf 103915996881045) (lf 15839010924) (lf 103915996881045) (lf 103915996881045)) (lf 16980353237) (lf 3391789) (lf 7379508364282998194206))) (node (node (node (lf 44531361898505) (lf 8043618181331607306286) (lf 44531361898505) (lf 44531361898505)) (node (lf 96718788214909369626001440) (lf 1071938082556821524) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132506789159081) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 9372026966613175435342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59928551710789) (lf 15972810778) (lf 59928551710789) (lf 59928551710789)) (lf 16980582613) (lf 8043564126041450856472)) (node (node (lf 11068316686594672508964) (lf 1157555957124677668) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 118211661586583) (lf 14093533226) (lf 118211661586583) (lf 118211661586583)) (lf 3178761) (lf 8043537106642709839900)) (node (node (lf 8120639543) (lf 10066509832) (lf 8120639543) (lf 8120639543)) (lf 17114587355) (lf 3195205) (lf 9150485867354883948574))) (node (node (node (lf 116560313385109) (lf 9372026949020989390894) (lf 116560313385109) (lf 116560313385109)) (node (lf 1613893) (lf 9932455956) (lf 1613893) (lf 1613893)) (lf 13429788193594314162220) (lf 5829873772398985314328)) (node (node (lf 1315075283132653572) (lf 141300398063624) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 130855844044998) (lf 8707745998485074772004) (lf 130855844044998) (lf 130855844044998)) (lf 8523800631) (lf 9150404799263056248856)) (node (node (lf 104465417232550) (lf 141303082745898) (lf 104465417232550) (lf 104465417232550)) (node (lf 14564384921) (lf 13154304068) (lf 14564384921) (lf 14564384921)) (lf 3424537) (lf 9371783744745506291740)) (node (node (lf 1531963) (lf 945863679390810120) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3342667) (lf 7527046293573482151976))) (node (node (node (lf 1253401) (lf 9150566947541339553850) (lf 1253401) (lf 1253401)) (node (lf 179226167279687) (lf 738672810179985430) (lf 179226167279687) (lf 179226167279687)) (lf 9298240007367613317292) (lf 7822131139562495524888)) (node (node (lf 100617059377319) (lf 81372517711892) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 8781596025174830497828) (lf 50033618231379) (lf 50033618231379)) (lf 14093889002892771967038) (lf 9371864807339775852568)) (node (node (lf 12550856885) (lf 141301337702474) (lf 12550856885) (lf 12550856885)) (node (lf 1810525) (lf 966730) (lf 1810525) (lf 1810525)) (lf 3309861) (lf 6715371534432717832222)) (node (node (lf 12685107357) (lf 9932275726) (lf 12685107357) (lf 12685107357)) (lf 1892581) (lf 3514795) (lf 7822320299542938452008))))))
set_option maxRecDepth 524288 in
private def p18912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b740ab830915c20c642118109035e06cc49a80c100b205fc33b43d7806a053c007803b000600141eb81570bde068c03685550a42164c2eb89068bdf17bc18483211496242c52145ef9592242c57f45898162027407b836d012a0ad401a879706ea018c007803b0006001c00287f7034601b42aa85210b26175c2f78589120f04cc15b8137057a00ba2f7c5ef005e0af415b45ef8832000c09b8029028e050c13b827306c204cc2f781af036624d4482819900b12416482890704b91fde058809d01ee0db415a80350f2e0dd4031800f002200ec00181830fee066401782bd15a2053c0ab82b70bae14842aa806f06520c2c52a8a691217108c08447f7830e060c5228a588f2f025407b809d0162018c0018007000a0cac57d845b94b61e5c20c8a6112d22c5c0cc845a8f2f03c407681cb032a0664529890d121606cc596432b801e000c0028137161e068c03685550a42164c3cb8137028e050c0998b1112ae25640d7832a8f2f04cc569454583960664529890d12160cae0d9825c856b0cac1ba809506da03dc04e80b100c6003c0088003000e00142a281a300da15542ab85210a4a164c2a38039056a04d42c485ef07ae10643cb8a5f01e11e5e014879702fe03943fb4797830a03bc52280ff0f2d15161958375012a0db407b809d0162018c007803b0006001c0028187030629142a2802f057a2ccc595813512a2164c16482cf059a14842aa806f06520c2c5648aff15d2108c1484b338336060a596c11904b92b460c18a5f8332297a2a2c36d0026003c0088003000e001409b802914b22b4415a80390a8a14842c9812f16570f5c2c44ad18f0a19ec3da81d3011b03541b4808c94b3064456880e506120c2c3368359126b0354046432b812a03dc05889350655295e10f81e2926b003c00281a300da15542908593126a295c09a8ad294af000c0038a57026a2caa52bc41901e2066409a8a58926b04dc0978b1112ae2b4c4ac81af0366051c0a1825c86570e1c04a80f70162003c01f80cf000600140c18a57158e2b4c49a81350b2614842a28555007201bc16483ab06520cac5738b13884a0a42587ca5b15f52b460cc8a6a94b7060c52bc19914cd291606882210181254601c82b70c0f151431685d68bdf29442f88b128b1325445878acf14ae06640c1845b80c201640d7845a8ab300e41e8c3d10b9514765cc85d688c31084202445b86ca02321e8c61f0a8d069620c840481ef004400780b1034a116c07b803516720f441bbc3770576077c2eb85210aaa01b40d1818687a3000c003836d06ea0f4452b8b2d08bf0c8c18443d795aa17c452243d180062cfc19ac5f114bd06960d68bea81ef00440588bf917da0db4008800f016203dc0d6845b013a00ec0018007000a0b240d28b37059e0b341ba80f90b1214a42ac806f06520cd401783d707a20a4219ac335165d0f5e568814b16650cd61628b3d0be2296a0d2c01117ca06940fc8bed000a000c067803d08b6004400780b101ee2fbc19a82b508c10f462108b48866b004400780f7035a2ce20d2cbed070e001400180cf007a116c008800f016203dc5f781a9034a2fd41eb80a90a7a15bc2b985ef0a6614dc2d885e317d200440588bf90a220f641e88011001e02c407b81ad007e000c003800517f62f8c28e860708be2cdc19a8bdd00dd0cd6166837506692fee15a82c097f300e42a385250b0e03e259bcb3715a6066452c4bed802202c45f68011001e03dc5efc1a317bd140628583b50a012fb65f6809a97ef142c28043d78ada16bc1eb4bf58a1a0e4c11f80a90b622fce319856e97e308fc30c861b0b692fbe0fa813f0b3e168c29985370b6215cc1ebc3d717d12cde5698b2b166e10640a580f08be30c841844377813615ac29485db05750cae197832b06ee0f7c2f8863f0be92fb65db856697d701b42ac85290b1203ea5f4c1a5035208fa2f3c63f0bcd2f9e315860688b7116c0088be182a22edc2c9813088b7004400780b102a203dc0d481a5013a00f4067803b0006001409b81f517c202a42b785730a6614dc2d885a3047e05042868511005e0af422d8be58c0e14745f1c58301f12f86058800f0022054407b81a3070e03e42c285210ace026c5efc1df030d2f762ac85290b1203e25edc5a70b5214cc29a85b10ae208fc1ebc3d7015103de07b806d0b122f663078558917b146428a85131186121445e4bc3978609f25ebc5f30b9d2eee5dd82ba97ab2f3c09a45238a4600025e9c15102692f462bc85828ad32ee42b448c98a32145c46445318a62166a5e7c5990a5b0004295c52d0a552eae5d5827c979b14c42c64bcb8a6217425e4c62d0a892f1e19f807c978b146428b8443088a0a4c085827d01f22f0e2e785f30b1521be28c8517085a10bc43748c9885a10bc46445d98c3e17622cac59501be14942be45818a6216025d1c0011746038a5e0c15901f92efe18f84c88af318ac2bc4bbd8a2e145419184c8977700042ec8bb98c3e148a5dbcb9901f12ed600680de9767145c28a819b099517762f985dc9027146428b85131032204c24287e8976314842c28ba99752061a5d7c2cb175b0aec1408bab9742175a2dec62b0b792ea60d180fc974f043c0708ba580022e8e2bc862b0a352e8631685c8973f187c2ca4b9d867e0c2a5cdc593173318b42c24b9785960a025cac1530269) (ReplayFast.packedGroup 6 0x140ea81d9039e077438e87830efe1df43c583690116014c3c3834f015607bc0f38779013200b42b387850a420e242aa833100dd02ae287818f0b4e14cc2d88621047e06ac272406d81ee02c4009800f002200f401f80cf0006001c00281550182197c336867901a602ac1208245049201b405680af07420e8c1d2867f0cf61a2418880e50cde07dc09f4311948e04ac11cc40904ed02b603680ab04920914058800f000a001c00180cf007e00f4008801301ee0554060865f0cf219b402b867f004a19bc188867b015a04fe1c485e50d0a0bec21f84bb08a204fa056c311000a001c00780130006033c01f803d002202c407b81550182197c055806d004a02b402b867f0cf60e243378063047207a433b80990446087c2b3868b0286148401a85550cfa01bc1d882ff0d060ef41bd43118162003c00280070006033c01f803d0022004c07b81550182009c32f406d81560904058800f000a001c00180cf007e00f4008801301ee0554060865f01a619cc03680af06fe0e6c1d083a3074a1a0c188867e80db00140038003019e00fc01e8011001e004c05880f702aa030433c8063015619cc4988143006a19f417a8249048a197c33689470cde0c4c0368684862710fc095858909750c4633d86891486143427886350c6e14d429b85eb0bc60c4c1ba82c085ff0d2c17f83df0622292e2fb85e98c6617a22fec5390bfa0f7a498c21f126219da521c3890156082c0608005000e000c067803f007a00440078013016203dc0aa823903ce19dc04c821d0446159c33a868b0a421554037834b0762138c4b4c3df0bea14f431e84fc928f02c40078005000e000c067803f007a004400980f702aa0304012865e9263082c112822d0cea1a2c486c50b0f7102ae058800f000a001c00180cf007e00f4008801301ee0554060865f01a619e433680ab040a243405783a107460e94269867b0d1219bc0fb859c921b067405545e58712115c09f45a18a2a145c28c86890d0e1a141c581f7069e115418a81410bd618942d044d3840a05ec072802d121a04ac096c43904ed02ae00280070006033c01f803d0022003c00980b101ee055406086790cda197c3398931015604b40f2824b040e082433786890b3a19ec2f28907148e04ac13684d28bcb09ac4838a46825b034c057825d07460e940bd867b0d1219bc0f9859c815702c40078005000e000c067803f007a004400980f702aa030432f80ab0259134e22084d28b4b0d241ad836706c21a04343867f03860e2c198459d871e116409fc141058616942ff85e4825b033c01e800f016203dc0028007000600fc008801302aa030433989310cbe034c33c866d00c609740bd817d02ee19bc3428143006a19f4036c06d01a602b44a3406d8a2207bc00283a707920f0c3458681043212144b4806d0aaa14842b38099025a04fc27f863f0b3925a60dd84e312af08fc5fb89518b5e18fe31f863c928f0bd41fe894386c2017a498c003000a142428985150a2e1a2c344868703e6070c0c785a70a6616c411f8211042a02640368567125f18b42aa47c18a12144c28a85170d161a24343821908b707cc0e185a8818300140038003019e00fc01e8011001e004c05880f702aa018c06880c10186089c115822f08b6082c12083e1079619a4057879f0f6a142c3dc878f125a1f0434780350d3524b635a80350dd91f0612281a1024604ac21b81088f7f136427187128f77009c13b47b983ce06ec2d447b58d8e00d4386479f8d6200d436b478f8d5e00d436646698cc600d4334415580c60354044893506920f8c1fa836506d20dac1af80c30f061eec3dc87bf0e4e143c028879f03860554198838907161ed43e0820904ba082c016878f03de16a60c7823f0b4e18cc2d843318a1e0c542f485330bee18841ef833109c905560bd81770f1e050c0f7818f0b4e16a429985350b62168411f8155027d24ae1b384ea8ae30d3c1c683150bd217ac29985350c4215c4274823501512436498892f04b9151601780f105f21064206854507d60aca485c40b04e9241e20b80f0920b07f40c245ef83e217ba3fbc943128a09723cbc0d5126a0fd412e477b88821322338c6250b5117be106818b97b6062a2edc20109a1165e101817b04b9162620980f08a8b104c20c82c68a530344060445b848e030c110822b07c60f2c49a83778dca00d4359432b8aea08fc29c85b686331a9c0468804856b251c4a4825c82871e540468670825f0c7c18440f7856a03dc04e80b1001e0c640a1837700c6003c008803b000a04bc0d1806d0aaa14842b385930bae026c0ef81850a8a072c09b820302622b0c495892d03660304195825c825f00ec0c381df013615ac29485970bb615140ef8005026e04bc56c414386320ad407b809d0162003c0a18377806a0dda0a1c063001e00ec001845b034601b42aa85210ace164c2eb809b03be06140e581950332151409b8143026229440d9890488b7004401d8003030e060c0ef8a450332064404d856b0a52165c2ed845b0a8b00bc15e82b888b707ec0ef813702860394097877b043e241218cc00506322bea1ebc19d03090cae0ba817b0ef50c6607b809d0162018c001800714b6116c0a381430656077c2a28184856b1e5c1ba82b5029e02541b680f7013a02c4031800f0006001c002858907ae2b3c523892f158a)) (q (ReplayFast.packedGroup 6 0xd7c01d8031018205dc0c281ff043e1e5a060c0cf10862114425850f00da211c052c30706f100ee04e81548053030c0168013001e004401e80cf000600a40dc803b01821a5c3c1873d03aa077405d87ed014a200a060c1b903a607640ed86cb0cf2199c08d86f6807700a40dc80c3005a018c0078011007a033c001803b014619b43308031017600cc347869b035203040f8869103960da20d4c2f504aa0944285850f0a221aa435286a30942062e21d84b8814707540e78182807700a4061802d001e00f400180050076028a08dc0bb014b07c428780c0814707640e681d304a2090c0dc80cf145e046c5188a3302be05441bb86630d5e06a40f8818a807700a40ec81d300b100a6061802d00c6004c0078011007e033c001802900761a5c3c1873d126a02f41a4836506d61ffc401838d0a1e029201dc029018600b4031800f002200f4067803b0006001c002808d0cda00c4019868f0d36028c1e54437843e09721e5c005000e000c031808d0cda1a6c03188fd145e240451a841901de03b40ba820304ba08941b4c69300d61a7c1ad812187860a0c1a340a380c602343368063011a028c17a82250d2601ac34f83c305060b72051c063011a198402c83690d2a07ac05185730a6e168c031808d0cc201641b4869503d60bd402d83cb02ea04821e5c68d005e0504135839d08a20b1a1b4c1fb00b6066448d891d152e09741358175005d08361de83fc833f08340cf432b87760ff2120c51905f612ea118c437087210120aec3bd05ea0924123839707fa0b8416e82a902ba04a2115c5190975083601a80330285069e116821f044a0832090c3250241067e33e80310d71051e2d8823e8243248454b891f048100a611580c3005a004c00780cf0006048410580290cf200c435a821f0b1100a60168003028e00a4002819b145d060610f8225030d051e1158029005a001c002805b064a068454b4029824208ac016803b0006001c0028059145e28d420c8545146604dc0a5814700520bd40168003147a001c51a8245002606040a781310b2614842e4860b034e0a940cf812902ba0b820d3c2c904fa28da0cfc2c9054a0b6451d8a3f0956122a0c0c003005a001c51a83610302030c009819f043a06120cfc2c90006001c51a824504620e940ef82a5026628dc2cd8bcb04f9060617a8245079208b411482dd054a0e920a3c03b005a000c002822b00b228bc2a28007146a10640a38029805209da0a3c003007a003c1158121005a016447f8361028e087c1128180832b01ac36b41478492082c06786690f1e07c4051856f0a6616c411f81c305fe1552090c22b018600b4009800f007a033c0018007000a048433c8667006202ec05e80330d6a1bb40bb8147032a1ab4072891d06d106560bb81f5014615b42b7853d0a6618f42d8815f02ca03fc24084a10da61bec2858bf7034e08fa0a3c05911fa28bc4808a35083209740a380f0824308ac061802d0026003c008803b0006001c002832b033e0b2409088fd145e24042cb802f14660af451c82b70bae14842c2819504ba0464518815101f10ea617a83a907f90dde33a80310d61067e01d832b00c6048447e8a2f120228cc0cf819504b9067e0bb8119146205440a180330d71048601d805b0242247449080e504d600ba090c03b06d200bc1b082f904d62a5c159891f033e048412e436981ca246c2cb432b80b223f451789010a8a05ec120c14704b908ae0168063000e001406a8089126a0d941b4822b048a06ac0cc80608457018c061802d0026001c002893506d20d9406a8089065601841158240865724d41af836907e60f8c16e82e108420a3a120c241006a00cc3ca42418f6e00c4420422b82ee24d41b4836501aa02243cb819f035704ac4858a968187018c0d580c283c3079c27e80f792a208fa061c0f701a2018c0078011065608ac0f0868f006a030c34d41e181a2018c06181e0845f039409541e183c20cac117822b044e0884124824101ee03440168013001e00f40678003000e00143cf892d0f6a0ddc28580ad0f1e14a41f083e3078e02bc17f87bf00ae0dd65538a9901ce1eea0f0c32b0442082c07b802d001e0044067800306ea19840f0869486eb0cac07b80d1005a018c009800f007a000c1ba856701870f2c0614567845e08ac1138221048a082c2b345898cce1b8c0f0c1eb014615b429e85ab03c1159e067879f125a1ed41bb86690a1607ac051856f0a6616c411f81bf0aaa11040cd812a8aab1c2401a86c286eb0cac1158227044203dc007803d000600141ba83cb0a51083610686fa8a53018c06880c287530a8c16e43a585ea0ac4142810902510dd6067879f06ee19a43c781bb0bdd0cae03185288627142c2878718862314ec300420d8a16083217fc44109d5083636986cb015a1b8a07bc06301ee06ae1218528831f0d34055413f8a6a188a052c0a507be15bc31985f681ef0344031893507c6030a036c38100d9030619580a281170dfc1cd83a10d0619fc036c3a905fd00b6067803f007a00440078013016203dc0368063048614a4016866d03b61a1c002800303a619cc0e686750a1e02b404c85670a421554037834d0372022c05540ad841a1ee2045c0cf007e00f4008800f002602c407b806d00c6090c294802d0cda074c339865f03de0094337402d84a606e40318003000e) (ReplayFast.packedGroup 6 0x1aa435184a102f2062a045c69705ea034c03183a107fa0f0c34f806b0d260894045825d02ea03a45178325152d022e34b81e5040e0824074868d0632167434c826b152d02260698063019e022449a808d00a2014c1a483e307e60fd41b5835f0f061fb43ff8803100200c401981c300d61f843fe83310fde0e2c112880504120974170815b036d00ee01480d3018600b4009800f002200f401f80cf0006001c002803b011619e401880bb017a00cc35a86ed02ee0304102812104ba046c11682250df61b4c03586f106ba1bdc26c835902ee06ac0738275154d048628485150a2e1be437b890100ae049c377411b840a05dc069825d045a087c11286fb0dc61b4c08d86f709b202b4377834f03761bcc05582f705e61bd4375827102421ab40728a968237130c08d412183d2179208dc1ab01ce09d40d08a34818305dc06986cb034e030412e85090a2a145c37c845b0ded03060ff8184811700140038003007e00f4008800f0026030c014803b01a600b403180cf0116081406080bb017a046c1a483e307d60fd41ad836706c204840bb825d045a08940ae812d0db61c543df81bb014a1c42096c22d044a0c4c0528154824300c406786bd0d861aec287806d014a1afa08dc033017a02ec03180cf023604b428485150a2e050c0c781210e121c2c3808127869e049a0c7c24900c607bc28b8513031e1b6c38a87bf1249063e28b851300d61b8436f84d706e9057636c806b0e1d050e02b8900825b05dc10280d300c60974116822505fe0c4c09681210e1a1b5c38484d9037e02b4380834f03761c141cd83bb07fa0be417d86fd0e0e0e241ef85f50bee17e429e85330a6a18f42f0862317ee050c161412d840a034c0bb825d045a089417f8313025a0bd405580ad02aa1b6c38987150e1e1c441a787bf0375055603586d900da1b7208dc0bd0062018c067819f02421af405686bb0696046c28485150d8a049e1c583df14960c5208dc2f501561afc036850d0a1e1b1426086c28183033c0aa815d024e19d40c7867d02421a0408d868709b624940608680831f049c33a8177031e142428985150a2e146434586890d0e1a141da8215037e13642418bf70c7a14f42d78615047e12c40fb8427045e19ba0c7c1270cea05dc10280d304ba082c116868b076a065417f868709b202b433f834f031e06ec341839b065506ee285838112d1065610280d302ee0974116868b024e19d434084e3015a0dd20c7c3b50a160be417d867b0d0a0e2424183df17ee18fc2fa4155819e067c0aa815d87c60fac1ad836706c21a04343867f0a1e01b4052868282ab0bd4090868102aa1a1c28780ad0cfe01b434180ab04921684269866e815b081406980ac82ab0bd428b84c30156130433f86830d12143403640c18d0e143c17a820501a602ac341806d0cfe02b61d08057015d02ae06981e0811700140038003007e00f4008800f0026030c014803b005a033c04580bb017a00cc0aa817701820d241fa835b06ce0d840c7812d015607640c240ab82ee034c0ae86db0e2606ec28780ad01561b9c0f2843682bb05dc069806b0dbe1b6428781c303b601b412e83310dba0e240ae86d4825b1c0c0938194818305dc03181dd0182046c090812d044a07be07f81b6825b034c09686db0e26143c05686e703fe087c12e85130e2a1364492412d80d61b7c0ed812d0a261b8426b8924825b034c12e822d043e1b8436884d7025907861cd820c83b7070c28781e50b5103060bb80d3024e1b5c0dd81e101821c2428780ad0dca07fc12e851503b61c2a0f0c22d043e1c3448686e483bb018c3668121031f1b3c03586c9024f089409341558062018c067819f0d5e05541a4835b06ce0d8435e86c30d76070c1988389004e1ada0aac2f5006202f405d8063019e046c361850f0386048435e806b06ee063c0aa85150d8a076e0f985a882ab034c0aa83fc831f0e6c1d086bf00da1aea0aac34d0386143c1e486c709ae04b435981d902f605f435586c103de08fc2d785b10b6614f429985350c7a167c3118bf70282050e25584e6825b070c28781e08237145c17f408b800a001c001803f007a00440078013018600a401d802d019e19cc045814f02ee24c4093867502360304343411b8052034c061800f007a033c00180050a1e070c056811b0cee00e40ff854704ba149428a85570d1201bc0f9818e824f05dc07f815e8237070c28780d3015a19dc0ff825d0a26145428c868b0d121a1410a84d903e6120c07b85008183034c28b844104ba04ac20b820701e1022e33980d300c6033c0cf81430182022c1f585a50d120824057408b8ce61f0417a80d3025a1a0404582ff0d0e143c0aa408b825a1a04339867502361a1c28780ad0cee022c0ff80d3015d046e17a844105620a141d2810902f6241c09340c19286034c33987c101821a1c28782f5025a1a0408d815582aa022c1fe41558386143c1d383c90d16135c10c815503b2078433b41d981a607fc10e825c82ab08640e1850f02f605f4337868503de12144ab412d85ea034c1e1828307fa0ac415783a1074604b208dc67301a61f0406086870a1e070c17a8681069a046c33f833100da0dfc106868282371a1c33a868109b62a64553826f004a03c2060c2f506ce1104159832500bd00ee0698063019e022449a808d00a2014c1f183eb06d6))) (q (q (ReplayFast.packedGroup 6 0x92447d815f0026217c3ed80310cb6008c010802b034e076c4af831312950cc62058442862714642898259049205440af885e805b13a4016823e85ff146428983f90052029217dc08b02450a160668087008a09862af86250a9908e61fc83ef00a22ef4117c40f044b105416340a78a2614641fc825904b6011c32d83e705d20b7445f4075844a018c28c851307de0f9c12d820d00261dd43ed80ad00ea23341d9822f014d02fe0ab894c814f1454289851911ae07e41c980cb049e0924053856d0a7a15dc05f820f03c62212117c09306f62342112c25904aa093c1248796841b0fbc12d824f004e014405742098c4e081e2ff856282db05b425941dd80ea24d20ddc1f90151063e104818f12ce0a6c4b640538a32144c02984290625014e28c851300a6226a0d5c25904aa08ba0d0c42b03b9067e1ef855f0c4a17e20c5c5370a9d030e04381b9015101460c580508177067c0ed40518056146428b851307f20fd412c825500a20abc05d820d0412226c44f80c30376068409581ab100d030e1fa83f9055e030c05d85170a2a096412a820705f508260c7829d0411083602880bb07ea0fe4157802b0a32145c289825904aa237c4b3896d0536226c44f80c3085625bc4038285037502ee1fa83f9055e146428b85150812065405d81fe8187146428a85131142114c44d405180a2030c10641db8a32145428981db044a235a106c4090a2e145426582390342067c0ec42058a2e14540ce84ca81b7046c07040c3833a06ea02ac00d01b6030c1334051809200ac28b85150a2614241fc83f505660bfc1028051041a0bec19881a100aa0c6422988d911421ddc4638429019609842b843318a2a144c077831908a6115c195c19f10710c6628c85150a26235c0cf81da85f70fe41fa82b30a32145c28982fb1322235444d8313885e205a106c25904aa145c28a8206840b145c28a825904aa0814103c20d025508161fc83f50566145c28a8513040e0bec22988d911421c6c40d842904090bfe28c851507f20f9c20784790112100c170828c85f70fe41fa82b30a2e144c4c8896f11ca0a74029889e850b068409540538856201a028c5170a2a014c02884cc84df1454289851711b2146446b83f907ea0acc4508429002e238a128c5170a2a144c46c84db119d08e628b85150996015c264422d87be13a409f85f8844b115c41c420d8342082e20b84ca83b7146428981da84130a644bb42078a32145c0ca851311aa1c5c40b889b085e081600c88e283b7114c22c88368057146428a8513116a22ec015808b03b611540cf882e83ff146428b83f907ea096412a8123055e107c221418b864a062a0f2c0c301c1076e045802b07de096c12781e503b606d40cf81d9015e004c03c80510305079601588e5011624f4289825904aa07920edc1db084e146428988b507f2096412d80470cb205cc28482f10966185c29a86230a2e22e412a824f04921e5c37f8357039213a20f2c1231296043c40641e18a76154a0edc08b0056067c0ed41dd802a238a0edc08b0056144c28b88b90a2a22ec28c88b504b209544178455132210ac095880c81df105c07741d987f2096c12c8047005d070e20685190a2e107c08e8444837f099406180de8377145c28a840f099506e62b786330ab900ae28a8519034e052c28b8513117222d412c8255005604ac40681ab88562662015c5150a32069c2288513116a14241fc83e704b209242138407011206ac3b2802b0cb2033c0b982f10966187429c855100820594170884f006a229a0d5c5130a2a22ec28483ef07ce093c12480cb072607e427a86390a7215d405381e306f621dc04a88ae835314dc30c41a788fe100423e419f84b2093c0a6419588960ffc224418f91c2237c14b88e28317145c28a8415099105e613f815d84ce16f42e3415589ea18e429c85750151050e0b982f1096504b60fc839309d213d4093c621024318cc31840ed801a03b4134411b8312132a076c5c50b02038a074cbd101f5039e12c8255049e09243fb40c38afe03062f985c2817b14ec2b240bb8342132a056c24f0492078c0c340ab84d61322052c4a90806129a051c97d05962692045c4171765022628c8515089a11e2036c98d097a2672035c62b0a7d00fe2c68bcb04fd00f619f8290807700ec0f681e90e8900ee3a081f70eb900b609f85b280530f9c16e401384920f9c06240118026003c008803f019e000c00380c3005200b40dc8255014600ec3368697006200cc347869b035200f434e80ab06920d6c1b3869f0d4a0cc41c480270d3100f617a825501a60e841b083fd07861a7c035869304a2090c0d7815e807707340e98182805b00a4061802d00c6004c0078011007a00fc0678003000e001401d80890cda1a5c01880bb017a00cc347869b011601b428485150a2e0c6435280a5024e1a72052c5190d46015c4818909083209ac07686990296114c488406d818202b434e80ab07c60fac1ad869f00da0294350408b80c61a4404585090a2a145c18c845b0d49022e348869705ea034c060808b0d3a02ac1a483e307d60d6c1b3869f0d4a070c198838b07121a9c34c82dd05c20ea41638285093a11cc20240ab8d3a0bd405580e70d4201b434f408b8d2e0d8404540c18a1e030435240e785ea034c1e1828307fa0ac415783a30471030617a850b0a22) (ReplayFast.packedGroup 6 0x57413e4377801a099a091c25904aa048a1bac40908090dc62f9854886d70ccc140436981ca132a1a5c95512ba0a5c4a943438a32145c3f188550856214a173c51705cd0bae1a1896283b7076c1a5897a85cf0b9c17587e908521f821b3c5190a2a214c22a8856817f02fc0a8815912c102fe05f89488687256c19689548377145c0dd834286cb0a041a6cba10b25076e16782d112e906ee28b81db119206ea1a5c2cd13050d0e0ed8895085620020ccc5190a260662181c3030b950cc65cc85be8657114c01542e78a32145c173431981fa0c3e000852b0b150c0e30f860d0919076e28c81da80fb06d403e42f9865e09420edc80f1192224a029c5170a26007c02981db085a227a160c5190a2e0b02175c42b085a212a173c85d0fce10bc42442c190b61f94215885884df0ccc128425b81fa162c2c685f30b5a173c309828109ba1232128c281047300042e4862d0a3d082628c8517041221bc435842b10d908be4d4820d897a263a104c5190a2e1fcc3fa84290fdd076e28b851300a620620ecc1df17a906ee21488108357266c165897882db207c241881c8093262447d816d03762594009c2590492059412781e30026012441e81571349012616789a480270fbc1f3837b04b6004c4d28157059e06ac024885083770fe41f3816d05c106e62448487003d06ae28c85130f9a1f242428798834300ac28c85151146120c4168455114905b620183f907ce05b421082dc833321044488485111d0656058817f807200045dc854682db1464289825904920294251842302bd0556065804d038a021a08dc2f9072e0ff205dc511096102be2088272813b033c1c880a88133032c0fa80a880f700042b48098807f00fc07d40578a32145c20e82a50661014630e80478bfe1542013c17305e20102010c021084e014428a85130a2e2364284825b07f20fd412a808f0e36011c02b8063013a009c15785130a2a1c6c12d83f507de093c0578777009a231c193833f03b601ea013c5150a26145c46c825b04aa01441fa808f0e360d5c0e48021084e142427480cd008e188c31285f90c4218cc2f0825f014e009c13588bb003e0bac28a85130a12096c1f783e7049e02bc3bb839107be0b041bc88d306e20dcc49140278a2a144c2848021084e096c12a805107ea023c38d851711b2015c031809d02aa231c13b804d004e1dda02bc0470a2a144c28b88d904b6095402883f5011e1c6c0e48021084e14241ab84e90c4618942fc80cd02aa007c1f7824f00ae0a9405d828311860b9c26483270606234c1d583df015e0e1c3bb40bb8042015c02382a50a2a01441fa81550a2e0fbc1f384c9064e0dec1854057808e1454289851711b2096c12a805107ea023c38d81c90042109c284835709d2188c312861702aa007c28c83f907ce092415780a706862ecc264826b11760bac02b8871036e107c22280ff10c205b422880ba808f145c12a802102aa146412c81950886107c5d981228043014412d83ef049e02bc289851500a2096c1fc83f504b20954010808f0e3609bc02340218a26145402880211142007c28a85130a2e2364214825b07f20fd412c8255011e238c38d8017008f011c32e40218a26145408d886900a2145c46c801f04b60fd412a808f0e3605fc0ec81ab10360684010865c82ff055428b85150155046e0aa85170a2a046a0aac5150a26105c207832b0a2614540aa84c710d2105c20484150a2a144c28b88d907f20fd412c825502560acc40d805301b224ea0aac15506120fbc1f3837a82ab102420a80510a2a144c28b88d9003e0fe41fa83ef064e231c0aa8429056622820aac90f12da0c3c4c5405187f20fbc028822f0409030e09e893a815b0e4c0aa40a7882a0d2a02bc5150a26094402b88ce813b03340e483570106082427440758bfe15d2034c41d0565016628c8517083a111202bc0691231008e01187730ebe025c39c402380461ecc04988828093025c494402597e212ca011c09501221f6200fc5150a26146446b851711aa01d438b80cd06ae072400f8867004608340dc40238a32144c03a871703b61f6c03388cd00c6007c43383f507de0f9c12d824f068a008c3ba8239015d008e04e804b00b2240405888ec803f144c28c81db0fb6145c46a80750e2e07241ab851511ae0fd41f783e704b6093c053801f01160c640578775072607e4061804d118a008c0318067119a0d1418188d1012624a2011c5130a32093c00f83ef04b6008c057877503b61f6c05681b502fe245c0488884803f029c28985170a32235403a871703920d5c066851511ae01240cc80570632021c2ae855f0a6614d42b7854d03761dd4012801f004e20dc32d802b02de0bb402243198a32144c1fc825b04b209540958047102e005432d40a78046107c0e184270a26145c28c88d500ea1c5c0e483570a2a14240ce840909d2132422186210a66178418c82a504d61454289851911ae00ac1c7825f07f20fbc12d8259049e011c05380af005e0b0c228814c8633008c0e184270a26145c28c88d500ea1c5c0e483570a2a235c28483f907de096c12780af0eea04b42288319058e00aa061c0cd0185015e28a85130a32235c1c9838b0eea015c462434b8a2e14545df43498c4a157a0dcc7750726012c0dd81b901050c4e2d9823e83b7096c00940238a321454289825b04b2)) (q (ReplayFast.packedGroup 6 0x145c28a83f907ea0f9c06d82ad014e1324135834105d60de422a845711590de628c851505d6232c22c88aa81b7014c02a81bb01b608be053856d12b5036e00983f907de0b1c4a982bf045d014e0dd84270026146428a83f907ea0fbc02980db014e0b1c156822f08ae116444c422f8a32145444484551119036e029813d0116250425e893880a7109c1fc83f5056206ec28b85150996014c4d480130a32145c28a83f907ea0fbc1f384dd09aa225444b889d0682114c05382c71115014e009851304b2093c02980db105501560dd84270026146428b851507f20fd412c824f130225644c284bd12fe029c04584cb099225ac156814d126e0624186813d00aa209c2158828837703741bc897c81bb0a4c024828d05260824164847b0baa15e4024822f080a26a400985170a2a096412a824f0492113c24e81bb0116042c3fb834b01ba132a23dc2b71311082600989a1057a09cc07341bb80920954124805309be137410481bb067e04140db406d802601b223cc013134111a626a84e48697004c12c8255049e09244d087f7027a2592162c51b0895049626a89a881cf262415f897281b703940a640139312004c22681248113044407c4013802602241fc83e705c102260448293015f0124146401381b602240098411031d004e01485490146004c0a785190a2a0d2c07380db01120a4c1628469015e063a162c5190a2a069c06d8089058a063a1a5c0db01120a4c1a5815f858a02ba014c3f90051036e04482930092146428b84070885022606d84110026096412482c50111039e23d8479026e0af427440db81ce036c4cc40e78ade0af44b985170a320124203844502be070c08580e7001a12a413241bf801a06fa2b7c01304b2092420380898112059206dc0db0adb12f44d440db8a2e14544c7840f014e2ef44b984c9122a0c3400582670b8a1604045894501b60454475454980921464289856c8a6b068c0c481828a13113420244e98a6a0ada0afc01304b209240af44858ae612ba1a1c0b100710b9e08880fa8583056407c412580920166207840480270834045801312e62514092840700b2042c47589a9001a12f44c78bbd01b62454284857e824b022c4a28965090a004c28c851304b209544cc84e9129e04940a9811105ce1f9c40987eb09060d0c14182c109ae26a2274c08b0092096412a812b020912a62e2858101b50e26090844a841b26a4053820c855f097c006854883b7076c1c440138ade0abc0098982871302fc27442af855e15bc009c3f907ce0b6c4b2801311f50abe4ac82af02ae23da1a6c27d09521742157c571055e04dc4ac89750a2e1464024840708860a4c1c4827d069a04c2157c5710a2e1464024840708860fe428a83f5034e0b14157416d8a32144c0b64573835219122b8c57108220fe41fa82c5056209ca2b8c3f507f20ab42b783e705b612140c78198890b15bc4d240db8a2e145406d416d837205b441041b9837214642898831090a20d20ccc5190a2606640dc8849090621322b7c0490a32144c22684a48adb1134251456b8c7212da2b4c1d10765159e1ca837a82c7058c0b28177020d159647988f507f908e611c827c8ac70b2c15b455f897604840a34557857e09a415cc2b9061a0db41844555861a0c1a2a9c41b08090c16186830482eb080c0ba825c8aa304fc273454f85ee0a3207bc0f709c5141e14e85068a6b14d42ef454d8a4614942ec84f08a9315240038003148d15264e3800b1365151e5d280de8a8b001407f84fc8a870b5c153828c81bb062406e44ef859a13bc13e4541812e00e2278c29309e114fe1b68329061514f618f83068a4b1494132453b895610c229cc41f02b6047c082437186e2166229bc1ad01f914d629881308a67043c280452f800a14b2295c36d057514a60a880fc89ff04f427f452788161012292c5bd000114860a8813080e30204001807117b20dfa099c1df0265147e310851b824212ea284c0030a59141e15f800704c914164dd800714f113c6278828c8a070454280c00501bd13fe2918001173e15e4071c13301c613b60ef84ec89fb0424083814f0216165409844f9826213d6085814f020913ce2fe864689e30b2415b44ef856e0a4c15e827284ff10b45d0827e89db06240c244eb859a0a02065c1a908b502b606580ac825b1434096438989020e22274c049178905561a8815489cf143c27440a9819602a2272c50b09f9138e28584fe89b7143c27244d38a1a13ba022c0cf008901060678040896714442594087819a021a041c0cd0105021606680848977143427844b98a1a13b225bc50d09e512be28884ae896317fc2e944378b5a10da254c5ad0a85129e2f985408913186c2f144878c36168a23fc60f0ad511f630f860888e718b430143df8c020f7a22dc5fb07bd112e2fb83de889317d41ef423f8b6e08fa21cc5b5047d000628d8000886f14bc000442d8a3e0002021c0cf0085103628b892a804f033c01341438a22050a1f9c1b91179031e06880c68797146425c43c38a3212da047c0d5011d0ece28b84ea818b034406243a98a26141a1d2c5130a090e8e28985028743145427c43118c4a163a172c23f07be0c442dc42df847e16ec2dc416985ca0f9416f416382c609140b441ff8386012428c851703fe11121c4c1db059623da1bfc52700010de614d88ea82bb) (ReplayFast.packedGroup 6 0xc2a0c7c4030212041c0c18187043e05dc0e98197009105ee1b08359051d05d6212837d06f60ef419d829082930f841f682e0828b05240a2804882db030430240a58522029c052414f8482153c115414d87320e82051c3c9014501b61dd806c826f0d641a3412785e60b82092c42502110206040801c80db0d6c0364123859e0aea063c1cd024501de1138077078e031a01cc2cf0576181c01c412382f607f4024411b86ba0eca073c203120903761e983d907b608442af40c3872602be09084b6814f0f14051c2290749022e1cb839d0611004e009817480db004c08d405780260ff2024c01304b900a605f87d68043024c3ae401f83ca099a009c3f907de004c00f820d058d007e04580210092028c02b84791332007c104829311d600a412c8255128a04ac03680a70a0615ec23981250865029e28c8515015d01260248479024a00a2024c0dd12e611e428c85170a2a0fe41fa88b71162029c22a829301860acc00f80490a32145c22281c3021606fc4a240c3814e11e428a8517116e1464458845501ba007c024825904aa039c061899881cf253c14989730116251408881be81bb022c23c802100ae004c28c851504b20954127812b00da20244058455029a1f7a057c45908ae2052055c21b09c5029e010801f0092146428b8443111603744cc406d933223ac08a894480a71d8c3e1809110e900ae38f8791012a1e32014c0a7005500860148021015601b4009801f00a626444c483f907ea0fbc16382ad12da0afc0c788868157007c029897713120b3447c406d8156007c029897712ba26241fc83f5056209cc15e88f900da0b340a784e88157007c029895d011602aa010c0210116007c28c80490a2e048c2224021803e14640248517088a144c0e181ff004202940a780ff045e0d2c1278259002605344c480e7015e237416688e081cf004c28c851509d220c44198453134102be4c48049015e24cc16688f0815f001427e4021849e096400981c3029a007c0ff85190092145c2228989045e00840d580e7015e0b2c09e88e10a8a05b2073c021002626240d5801f0a32012428b81c303fe08bc222810b11ce24fc09e80050a8d008600f85190092145c0e181ff045e2624127825900260534222810b0a2a039c473899b127e04f400288311066037c229802081cf007c28c80490a2e110c14981c303fe08bc00980e7127a23944bc80050471039e00f81c30a2e146402484450216049c2e5857d01ce2384499813d0a01039e00f85190092145c0734127849e0964009814d173e0d2c0dc8130807f0ccc0d6803e81cf110c149827c80db007c0298977131223e4166801313220fe41fa82b107ce0b7417f8993033201b4139818e81b714cc0028ba481870bec22240bf910202443b8401f9312259420085130092146400f84a3059212940a78417017e0d2c27440bf882a028e00980e71341007e204801e80430adc2ee857e803f007c12c8255082e04aa00fc4790186007c4d284ab13120afc204841512d9007e4d2801f0042030c23c84ab017e028c28b851501b6049c45288b7050622b426b84091329049e00983f907de09b416340db803e02fc28b851507f20f9c06d82e11181036e00f80130a2a0fe41f780db044a223206dc9a508f2030c255801f095a02fc051827906a6036c2588627082a004c28a83f907de0b1c40581c709cd036e009851507f20fbc1f3829f04be0b1c17088a481870fe428a8519003e11e400983ef082a0b1c07388b2803f11e44d28409003e12ac4cc401f803e10241fc83ef002610541638479082e146428b899912e6039c4a2800d11622024061842f04c902fe20a89a50026146428a83f907de0b1c06d802b017e120c45940db87f20fbc4d28989059e11e41fa83e7057e159205fc9a508f20fe41f78013058e02fc00f841713120b3c16480a30092146428b880911620a3414980db09aa250206dc3f907de004c16385190a2e22c400f83f507ce030c2b280d9801a0992061c1c70b8211f422e84d503ee036443284c711520e2c1a784bb024e136a05fc483065502be49b82cb1265028e4c480a3082e093c12c8013029a0fe41f382db08f226941f780af03720fcc22c8225034102be20b824f04b2004c0a683f907ce0b6c23c85190a2a0d2c4b288331062114c27440ab8026030c4c840a7803e114c010406d87f20fbc00982c7057a0adc2ea8be700da12ac22e8415014d01b61fc83ef00260b1c12c824902ca0f9c170824f00da102c20c895d1276053409e816c80db0fe41f78013058e0af412c824902ca0f9c17080490a32145c055836702ae257402b844312aa0a4c03640ab87f20fbc00982c7057a0964124816507ce0b8412a824f02da053405584e912ba015c0e1895503b60ad2055c0bf02ae070c4ae40a787f20f9c1708053015e004c28b851507de029c05582c6814f0964124816507f20f9c1708367026e029c4b081a108b20fca053c157027a022c49f406d859a01565d582b680a7014c02a80a700d9015600980530376145c28a896f00aa2ef42648911061a002c13385c50b02022c28b851509960624009893d01c2045447240558a2e14541fa83ef09920814193405380aa06ec21380130a32145c28a83f907ea0fbc12c824f00a6036c11782c712a60ab415f888911162094215814d06d21fea06dc053084e)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc24c849f0f5a082405080bb048210ac3d187810256069415940b5805a0dcc4c340a1884e01d4068802d0406020c10283570392034c392838704aa00840fc80a081670fec12b84930785020e05c80d100ea00b406980b3016a020c1d6825c81730344069850b04b902d60688075005a080c1fb825306aa1e8c1d980d101ae194422082210f0102761fd8257013902ce06880d70ca20fec12b82f105de1eb43d1809d887608aa041c02d01a2034c03a8725070e035c328820301920fec12b85fd08960f7c31c8bf30bd2078405e80830f5a08ac0f2843b0f021e8c0b88240810700b406880d300ea1c941c380d70ca2080c0b980d101ae19440698725038e1ec425f84c10f521e740e081f10482027203ac24d07e20e8403a80d701a600b4049864d01061d6417880d1041a008c28583af040603240108385133e268c2558997016608140e48357045902ce06b80d30c9a23a400b80150ea2110439d407581ae034c01680930c9a020c3ac82f101a20834011850b00ea0ebc10180c9049a0fc424084e30c8e0e8401083850bfa0d5c10286410242191c06480d3070a12ec2fe81f306a21d2c261875481070344069820d004601d406b802d012619341d7820307f6095c1e1822b0902109c2718643027e020c10281e50153088439d408383920d5c273407581a60344136402d81a2034c01687ab010621f403a821b042e008c054883e80eb034c016875701a21eac1fd8257010621f41e18255017e07e41c9848101aa1ba403a887f06ae072446d80d70caa032405980230772138c32386490bfa0b7c174816b10f2125c41f40b387f6095c1e180d70caa03443d580c90152124c41f887902d60edc17482e481570ee405540a18a3e139a041c0d5005a1ba403a887f11b6034c3ab80d70caa03443d580c9049a0fc405983a1017d009e05a82f102e60b9411f80a1008e081c01380b1010502d60b980b4816705cc0e481f9016602d605c80b7047e011c01340b383f20e4c178817306ae072417283df016a0784013407591b600b406a86e901a6035c32a80d10f56099403a81c503821fe443181e5041a21f401182f10772035437480d30eae03443d580c90986130443d80bf071a0d441624075805a0a7c132807501aa1ba4069875701ae195406887ab019208fc0a38207024202cc3fc801502aa092443d40b3805a0a7c132807501ae19540f280b305e221f214fc0d10f56034c136c21b04b90996069802d0eae03443d581f103f2218c26080be8167035437480d30eae03443d580c9047e051c1038121049221ec1c68351009a0b94059808284c7011c1204249897e02fc1c984ba80eb035c32a817102e61fe40f2887c805b035c06880c903ee00b404881eb0ca601d41ec83d306a20d541ab87cf0f7a1f54117824f04c20b7c0b881730f1209243e9426181a2070426187a0849f034431d84bf049d08be06880d304c101d6068802d0122034c03a8789045e0972022c1c502e2005411f8047008908be0fb81c501ae0344048865302e200540f580c907f6095c285821105be08fc3248047008a0f3c17884e30fa612041e1407581a200b404881f7045e01d40e481c10faa1e840f287d3034303440698091041a008c06b865305e207ac1fb8253019213041d981fd0fae109c4d384bb0c6e18e40d485fd09f6068203ac0d101a601d4130c21104bb0834011425987d2091c1d44255849a0fc41d040a987f6095c24a83c280eb00b4048822f01ae034432980c901a609341fd83f104ae01d40b581730f361f4c1e182490902125c24a87bd0f8e008c17783b50742138c0fe84f280eb00b404880d101521e840fb80d70ca6032411781eb06260d2411f8047048201d416f85ed0c76095426287cf071a0272054c0c9005a024411781eb06260d240fb804b0152021a04ec04d010e027418a800f0a49095601681eb012203440fe824f89761f5a124c3fb04ae10fc1154241802e0bbc022422f81a2144428787d303ca1f52054c0d1005a024412683f1015214341d087d6815300b4068809103ee035c329800f086e171400b87bd009607ac06480d3047e01d404e805301521f3c131822984d625c2054c38d015100b61f8824d01a600b41d08770844b062c022402d81a2034c398820f03ee07b4112876f03920d5c28680d301ae193c068873107d203241fd8257048e267c1d28023077200b4213822b0eda05cc25580f6805b034c28680d70c9e0324114876d02e600b2114c0d101a61cc41dc83fb04ae0f0c24084e30aa2190a112c1f707ee094c11283b2844f130c3b4422581a6035c32788e9002e00543b084410e7d088600a88e8841b0fa412383a48413035c068865102e61eb2102c0d101a61ebc049875a8043034406980208407034406980d50cca024c33b41ff8ede02443ea41fd81220e4c3eb41f781a2034c06a8683012219aa0f2c3fb04ae10f4115402180421ec20edc1570915074e00682c283970a3c17a829081e3123c17b83ca81df0b3c5dd406987c60f9414880690515031e10e80f1018e03ba0e3c1f90975070e1fb83e9084a0d1a0dfc5bd0af2099c02780e0803f0134025801e8377074c0e581068373101c2a941ab859a09420d0c17305e202ea0ccc1c906ae02141308042818b072426d407780ee061c5228221018a0cf40cc4077844e01dc06281998782) (ReplayFast.packedGroup 6 0x10c02380270eae0344398820f01aa19ac01683f707d2094c06482470a1e07240cc823f00c6019403381e90e9e1dac3a181b7068a119c23a8074808b035406980190cd60704260874c804f007c0698019124e034406b864f0052009c1c7838b00a61da402c8091008a010a048c0d501a619ac06b864f002e003c3b085250451011606980190eae00a40f6802d08a201142a5405981a2034c00c873101ae193c12b824700621d240b2801901a6034439880d70c9e00cc3b380310e92249c1068023003e1d5c01684510902125c055848501ed011609084d2805f128412c40278052034c00c875703da143400f80d10e62083c06a866b124e00b422880c9096e18e431d82df0392070405c874d041a008c1dc85fd06a2089a00fc0d300321d5c0688731041e035433580d70c9e249c01684510192095c1ee83d505da0bc4174805301ee1d9c238846308da00a401d84b70c760b7c0e281c90e7e02e421e80f100b100664938027003e00bc1178018805f035c0688927004e024401680d30a22143407b87d708da11bc017401f81ae034449380270122194c0b980f7005a034c0b7802b08d611940b5879b013a101200cc0d1124e009c04881eb03ee032400c83d306a20d5c3e780b904c20b7c127401981a2249c013809103ee007c0e481c101721e8400c81a101ed007e06b80d1124e009c048865303d607dc016845107ee032406983fb08720b7c0a3823f090e12240d4863b17e6098c3de809f008a02b400f82e503fa0e441c680530f9e11b413580f70566109c012401f924e009c04880d10f7a07ac0168451079a02fc25780f7003e12dc014401f81a2249c013809103d607dc016845101a611bc236802b0f86050404c82c303a6007a05fc0d1124e009c04883e901a60fec123848105a61f1c17182830fa20ec41d48022815b032401381eb028e027c06b80d1124e02440c58652813f035c0688927004e024432981eb005a114406982ed05e2014c07b846d018600a2013c927005a035c06880c901a60fec12b80d50f561ba432a809f015a02fc05c850f06ae103c10680230436009c43e81c3084e0f2c22681c710f203c420241c78192249c06887ab01ae195406a86e9017e02e42878357015a027c069802d041a008c10d802710fa0ee422882e90066062c0b7882308de00a41c985fd0ad5062e21c818b0081070e2878451025a139c440862908de0b7c0b78822817f249c14f80ad013e035c32a80d50dd203443d5802d08a20324069820d0046142c05f887d02e6009c16f83d306a218ec43d84b7097e2202056c09f01aa1ba40168451047a07240e080b910c61304261802910f60134056409f924e00b411a823703ea07c404f81f91046218c440846f10fa070c06b865505e20354374828506a20d5c43d84c30171070e411802d08ce218c06b865501aa1ba41298257002a005c3fc887303730394118812a834b12dc1768388804b05cc17880248287034c06b864f0eae249c016816f02e61d0c23780f681970bc4065814282c30344069892702c202a4049820301aa12fc260805d0f52013448940a9924e0584101802d08a2034c06a80a9097e130402e8755009e1d2a054c0d301ae193410183f704a600841c284b90c6e06a41d9842702861d6421e80a882c300b4493845107ee094c06b80d101a6035404a80970c96197c0b0873703da134c31b81a90766109c0a18733087a088438e416181a20354069865f097e130402e872d0e46013e027891281ef0344069876d01221f4a00cc92707ee094c1d981f701ae10f421d80dd11d2005400c865681bb0344069873f01221e2205fc3f704a60ecc06b865501aa1ba421e82210ff102f622680588173249c05c887e8053249c06880d3005102e606880d303fd02d622684b508361292059c44d037102761fd8257048e12441e5841f02c1020e0b984ae80eb061c202830b036a070a016c02d124d00d6112845a805b02d4069802d006a025c06b80d1012a192c03a873305e205cc28880d50cbe032412a8737070a07b425d86390bfa0d441ab872d0e6a130c10687230046070406e4075805a00d404a809701a2034c1fd8257078601d41d683ab0046124c3954075805a00d404b8095010601d406880d304aa1cdc0f683850a1a0324162408381a20354069865f06aa0d5c393809d0e6901d601a80d1005a025c04a80d307f6095c1e182550e6e07b4286848101ae192c06a865f01920f3c17482ef0e561c9c0598497013a008c3908735042205ac0e480f6806b00b406b80d10192034c12683fb07e2095c10180750e4a194405c8083040a072401a83cf05e20ba43d687a7078602cc24b83a10902008c3c98021043205ac0fc80f6806b034403a802d0406034c3928083040a0d5c05c8387019200d401183ad017717f431380a189aa031201ac3e9048e0ea405c802d0406020c102835701a2034c03a8725070e032405a85fd0c4e07241fd8257006a08ac21384e6806b034403a80bd0f4e120405c802d0406020c102835701a61c941c380c9016a0f7c0f084490bce17f430e80d70ca20fdc12983fb04ae1eb410480a10176090421587a30f0204ac15982b1083209e421082d5006a1e4c24d8404817b120405c802d0406020c102835701a2034c03a8725070e032405a83df03c217f430e80d70ca20fdc12983fb04ae)) (q (ReplayFast.packedGroup 6 0x2fe0a98318817715a426740b9967e02de25e8b4c815f2b0425e8ab2815b2a3425e8a94815706b417340a9816202a41bf4085816202141bf40a997b201ca052c4bd14e1028611183a8813f134426481d7023502760a9830f0a6d026e167809281332f3c5ca409782220232044c293061a099a02ec08900b9025609e81308127055c0ca4089857e0222048c1570269023618782c0811303042ee84f101b1013e0b6804e810f12f4526408588fe026a041c11301f102061668bba80eb0b345d6406581620192033c55904f90196199807280bb04f42bf859909f22ed202cc52d0b321482029c13d0a4101461688250809f044429d404d897a2782023c29b069a011a025c2970471011e004829b022a0202022c32f0501010e1de856680830afc2a6403b8216038201ac21d043e0492010c33705520082019c1b5030500c60a98088805f24d4046835f051100960678024805b1084052402b801a06fa014c417018d00560b98014804f10541928274804710842a14021884a0a3a00fc007053a099a00cc39f0741005e14b80d8802b0bc402080510105003e06880d3124e097400f89270032003c04a80d101aa034c04b865f03920d5c06b864b0a1e00b422880c9075a084400a8737070a07b425b86390c7617f416f82ed05e205bc394873308e200aa00ac00f042200641d6801f124e025406880d501a6025c32f81c901ae192c287802d08a20fdc06483fb002a0e0c1c087290e5a11b423b8733005605cc0f4802505be109c21486490e4e138c272826b0906135c156872b05061cba00ac02d124e00640078095012e005410883ad003e034406a80d30cbe0d5c28780c9089218fc234401581a6035c068864b05da0bc4394846d0e65003e00f850f0032249c016845101ae034406480d304060d5c0178093070e19441068023075a003c00b82ef0052009c2fe823702de18e425b802b08de0082007c01901a2034c493802f0126083401183ad01ae19441c3801f04060d5c28780c9001e0bb405d400f8032249c017809301a21e8c069802d081e083401183ad070e007c10181c906ae143c22883f707f6095c3d2800f002a097c013846308da00840968427055a11841e5402781a2035c32880c90f5a08241788034802b03444938019005e024c1c3801f040607241ab801504521ea200ac04d010e0c542f4855c801f03443d287a301ae19441ab850f07ee0fec00a800f0f02149401380330566188413585e90f52013418a402f924e006410180d701a619340178017001e1d44018838307021d4c29282290ea900c600c892701a2034c39280d70c9a080c016820d0046086c1d7801f03920d5c28780c9006200cc31386290bfa0b7c17682f10ea61d64238846d007500ce1ab80a08063034c06b864d124e0064101802f002e1d4400a873b005a05cc0b7816b0eb21d043a3843f08ca00ca017c0d101a6249c016820d0046006439283af01ae193400f820303920d5c28784510192010c0228759005e08dc0b7874108e211bc3a981a5004100be06980c90406035c32680d10e4a0ebc0228759043600c4017404582e60bc40174043924e00641b78986806700b41298257025604a42098101080900be01783df03c2010a018c0d701a6193422880c907aa0bb43a9847108da00ec01082df0c7612da013c0d101ae19440648427087e009a014c01705de00d2013c0cb0f59007e0148019124e007c04980d1012a1ebc1c3802d08a2034c1fd8257041a05840118021075a07e425b862f0c7e009c119820909c610f424083ca804f007c4938019012a024c06887af02c200840fc8387005a114425b8637035200a406b865107ee094c1d98427087a009c25987ac80530064493801f0126034404a87af01aa19dc06b8651070e00b42288781038a00540b0802103f212dc31a83490ce205543d484c30f3a012c0c6402785e20bbc3d6843b0f45007e00c8927015203440698205012e1cd200cc92707ee094c06b80d300321d5c327801f02e205cc39f80f7004e02e421e83b2804f00b400c801f124e034c3ab80d70c9e05cc07b802702e21cfc0b587490476034439880d50cd6094c123835700520214031806503de1d3a014c019003e050c01480d301ae193c0b78743005a249c3ab817301ee11c43b1838f046e1144057855c805f02c405b819f0109009e06980d70c9e05c439f816f0e860354335825304ae005c3b0843f029604aa00fc0d101a6006439880d50cd6035c3278757124e00b41298257004e01140588047046a07a40f387430e9a119c26080b906ae007c0428015002e1cfc0dc8760803f00b40698019004e0114068873101ae193c018874900661d9c0178757008e079c3a684c10172249c0f4874308de03dc01180b7003e083c228855b0ac218fc0d4804f096610ac06e404f81a6095c12384e509c61364240874f01fe059a022c0d300321d5c06a866b01ae193c0228015001e1cfc296857f008e07a40f3874301be1d3407288ee808f035406980190cd6009c02380b90392143c3ab80d10e62083c0648313027e035406980190cd6011c05c835701a2249c10680c509aa008a023c0d501a6006433584c1097e1d343b4805d009d0116013801f01a600643ab80d10e62083c06b864f0192010c023805301720114260874d11b6079c11f405381a6035c00c864f003e) (ReplayFast.packedGroup 6 0x290403889c48043008c0688021028e03fc099418d88be05b41cc8174826b09f40ae85cb061a176429583088237077c5d440f5853200aa018c30f0061036e09e80da8097046c025402f805e03d208dc06d015d03d619085f1060e079419c833d06f60fb404582b104e100be01783210be2022c183833b06f503b618f853d025e07e40df40bf86120c1c05ac36d06522eba04cc1d50a79012e554804b00ff0bf4057404b80962a645588aa3001a2abc54e8099156a04440718ab9017a2af4187807e81332abc54e800d01c62ae40598099157a068c05f4099830e077c05980991579029e0908aae813b0c240f2830680972abc04e8a9f153602bc552811b154a029c5568ab7017a2afc165804a814f003401e8ab7017a02ac53b8abf0b0e029c0a98b9f040902ae53b80ab156d027655780b5153e027405781211535027605781a315362a9404e80b3155a03b455f409d801a00f40598abf013a29da05aca9f155e2a6c07a80b5015e0486552811b81c62aea07acaaf1536081c07a80af030606240c68aa501c6270207ac1ad023602bc01e80e314e902d654d80b5030606240c689c4816b060c0c981870312078c09081df030202d407a85d1155a2afc2708b9681eb1604298813f01ea04d4552420795360dd4226800d030e077c5528099157d046e08d8aa081c704f415f800d01c50816276813481db0b2c0a9825a81c7038c15c80ec828b04440eb8016823700f453940dd8236051406e4061882a067419287bb00c104a614c8376813f027c094830883ab0cec19b8415063e07e40ea80568407007c198808282530e641bd41198336105c59981e9025206d408c8201030907fe5cb82cb060506de165815303fd047e024811f036d079e14b81e6834b0eec0d241ff85362f0c04141cb884602f20b2c9d713da04444e6401984020062017c16503fe0c8419d833f04e20a8414182870396015c1cd802e83ff0c5c151827083fb1dec04f41fb873213220fcc415013e0e6409741f7827a2f820eac2a104e9074e15281c882f70a4c0af40f98bbe03e20a3c425060e05ec185405b979a051a017c061005e016a0c9c18703f6060a0bec1ad015100be0ea802e82f306d40bc4133881205e429c81af036601240c985db030903b613480ed0b8206245cf81330309056e08881d305cd03fe19d831d00ad03a6184840f081206140a680fe814f04440d680e88147029c05140f188020ffc024802d02b604140be80f08147028c14841d985a20d9404841d186520db403a40e1800210b42bc8b9903a2038207ec1510a5a162c07e81a303b2061a0fac10f0191074629a80fa81ff060c26681d101fd07ce00681bb8a4610dc2ec80f98b8a155a064c151019100a607c80290376060a0f8c2d106d507be04a8371068507b625e8b5e83d700144de41e9899613441b18568831b001408780e882f70e540bd818c839b045400280e08233073408c4129848604a2016c42300590536100814c83cf0b3411c40a1878a0282071c5df0a6217542bc813d01c507961dd834707d60dea0c9c193032e012202fc19d0646017a0f0c2cf0a82048a0eec299059608e20ebc5c50b0216fc5cc80fb03a714d409f406d882a01b20e7c1b5021304240c1410b966615a40854035881600d20e5c30b06120cec18d80568393105418f8274838f0a64003827b05760ca41b6830504cd064616c8190838b06740c1412d833a06140968182838727340e0c4bd13a50396072819d03710396003800d0372003c4e984bd03062734191816101ca017a0dfc3bb06f506e600782ae823306dc08c8048825309140d9812881270b4404941b1942e12f450c411b835e046a074c0e901c106a6194855504cd04960da812482fb05f40e68048834b0d6c02b400f801e2cca0d0c43b0819067e20084c8833303341ab85fc8213042407c81bb030e07ec10f8048832b107c0da840902f210120c8c2d700ad063e0068009165e0c8452e401582a2054c00a4035864200d2034c3bd00d106362128b1303960ef402b418b883a00f601e833f00870c1c021830a80db0c7c01ac06d060d00a60c38183006a07ec024400f801e00a2036c00f00d90516007814482f3003c0c74013801e004a02bc00f00ad0126007804882ef142c10a831282e70b3415d4171882214220b7c41d0a4d05b6191819d09a105ae04c8153085a077c5d8416782ae2f520b2c321060d05861918306825b068c0ef812c82ab162c07d414b8bae177c5cc81478a62050e2948bdf17a505060058436825b04b45e9413f801a0382098c005174d04b65cd8528801f0fa41f8837b001d04ae1688280801f003c126824703c5048611181e2823706440c1410b8336105c2674107852e05e2081c3bf061503fe1d9811b06c60c1a07cc10702ee0422016c15b020a05f401640f7829a03ac1d040f1894a0b641d24029833600a2075c31d061103960e780e48183073c0ee404b801a012a03fc15301f1007625380c1003a099c03f830d00bd03961af81dc81bb066c06e40d9835e03640c140dd882e03aa06cc1b103aa01e206bc1b5020500a601481848057002c035810f0056007206ac29b047101b613a827700da0c22069c2a70a9e110a068c41d06e900962888024819f001c4ea403b831200ea065c1a3015103265db842c818f0f141d140c5861e2f02061c30f0a51))) (q (q (ReplayFast.packedGroup 6 0x2b6c009833f028e2b1c0c58af5060e0c3450281590406272a015c01316fa004c50f801900ee2f1c0d1833f060e0c340a3801316a60034021828b0526099c2df8b9917822c7a00cc013002e006457b8a0515f229ec0158ac715b606b40628007139500ae56d842501ca032a00cc0170026012400c8a1d16f62c7401589e88033004c50f804900262d4c006801316fa2a2c00c8b1e8093004c50f8013084a051c194810903462d4c00680a91515004e036800f0026012400680ce80b72b8400389d080b307ac282404995ca009600289e28017002c501800913f9002e006800b13f5007e00f80fb1359007e002800313f5004e0078025003e004c514816b1419009600f8a090842012404c801f002600f405e8025144a07cc5094025804a2802024c01f084202f40e98a09142a289c0718a0c804b06b42968a230b160b9a00fc049002600945868071084202f404c8089003e2b8c02d8b06803f00fc00f4049804a004c041805900922e741b68b0b01462b6202cc097173a0db405d8111007e01645a540bb971a2d0c051c14b0245025e04b8a85007e2a3a041c421017a00f404c8082804b004c01280fd1699022659781bb168900960098089004a2c2c0b58ad8804b004c0c58097150a00945494097835a03f40628b4a8113074c20e818b017a020e0098083150a2a1c548805b80b603e2041c1ad01862cc40dd8b4680af010c02b40719726025c5c74049950206b40628b0a803f2e2c5a080e316b100660d680c48027037c00f8425028e042419b81b30ad2004c0cd810b030a082c06080dd0031004e00f842501be0264024803d002601c45008a95150a26fc54982cf02ae2a1c540829d022a14bc0444071803e109406f80830212068c0a3832900e21094065801681131814308843309aa1232024c01f01be00b621280bd0212051c19b8569035e06cc051802d0496065c0a78185040207a42668401063a034a016c0f7009203c4264802d063a064201cc1570071020e1918161066e03440e2819d0175015e18380890511007e02b833f060e0c345ce836d007a037c591801f063e2c6200fc421086e2eec50585c5059e007c4ec40578106108454f80571629020e06f80eb01062a7c58a80bd00ad03ae0768b1881cf02f45c840df801e109c00940cb828e042419480ca812b04f42bf859901be13d404a40d38322128a060c11d023102be068813280bb109402e408b8a1e066200ec0070039017e00381dc8027004c5a1801300be2c52041c1bb1649017e07f8a0d028e0ca420e8109034602a40c58a848027004c5918013159a004c07f805f01662c9407180e91631017e0c5805795062c9c04d8a0a8027051c19b84250212017c0108425021206cc0d781470676073c009828305c2052409382f702ea0c24204837501a6111c22784bf023e039c0d34013884a04240d981af028e0cec19b828d054e015c045840906ea03ac18e844f073213440cf81fd0342041400981a680e326c403889fe80bf073c0d183290182017c54789f300e229b200ac113053a141c00a808280a702bc2b140258a5a16640298024821b0f441a141078532001421b827f0b8a0ca42aa812881f700244d540c988be07440b0405980b2048a012c2cf004902be2ee801a81570b34013409f800a002403089b480b31474160402582a6016404f8437019210b404b80c50276084c309810d1792076c0128036813f05440bf409d897a2b5a046c009000a26d200dc5990b16054c08d8b94802b10c400a801a80d3162c2cc8142809f0014023c10f0a5a162c07d81a303060624098403f82220322018c00d000a277a015c005021e0232014c017015d008e1658120802f008c0148a9f0846109455780ff1536027c1ff8aad157e03b409982cb155229040068297002e0afc55d89c5008e05740188a768053027c0768aa9005603fc54d8111013e2abc01f8aab052e05140eb82bf06ee2ae41868029013900fe01580ff1536044404f8aaf155a05140eb8297007e0afc1bb8a77157600c618680288057027c0768aa90046108407f8a9b00562af44e18031154500ae01183ff026629040118421157e2a6c07f809f155e271414e804f00562aec2c180ab173a0cfc01480690acd03fe04f8ab680630014018404f853a013c283409f815e2a6c011810708362afc55780ff013e2aa2099c16d08be0f5c099814c813f0034165809f138904ce0b6845f02c213dc0df412197760c04128410787fe0c7c0e4812f0a7a0aac21a81fb034902fe18f80be81ff107455640b589c2137c0ff409f853204d203fc333035501565eb85dd09dd009e20a8325004e09dc14982bd00a9012e1908307016a17c2011c07f01fe008c0258ab3063e027a07fc023015e03a60e98098804701fc0114017802e17042ec8562814f0b2c128853f1775008e05780231581027e0e7809c80472aa401180a71535008e0118aa88053103c183833d013d008e02580291536073c011809d061a012c0e7800d156e29dc5568333020d008e02581090346073c20781470652063401140d1833a0c8c0744029815e2aa40148a9b00962abc06880ff1572038c55140ff809600345578aab039e02cc04e8abd061a0b2c0ae8299138503465578121155e003455681cf016629dc55f82cb04dd00a6559804b031610240c68147065200a40d1802394ee) (ReplayFast.packedGroup 6 0x2a40d181088033003400c402f89fe2e42012c00d004900ae0108011002e007c043802f06520ccc183830b06420db40448081005500be0768035000a09fc14981c8800b002400289b88043004421181cf150a005c00f802f06520ccc183830b06da008459c402f805e2cec0d5800d166100be59d81ab00ea00241b6833480430b340c78bba8023007c03b8021002e00dc01780110066003401c403b825e079429e4037803e01dc0108017006e00be549802f16ba003403e8329036a064c0c38195007615ec2c08ba1017e13ac5b94037803e005c0108077006e003401c81b500fa061c0c983290256171c2bc803b94ae00ea01cc05106520c2c1b68081151500de00f8021150a00bc598403380da2a1a010c033001a008400b801f01e601dc01484370126177c01b832906660c2c5bd836d02e500de006852d0afe10b44978437017e17140588063002602a403781a3019a06f40c181870312077c5d1813f010a01ec09c813b06da0e1c1858309006e028418683a704ce04a414a81170b220c44045817709861f72019c021002e007c014803306520ccc183830b06da00e45bd8b5b01020c840048a6e807302c41688157007207bc0338b7702f62d42019c0170052008400f803300da2d72019c2d102ae04340954021803e008400b8033001a0264194830b06da0112019c04106520c2c1b68033008b2dfc0778b9280830264019c00916fe2e4c5af804b14e1008600b801f00260ccc59d82cd09d605a42e68bd900420ccc031801300ee00a405880650f9a1f140d184d903ca060c3e584c30611005e00f8017009a00cc0f9842300260112019c01f002e004c019801f008213fc002801313c900ce5a7808716cd005e00b805d003d005e00f8013002e2da40098053032a06d401981870312077c0388b65039a2792038c57d173e024459a402f80ee06540da807d01b201e419c802f011d01760098b6a802f007c009804d02d201dc00b80b10042004c5b48013059e1f3402e800513c901761bf8bd909ba137c039405380262a22026c01f00262d82020c0131669007e0268a21009a2e24020804d003e0034029805d16e1014e020801f001a0ccc0d5805280bb020c0f38b80808301345b18425009a01040388108808301345b18053009a007c02e8425001a010405e8b8480bb014c026801f001a017404d8b8680bb013459f405396e2013604a801f001a013405d805e809b12f45b5801f097a017c05b8053084a0132029c07f00a6108c02e80e680ff003404d8b92809b073c54a402389fe2a4200fc01f16ae07b400fc01f00460014065808d135e02ac4f34023809a021c0118a21009a108c03f8415080a05e4056407f803e008c05c807f09fe2e0a03fc07f16e10136011801f144202e45c38b89009a09e40b4808302ae0b4454689f116e22e040da80b5022a042441d81010fe1020e0ca80ac809b10dc2e8804d16da07c45b7404d859a0dac5c44023812a007c01180870172108c20a840502f212f401582cd0105008e011801f813e007c002804d13bd027e00f809f003e032e00280c7897a27e200fc01f0183288404ac4bd1455011605e8b66803f007c0228b57167e108c2968095010e2e12022c01f084614b405e80b9012a12f45c8401f80b601145c3801f015a01145b88b3f0137026c0144045897a0114216852301722f242ec8b7f018200a2062c1ed16ad027657d809d13a9030e05e8a10817f171405f40c182ae07840b340bf852e06a413f40bb859a2eec18081aa8147288c0598a26813b0b3401e4099886e1744275805116f5025e004852c8113002400289b68037006c577403b806600ec06b4087884605c2041c2f9015901c60da8a8c8047017c011804480bf12f45bf405b96c6014e25e8b6a808b12f45c9401b8036015c016c01315e1007e21281b5024a06040b1401b803600b4036805680372bec05380568007000c00d801f15c2016c01389d0807b17442ef85c5038d007e00f801b00062b9407280a6806f0c2409b830a804f0a6401e401f803e033c0134011836a01f40c383290021009e00f89cb053200f400dc01b00062b844e8829900b62bfc13f832d1611006e00d801f00be070a00fc00315c9006e0018adb15e6272c003829904fe0cb457c40039616000c00d807115a9006e001809c8023077c0ec4003800602fc57d400395f600444e68003159206dc57e840b0596006c0298bd7057a09f4149827280072734165801f14fa000c0138a488007000c1378b00803f273416580271492000c06a819515f9004657d8011003e0b2c0138086803f12f4565808313a5004657d8037008a0044165802680230b2c4d98a2d05f2004400f4045859612f4022800313a5011617c8a7e806f06d401b81c5010d00de0da8195030e077c01b8003038100de1658167135a0354503401185a2055c008804507a200da041c00302d501c605f8ad280af2c3425e8b02809312f45864043852e00f6000827f0b7a06a2009c00f01d2004a016c0cf15c9008606381030745006600289e08027004c57d80190026287a00cc01300320084016803d16a202cc0068b3909fe2de201ecb51001a2c745ba80010a5a15e42c5815a805b0084009801916a600342108013002e00f45458b1f086e05f42e2832900ad00ae27f8b7680430064010802c8033004c00c802b15ee)) (q (ReplayFast.packedGroup 4 0x31a010c0af038a068c0ce89f1003b043c14c801d02a9005e0048003002e00840528a6a80430024001800d0042000407a80c68043005c006800101ea27c200bc017001a029c21b8107017e27cc00fc0b313ed005e071810713e9000e00480170006003c05780568007003c02b800f000606e405980431609005e00b800f00ad005e0078009002e003c05781b903762bea00bc25f002e009c4e74009803e003c0088a1501fa00240968a62803f007c03681b100c229940078011001203f200fc06d001e00440608069012e0184533841500aa01a200ac0070029006e00581648033000c00d40118022282200bcadf000e273a008c05700da00b457d80c9149e2b940a0809c8017005c036801100162822008c00b00222c0c00c800b005900660058ae5001600640018423039e2a0200cc00b00322bec07282cd086e174401e836b13a50066005801116020ccc072827f0532273200bc00b16060046024800b803e005c00880210032002c2118023001a2852011c43709fe030c05f80a28017287c057800b014e28a200cc0110032007a010c011141900660098a1a802f01b400f40118042004400b80190846073c01281cb0045009600680588033007c0088423039e004c01d40178042004400b802b0052072c0128333003200ba012c0250846) (q (ReplayFast.packedGroup 3 0x252000c001000600140068013001e05ac07084ff021e006c00f89ee800b000c0008009002a01840028047018d002600080030012004c00b803113be07d45074017802e004c5c082a502be113c0b7401780260184046803f144100262108013002e277c507810f03ee002200bc0170842004c0b880db1709005e0098061011a03f44d7401580260312004c0bd16a9000e000800f0026015a000c00300b6000c000804f13c900060018009001e02bc4e4801903722b9c007852d086e06ec000858b0c0a1714576806b016600545754003802e017c00b800300122dc408389ea802f00240018017038a068c0ce8021003a) (ReplayFast.packedGroup 2 0x180010172002c002800d001100160028006801b277403681071661002e0008003801e002c0014007800e004c0008b34800f004c58d4003801a2c6400180131636276c5948007097a2c82003c007004d0036036800380062c82004c00f00210016007800a800712f4594400180060014006800101fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18912 : (runProg 6 (evenMask 217) (s18912,get4 s18912 0) p18912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h68 h69 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u71 := (R u70 (R u69 (R u65 Z221 65) 69) 70)
  have u77 := (R u70 (R u69 (R u65 Z225 65) 69) 70)
  have u85 := (R u70 (R u69 (R u65 Z226 65) 69) 70)
  have u101 := (R u70 (R u69 (R u65 Z227 65) 69) 70)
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
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s18912 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5376,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1549 96),(R (R (R Z7067 u61 61) u71 71) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2507 113),Z3764⟩,⟨⟨Z567,Z5745,Z567,Z567⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7319 u61 61) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2787,Z4931⟩,⟨⟨Z969,(R Z6176 u77 77),Z969,Z969⟩,⟨(R u57 Z2095 57),(R Z7550 u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3236,Z5029⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6612 u101 101),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2349 48),(R (R Z7822 u61 61) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3496,Z5197⟩⟩,⟨⟨⟨(R u70 (R u69 Z276 69) 70),Z5430,(R u70 (R u69 Z276 69) 70),(R u70 (R u69 Z276 69) 70)⟩,⟨(R u96 Z1601 96),(R (R (R Z7157 u61 61) u71 71) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2613 113),Z3859⟩,⟨⟨Z678,Z5788,Z678,Z678⟩,⟨Z1845,(R (R Z7427 u77 77) u85 85),Z1845,Z1845⟩,Z2833,Z4947⟩,⟨⟨Z1028,(R Z6312 u77 77),Z1028,Z1028⟩,⟨Z2171,(R (R Z7617 u61 61) u125 125),Z2171,Z2171⟩,Z3320,Z5059⟩,⟨⟨(R u122 Z1353 122),(R (R Z6688 u61 61) u125 125),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2387 112),Z3530,Z5242⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5543,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1643 96),(R (R (R Z7201 u61 61) u77 77) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2674,Z3882⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5835,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R Z1946 u6 6),(R (R (R (R Z7488 u61 61) u77 77) u123 123) u125 125),(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R u122 Z2985 122),Z4975⟩,⟨⟨(R Z1121 u6 6),(R Z6396 u123 123),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z2236 u123 123),(R (R Z7676 u85 85) u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3357,Z5091⟩,⟨⟨(R u32 Z1425 32),(R (R Z6788 u68 68) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2431 112),Z3635,Z5275⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5586,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1723,(R Z7249 u101 101),Z1723,Z1723⟩,(R (R Z2759 u50 50) u53 53),Z4905⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5996 u68 68),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z2027 u71 71) u101 101),Z7527,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,(R u57 Z3015 57),Z5001⟩,⟨⟨(R Z1196 u85 85),(R Z6480 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z7775 u61 61) u101 101) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436,Z5152⟩,⟨⟨(R (R Z1489 u25 25) u61 61),(R (R Z6846 u68 68) u123 123),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,(R u112 Z2472 112),Z3672,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5386,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1561 96),(R (R (R Z7094 u61 61) u71 71) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u122 (R u113 Z2550 113) 122),Z3813⟩,⟨⟨(R Z612 u68 68),Z5757,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1812 u97 97),(R (R Z7369 u61 61) u125 125),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2807,Z4935⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6196,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7562 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3264,Z5033⟩,⟨⟨Z1307,(R (R (R Z6628 u61 61) u101 101) u125 125),Z1307,Z1307⟩,⟨(R u48 Z2359 48),(R (R (R Z7832 u61 61) u123 123) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3503,Z5203⟩⟩,⟨⟨⟨(R u70 (R u69 Z283 69) 70),Z5470,(R u70 (R u69 Z283 69) 70),(R u70 (R u69 Z283 69) 70)⟩,⟨(R u96 Z1605 96),(R (R (R Z7169 u61 61) u71 71) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2645,Z3864⟩,⟨⟨(R Z697 u6 6),Z5798,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1852,(R (R (R Z7452 u61 61) u77 77) u125 125),Z1852,Z1852⟩,Z2838,Z4951⟩,⟨⟨(R Z1040 u68 68),(R (R (R Z6348 u61 61) u77 77) u125 125),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2189,(R (R (R Z7632 u61 61) u123 123) u125 125),Z2189,Z2189⟩,Z3324,Z5064⟩,⟨⟨Z1377,(R (R (R Z6712 u61 61) u123 123) u125 125),Z1377,Z1377⟩,(R u48 Z2402 48),Z3566,Z5261⟩⟩,⟨⟨⟨Z459,Z5547,Z459,Z459⟩,⟨(R u96 Z1647 96),Z7208,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2679,Z3886⟩,⟨⟨Z777,Z5857,Z777,Z777⟩,⟨Z1977,Z7494,Z1977,Z1977⟩,(R u122 (R Z2993 u121 121) 122),Z4979⟩,⟨⟨Z1139,(R Z6404 u85 85),Z1139,Z1139⟩,⟨Z2242,(R (R Z7683 u85 85) u123 123),Z2242,Z2242⟩,Z3388,Z5110⟩,⟨⟨(R u32 Z1432 32),(R Z6797 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z3644,Z5288⟩⟩,⟨⟨⟨Z522,Z5652,Z522,Z522⟩,⟨(R (R Z1737 u33 33) u50 50),Z7274,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2770,Z4913⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z6026 u61 61) u68 68) u125 125),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u48 Z2039 48),Z7532,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3078 u58 58),Z5007⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z6538 u101 101),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u112 Z2286 112),(R (R Z7793 u61 61) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3445,Z5173⟩,⟨⟨(R u32 Z1521 32),(R (R (R Z6861 u68 68) u101 101) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2476 112),Z3708,Z5337⟩⟩⟩,⟨⟨⟨⟨Z153,Z5405,Z153,Z153⟩,⟨(R u32 Z1576 32),(R Z7132 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2554 113),Z3824⟩,⟨⟨Z621,Z5767,Z621,Z621⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7391 u61 61) u125 125),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2820,Z4939⟩,⟨⟨Z993,Z6216,Z993,Z993⟩,⟨Z2158,(R (R Z7570 u85 85) u101 101),Z2158,Z2158⟩,(R u48 (R u32 Z3284 32) 48),Z5042⟩,⟨⟨(R u89 Z1335 89),Z6656,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2363 48),(R (R (R Z7848 u61 61) u123 123) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3514,Z5217⟩⟩,⟨⟨⟨Z308,Z5484,Z308,Z308⟩,⟨Z1624,(R Z7189 u77 77),Z1624,Z1624⟩,(R (R Z2651 u50 50) u51 51),Z3874⟩,⟨⟨Z735,Z5811,Z735,Z735⟩,⟨(R Z1869 u68 68),(R (R Z7472 u77 77) u123 123),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2865,Z4967⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6364,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2208,(R (R (R Z7651 u61 61) u85 85) u125 125),Z2208,Z2208⟩,Z3328,Z5068⟩,⟨⟨(R u89 Z1389 89),(R (R (R (R Z6747 u61 61) u68 68) u71 71) u125 125),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2407 48),Z3615,Z5266⟩⟩,⟨⟨⟨Z497,Z5561,Z497,Z497⟩,⟨(R u96 Z1652 96),(R Z7215 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2734,Z4773⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5865,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1996,(R Z7503 u85 85),Z1996,Z1996⟩,(R u122 (R Z2997 u121 121) 122),Z4991⟩,⟨⟨Z1160,(R Z6454 u85 85),Z1160,Z1160⟩,⟨(R u48 Z2255 48),(R (R Z7746 u101 101) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3397,Z5138⟩,⟨⟨(R u96 Z1446 96),(R Z6802 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2459 48),Z3651,Z5298⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5707,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7292 u61 61) u123 123) u125 125),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2776,Z4923⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6116 u71 71),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u48 Z2050 48),(R (R Z7538 u61 61) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3181 u58 58) u61 61),Z5015⟩,⟨⟨(R u32 Z1218 32),(R (R Z6566 u61 61) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2306,(R (R (R Z7802 u61 61) u101 101) u125 125),Z2306,Z2306⟩,Z3454,Z5185⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z6868 u61 61) u68 68) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2480 112),Z3733,Z5355⟩⟩⟩,⟨⟨⟨⟨Z161,Z5416,Z161,Z161⟩,⟨(R u32 Z1581 32),(R (R Z7143 u71 71) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2558 113),Z3829⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5784,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1822,(R (R Z7409 u77 77) u123 123),Z1822,Z1822⟩,Z2827,Z4943⟩,⟨⟨Z1016,(R Z6288 u123 123),Z1016,Z1016⟩,⟨Z2166,(R (R Z7596 u61 61) u125 125),Z2166,Z2166⟩,(R u112 (R u96 Z3310 96) 112),Z5055⟩,⟨⟨(R u89 Z1341 89),(R (R Z6672 u61 61) u125 125),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u112 Z2377 112),Z3524,Z5227⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5508,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1635 32),(R (R Z7194 u77 77) u101 101),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2670,Z3878⟩,⟨⟨Z740,Z5815,Z740,Z740⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7481 u77 77) u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2891,Z4971⟩,⟨⟨Z1096,Z6376,Z1096,Z1096⟩,⟨Z2219,(R (R (R Z7665 u85 85) u101 101) u123 123),Z2219,Z2219⟩,Z3337,Z5072⟩,⟨⟨Z1413,(R (R (R Z6763 u61 61) u68 68) u125 125),Z1413,Z1413⟩,(R u48 Z2411 48),Z3619,Z5270⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5573,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1656 96),(R (R Z7230 u85 85) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2754,Z4875⟩,⟨⟨Z894,Z5872,Z894,Z894⟩,⟨Z2020,(R (R (R Z7511 u61 61) u85 85) u125 125),Z2020,Z2020⟩,Z3006,Z4995⟩,⟨⟨Z1167,(R (R Z6464 u85 85) u101 101),Z1167,Z1167⟩,⟨(R u112 Z2269 112),(R Z7757 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3427,Z5144⟩,⟨⟨(R u96 Z1456 96),(R Z6814 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2466 48),Z3665,Z5306⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5727,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1765,Z7310,Z1765,Z1765⟩,Z2781,Z4927⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6148 u71 71),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2067 112),(R (R Z7544 u101 101) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3208 u125 125),Z5019⟩,⟨⟨(R u96 Z1236 96),Z6584,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R (R Z7811 u61 61) u101 101) u125 125),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3488,Z5193⟩,⟨⟨(R u32 Z1535 32),(R (R (R (R Z6883 u61 61) u68 68) u123 123) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2484 112),Z3760,Z5368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1556 96),(R Z7085 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2511 113),Z3794⟩,⟨⟨Z588,Z5746,Z588,Z588⟩,⟨Z1796,(R (R Z7331 u61 61) u125 125),Z1796,Z1796⟩,Z2795,Z4932⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6180,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2110,(R (R Z7551 u61 61) u125 125),Z2110,Z2110⟩,(R (R Z3258 u123 123) u125 125),Z5030⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6616 u101 101),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2350 48),(R Z7825 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3498,Z5198⟩⟩,⟨⟨⟨(R u70 (R u69 Z277 69) 70),Z5459,(R u70 (R u69 Z277 69) 70),(R u70 (R u69 Z277 69) 70)⟩,⟨(R u96 Z1602 96),(R (R (R Z7162 u61 61) u71 71) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2614 113),Z3860⟩,⟨⟨(R Z692 u6 6),Z5792,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1846,(R (R (R Z7432 u77 77) u85 85) u123 123),Z1846,Z1846⟩,Z2834,Z4948⟩,⟨⟨(R Z1036 u68 68),(R Z6324 u77 77),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u122 Z2172 122),(R (R Z7622 u61 61) u125 125),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3321,Z5060⟩,⟨⟨Z1360,(R (R Z6698 u61 61) u125 125),Z1360,Z1360⟩,(R u112 Z2389 112),Z3531,Z5258⟩⟩,⟨⟨⟨Z378,Z5544,Z378,Z378⟩,⟨(R u96 Z1644 96),Z7202,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2675,Z3883⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5837,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R Z1950 u6 6),(R Z7489 u85 85),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R u122 Z2988 122),Z4976⟩,⟨⟨(R u70 Z1133 70),(R (R Z6398 u61 61) u125 125),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2237,(R (R (R Z7677 u61 61) u85 85) u125 125),Z2237,Z2237⟩,Z3359,Z5097⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6791 u68 68) u77 77) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2432 112),Z3639,Z5280⟩⟩,⟨⟨⟨Z512,Z5603,Z512,Z512⟩,⟨(R Z1734 u33 33),(R (R Z7256 u61 61) u125 125),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2763,Z4907⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6008 u68 68),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z2028 u71 71),(R Z7529 u123 123),(R Z2028 u71 71),(R Z2028 u71 71)⟩,Z3018,Z5002⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R (R Z6488 u85 85) u123 123),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z7781 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437,Z5160⟩,⟨⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z6847 u61 61) u68 68) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩,(R u112 Z2473 112),Z3675,Z5332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1572,(R (R (R Z7106 u61 61) u71 71) u125 125),Z1572,Z1572⟩,(R u113 Z2551 113),Z3820⟩,⟨⟨(R Z613 u68 68),Z5758,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z7376 u61 61) u101 101) u125 125),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2810 u51 51) u53 53),Z4936⟩,⟨⟨Z989,(R Z6202 u101 101),Z989,Z989⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7563 u61 61) u125 125),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R u48 (R u32 Z3274 32) 48),Z5034⟩,⟨⟨(R Z1328 u25 25),Z6632,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2360 48),(R Z7835 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3505,Z5205⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5472,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z7172 u61 61) u71 71) u123 123) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2646,Z3866⟩,⟨⟨(R u70 Z714 70),Z5803,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1856,(R (R Z7459 u77 77) u123 123),Z1856,Z1856⟩,Z2841,Z4952⟩,⟨⟨(R Z1041 u68 68),(R Z6354 u85 85),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2198,(R (R Z7644 u85 85) u101 101),Z2198,Z2198⟩,Z3325,Z5065⟩,⟨⟨Z1379,(R (R Z6731 u68 68) u71 71),Z1379,Z1379⟩,(R u48 Z2403 48),Z3589,Z5263⟩⟩,⟨⟨⟨Z471,Z5548,Z471,Z471⟩,⟨(R u96 Z1649 96),Z7211,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2680,Z4751⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5858,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1989,(R Z7499 u123 123),Z1989,Z1989⟩,(R u122 (R Z2994 u121 121) 122),Z4981⟩,⟨⟨(R u70 Z1140 70),Z6432,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2243 48),(R (R (R Z7684 u61 61) u85 85) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3393,Z5116⟩,⟨⟨(R u96 Z1440 96),(R (R Z6798 u68 68) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z3645,Z5289⟩⟩,⟨⟨⟨Z531,Z5668,Z531,Z531⟩,⟨Z1749,(R (R Z7277 u61 61) u125 125),Z1749,Z1749⟩,Z2773,Z4916⟩,⟨⟨(R Z931 u81 81),(R (R (R Z6028 u61 61) u68 68) u125 125),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u48 Z2044 48),Z7533,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3103 u123 123),Z5012⟩,⟨⟨(R u32 Z1209 32),(R Z6540 u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7796 u61 61) u123 123) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3446,Z5178⟩,⟨⟨(R u32 Z1522 32),(R (R (R (R Z6862 u61 61) u68 68) u101 101) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2477 112),Z3710,Z5339⟩⟩⟩,⟨⟨⟨⟨Z154,Z5412,Z154,Z154⟩,⟨(R u32 Z1578 32),(R (R Z7135 u71 71) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2555 113),Z3825⟩,⟨⟨Z622,Z5775,Z622,Z622⟩,⟨Z1818,(R (R Z7394 u61 61) u125 125),Z1818,Z1818⟩,Z2821,Z4940⟩,⟨⟨Z999,(R (R Z6230 u61 61) u125 125),Z999,Z999⟩,⟨(R Z2161 u58 58),(R Z7571 u85 85),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u112 (R u96 Z3300 96) 112),Z5044⟩,⟨⟨(R u122 (R u89 Z1337 89) 122),Z6660,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2364 48),(R (R (R Z7851 u61 61) u123 123) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3519,Z5224⟩⟩,⟨⟨⟨Z309,Z5486,Z309,Z309⟩,⟨(R u32 Z1629 32),(R (R Z7190 u77 77) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2652 u50 50) u51 51),Z3875⟩,⟨⟨Z737,Z5812,Z737,Z737⟩,⟨(R Z1870 u68 68),(R (R (R Z7473 u61 61) u77 77) u125 125),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2866,Z4968⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6368,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2209,(R Z7655 u85 85),Z2209,Z2209⟩,Z3331,Z5069⟩,⟨⟨(R u89 Z1397 89),(R Z6750 u68 68),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2408 48),Z3616,Z5267⟩⟩,⟨⟨⟨Z498,Z5562,Z498,Z498⟩,⟨(R u96 Z1653 96),(R Z7219 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2748,Z4779⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1997,(R (R Z7504 u85 85) u101 101),Z1997,Z1997⟩,(R u122 Z2998 122),Z4992⟩,⟨⟨Z1161,(R Z6456 u85 85),Z1161,Z1161⟩,⟨(R u48 Z2259 48),(R (R (R Z7747 u61 61) u101 101) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3399,Z5139⟩,⟨⟨(R u96 Z1450 96),(R (R Z6804 u68 68) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3658,Z5303⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5712,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7295 u77 77) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2777,Z4924⟩,⟨⟨Z936,(R Z6130 u71 71),Z936,Z936⟩,⟨(R u112 Z2058 112),(R Z7539 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3182 u61 61),Z5016⟩,⟨⟨(R u32 Z1221 32),(R (R Z6568 u61 61) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2310,(R Z7804 u101 101),Z2310,Z2310⟩,Z3455,Z5186⟩,⟨⟨(R u32 Z1532 32),(R (R (R Z6873 u61 61) u68 68) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2481 112),Z3756,Z5359⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z5417,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1582 32),(R (R (R Z7144 u61 61) u71 71) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5785,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1828,(R (R (R Z7410 u61 61) u77 77) u125 125),Z1828,Z1828⟩,Z2828,Z4944⟩,⟨⟨Z1017,(R Z6294 u77 77),Z1017,Z1017⟩,⟨Z2167,(R (R Z7604 u61 61) u125 125),Z2167,Z2167⟩,Z3317,Z5056⟩,⟨⟨(R u122 (R u89 Z1342 89) 122),Z6676,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,(R u112 Z2378 112),Z3525,Z5230⟩⟩,⟨⟨⟨Z353,Z5524,Z353,Z353⟩,⟨(R u32 Z1636 32),(R Z7196 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2671,Z3879⟩,⟨⟨Z741,Z5816,Z741,Z741⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7482 u61 61) u77 77) u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2892,Z4972⟩,⟨⟨Z1100,Z6380,Z1100,Z1100⟩,⟨Z2226,(R (R (R (R Z7666 u61 61) u85 85) u101 101) u125 125),Z2226,Z2226⟩,Z3339,Z5077⟩,⟨⟨(R u32 Z1414 32),(R Z6765 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2428 112),Z3620,Z5271⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5574,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1657 96),(R Z7233 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2755 u50 50) u53 53),Z4900⟩,⟨⟨(R Z904 u17 17),(R (R Z5951 u61 61) u125 125),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z2024 u101 101),(R Z7523 u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3009,Z4996⟩,⟨⟨Z1181,(R Z6468 u85 85),Z1181,Z1181⟩,⟨(R u112 Z2273 112),(R Z7764 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3432,Z5145⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z6817 u61 61) u68 68) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2467 48),Z3666,Z5309⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5733,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7312 u101 101),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2782,Z4928⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z6168 u61 61) u71 71) u125 125),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2073 112),(R (R (R Z7545 u61 61) u101 101) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3228,Z5020⟩,⟨⟨(R u96 Z1238 96),Z6588,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R Z7813 u101 101) u123 123),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z3489,Z5194⟩,⟨⟨(R u96 Z1546 96),(R Z7039 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2485 112),Z3761,Z5373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1557 96),(R (R Z7087 u71 71) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3799⟩,⟨⟨Z590,Z5749,Z590,Z590⟩,⟨Z1797,(R (R (R Z7342 u61 61) u85 85) u125 125),Z1797,Z1797⟩,Z2796,Z4933⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6186 u85 85),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7556 u61 61) u125 125),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3260 u123 123) u125 125),Z5031⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z6624 u101 101) u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2351 48),(R (R Z7826 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3500,Z5199⟩⟩,⟨⟨⟨(R u70 (R u69 Z281 69) 70),Z5464,(R u70 (R u69 Z281 69) 70),(R u70 (R u69 Z281 69) 70)⟩,⟨(R u96 Z1603 96),(R (R Z7165 u71 71) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨(R Z693 u6 6),Z5794,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1847,(R (R (R (R Z7433 u61 61) u77 77) u85 85) u125 125),Z1847,Z1847⟩,Z2835,Z4949⟩,⟨⟨Z1037,(R (R Z6344 u77 77) u123 123),Z1037,Z1037⟩,⟨(R u122 Z2182 122),(R (R Z7626 u61 61) u125 125),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3322,Z5062⟩,⟨⟨Z1368,(R (R Z6700 u61 61) u125 125),Z1368,Z1368⟩,(R u112 Z2390 112),Z3533,Z5259⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5545,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1645 96),(R Z7203 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2676,Z3884⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5849,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u70 Z1969 70),Z7491,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u122 Z2991 122),Z4977⟩,⟨⟨Z1134,(R (R Z6400 u61 61) u125 125),Z1134,Z1134⟩,⟨(R Z2238 u123 123),(R (R Z7680 u85 85) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3384,Z5100⟩,⟨⟨(R u32 Z1430 32),(R (R (R (R Z6792 u61 61) u68 68) u77 77) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2433 112),Z3641,Z5286⟩⟩,⟨⟨⟨Z518,Z5621,Z518,Z518⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7264 u61 61) u125 125),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2764,Z4910⟩,⟨⟨Z920,(R Z6012 u68 68),Z920,Z920⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z7530 u61 61) u125 125),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,(R Z3075 u58 58),Z5004⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z6492 u61 61) u85 85) u125 125),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z7786 u61 61) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3439,Z5164⟩,⟨⟨Z1519,(R (R (R Z6855 u61 61) u68 68) u125 125),Z1519,Z1519⟩,(R u112 Z2474 112),Z3677,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5389,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1573 32),(R (R (R (R Z7117 u61 61) u71 71) u85 85) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2552 113),Z3821⟩,⟨⟨(R Z616 u68 68),Z5759,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7382 u61 61) u125 125),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R (R Z2813 u51 51) u53 53),Z4937⟩,⟨⟨Z991,(R Z6204 u101 101),Z991,Z991⟩,⟨Z2136,(R (R (R Z7566 u61 61) u123 123) u125 125),Z2136,Z2136⟩,(R u48 (R u32 Z3280 32) 48),Z5035⟩,⟨⟨(R (R Z1330 u25 25) u58 58),Z6636,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2361 48),(R (R Z7839 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3506,Z5211⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5473,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1607 96),Z7174,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2647,Z3868⟩,⟨⟨(R u70 Z715 70),Z5805,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1865,(R (R (R Z7460 u61 61) u77 77) u125 125),Z1865,Z1865⟩,Z2843,Z4956⟩,⟨⟨Z1044,(R Z6356 u85 85),Z1044,Z1044⟩,⟨Z2203,(R Z7645 u85 85),Z2203,Z2203⟩,Z3326,Z5066⟩,⟨⟨Z1380,(R (R Z6734 u68 68) u71 71),Z1380,Z1380⟩,(R u48 Z2404 48),Z3613,Z5264⟩⟩,⟨⟨⟨Z472,Z5550,Z472,Z472⟩,⟨(R u96 Z1650 96),(R Z7213 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2708 113),Z4757⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1990,(R (R Z7500 u61 61) u125 125),Z1990,Z1990⟩,(R u122 (R Z2995 u121 121) 122),Z4983⟩,⟨⟨(R Z1143 u85 85),Z6436,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2248 48),(R (R (R (R Z7687 u61 61) u85 85) u123 123) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394,Z5122⟩,⟨⟨(R u96 Z1444 96),(R Z6799 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2456 48),Z3647,Z5291⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z5669,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1750,(R (R Z7282 u61 61) u125 125),Z1750,Z1750⟩,Z2774,Z4921⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6104 u71 71),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u48 Z2045 48),Z7534,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3179 u58 58) u61 61),Z5013⟩,⟨⟨(R u32 Z1210 32),Z6548,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2295,(R Z7799 u101 101),Z2295,Z2295⟩,Z3451,Z5183⟩,⟨⟨(R u32 Z1523 32),(R Z6863 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2478 112),Z3715,Z5342⟩⟩⟩,⟨⟨⟨⟨Z158,Z5413,Z158,Z158⟩,⟨(R u32 Z1579 32),(R (R (R Z7136 u61 61) u71 71) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u122 (R u113 Z2556 113) 122),Z3826⟩,⟨⟨Z628,Z5776,Z628,Z628⟩,⟨Z1819,(R (R (R Z7397 u61 61) u123 123) u125 125),Z1819,Z1819⟩,Z2822,Z4941⟩,⟨⟨Z1005,(R (R Z6232 u61 61) u125 125),Z1005,Z1005⟩,⟨(R Z2162 u58 58),(R (R (R Z7577 u61 61) u85 85) u125 125),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u112 (R u96 Z3306 96) 112),Z5046⟩,⟨⟨(R u89 Z1338 89),(R Z6668 u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2375 112),Z3521,Z5225⟩⟩,⟨⟨⟨Z310,Z5487,Z310,Z310⟩,⟨(R u32 Z1632 32),(R Z7192 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2662,Z3876⟩,⟨⟨Z738,Z5813,Z738,Z738⟩,⟨Z1873,(R (R Z7477 u77 77) u123 123),Z1873,Z1873⟩,Z2867,Z4969⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6371 u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2210,(R (R (R Z7659 u61 61) u85 85) u125 125),Z2210,Z2210⟩,Z3333,Z5070⟩,⟨⟨(R u89 Z1400 89),(R Z6757 u68 68),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2409 48),Z3617,Z5268⟩⟩,⟨⟨⟨Z501,Z5563,Z501,Z501⟩,⟨(R u96 Z1654 96),Z7220,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2749,Z4854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2002,(R Z7505 u85 85),Z2002,Z2002⟩,(R u57 Z3000 57),Z4993⟩,⟨⟨Z1162,(R Z6460 u85 85),Z1162,Z1162⟩,⟨(R u48 Z2260 48),Z7749,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3424,Z5141⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z6805 u61 61) u68 68) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2462 48),Z3661,Z5304⟩⟩,⟨⟨⟨Z548,Z5720,Z548,Z548⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7302 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2778,Z4925⟩,⟨⟨Z941,(R Z6132 u71 71),Z941,Z941⟩,⟨(R u112 Z2061 112),(R Z7540 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3184 u58 58),Z5017⟩,⟨⟨(R u96 Z1229 96),(R Z6572 u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2313,(R (R Z7806 u101 101) u123 123),Z2313,Z2313⟩,Z3456,Z5189⟩,⟨⟨(R u32 Z1533 32),(R (R (R Z6877 u61 61) u68 68) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2482 112),Z3758,Z5360⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5423,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1599 96),(R (R (R Z7150 u71 71) u101 101) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2604 113),Z3831⟩,⟨⟨Z671,Z5786,Z671,Z671⟩,⟨Z1834,(R (R Z7421 u77 77) u123 123),Z1834,Z1834⟩,Z2829,Z4945⟩,⟨⟨Z1019,(R Z6296 u77 77),Z1019,Z1019⟩,⟨(R u122 Z2168 122),(R (R Z7610 u101 101) u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3318,Z5057⟩,⟨⟨(R u122 (R u89 Z1343 89) 122),(R Z6684 u123 123),(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,(R u112 Z2385 112),Z3527,Z5236⟩⟩,⟨⟨⟨Z359,Z5534,Z359,Z359⟩,⟨(R u32 Z1638 32),(R Z7197 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2672,Z3880⟩,⟨⟨Z742,Z5833,Z742,Z742⟩,⟨Z1924,(R (R Z7484 u77 77) u123 123),Z1924,Z1924⟩,(R u57 (R u49 Z2907 49) 57),Z4973⟩,⟨⟨Z1102,Z6384,Z1102,Z1102⟩,⟨Z2228,(R Z7668 u85 85),Z2228,Z2228⟩,Z3341,Z5078⟩,⟨⟨(R u32 Z1419 32),(R Z6769 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2429 112),Z3632,Z5272⟩⟩,⟨⟨⟨(R Z508 u73 73),Z5581,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1658 96),(R (R Z7236 u85 85) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2757 u50 50) u53 53),Z4903⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z5960 u68 68) u71 71),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z2025 u71 71) u101 101),Z7524,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,(R u57 Z3011 57),Z4997⟩,⟨⟨Z1192,(R Z6472 u85 85),Z1192,Z1192⟩,⟨(R u112 Z2274 112),(R (R Z7765 u61 61) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433,Z5146⟩,⟨⟨(R u96 Z1458 96),(R (R (R (R Z6828 u61 61) u68 68) u85 85) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2468 48),Z3668,Z5311⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5743,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7313,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2784,Z4929⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6174 u77 77),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2083,Z7546,Z2083,Z2083⟩,(R Z3234 u61 61),Z5021⟩,⟨⟨(R u96 Z1245 96),(R (R Z6600 u61 61) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z7814 u61 61) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,Z3491,Z5195⟩,⟨⟨(R u96 Z1547 96),(R Z7043 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2487 112),Z3762,Z5374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z5381,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1559 96),(R Z7089 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2549 113),Z3810⟩,⟨⟨Z591,Z5753,Z591,Z591⟩,⟨Z1799,(R (R Z7361 u61 61) u125 125),Z1799,Z1799⟩,Z2797,Z4934⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6188 u85 85),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7559 u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3261 u125 125),Z5032⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R (R Z6626 u61 61) u101 101) u125 125),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2352 48),(R (R Z7829 u61 61) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3501,Z5201⟩⟩,⟨⟨⟨(R u70 (R u69 Z282 69) 70),Z5469,(R u70 (R u69 Z282 69) 70),(R u70 (R u69 Z282 69) 70)⟩,⟨(R u96 Z1604 96),(R (R (R Z7166 u61 61) u71 71) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2628,Z3863⟩,⟨⟨(R Z695 u6 6),Z5795,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1850,(R (R Z7451 u77 77) u123 123),Z1850,Z1850⟩,Z2837,Z4950⟩,⟨⟨(R Z1039 u68 68),(R (R (R Z6346 u61 61) u77 77) u125 125),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2184,(R (R Z7629 u61 61) u125 125),Z2184,Z2184⟩,Z3323,Z5063⟩,⟨⟨Z1370,(R (R (R Z6710 u61 61) u123 123) u125 125),Z1370,Z1370⟩,Z2401,Z3564,Z5260⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5546,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1646 96),Z7205,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2677,Z3885⟩,⟨⟨(R Z775 u71 71),Z5852,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1971 u101 101),(R Z7493 u101 101),(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R u122 Z2992 122),Z4978⟩,⟨⟨(R u70 Z1138 70),(R Z6402 u85 85),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z2240 u123 123),(R (R (R Z7681 u61 61) u85 85) u125 125),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3385,Z5104⟩,⟨⟨(R u32 Z1431 32),(R Z6796 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z3642,Z5287⟩⟩,⟨⟨⟨Z519,Z5649,Z519,Z519⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7271 u61 61) u101 101) u125 125),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2769,Z4911⟩,⟨⟨Z924,(R Z6016 u68 68),Z924,Z924⟩,⟨(R u48 Z2038 48),(R Z7531 u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3077,Z5006⟩,⟨⟨(R Z1199 u71 71),Z6536,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u112 Z2285 112),(R (R Z7790 u61 61) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3443,Z5167⟩,⟨⟨(R u32 Z1520 32),(R (R Z6856 u68 68) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2475 112),Z3680,Z5336⟩⟩⟩,⟨⟨⟨⟨Z152,Z5404,Z152,Z152⟩,⟨(R u32 Z1575 32),(R Z7130 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u122 (R u113 Z2553 113) 122),Z3823⟩,⟨⟨(R Z617 u68 68),Z5764,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7387 u61 61) u125 125),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2819,Z4938⟩,⟨⟨Z992,Z6212,Z992,Z992⟩,⟨Z2145,(R Z7568 u85 85),Z2145,Z2145⟩,(R u48 (R u32 Z3283 32) 48),Z5036⟩,⟨⟨(R Z1333 u58 58),(R (R Z6652 u61 61) u125 125),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2362 48),(R (R (R Z7842 u61 61) u123 123) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3510,Z5212⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5480,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1608 96),(R Z7188 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2648,Z3873⟩,⟨⟨(R Z720 u77 77),Z5810,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1866 u68 68),(R (R (R (R Z7467 u61 61) u77 77) u101 101) u125 125),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2864,Z4966⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6362,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2204,(R (R Z7650 u85 85) u123 123),Z2204,Z2204⟩,Z3327,Z5067⟩,⟨⟨(R u89 Z1388 89),(R (R Z6741 u68 68) u71 71),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2405 48),Z3614,Z5265⟩⟩,⟨⟨⟨Z475,Z5558,Z475,Z475⟩,⟨(R u96 Z1651 96),(R (R Z7214 u61 61) u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R Z2731 u85 85) u101 101) u125 125),Z4763⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5862,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1993,(R Z7502 u85 85),Z1993,Z1993⟩,(R u122 (R Z2996 u121 121) 122),Z4985⟩,⟨⟨Z1148,(R (R Z6448 u61 61) u125 125),Z1148,Z1148⟩,⟨(R u48 Z2254 48),(R (R Z7740 u61 61) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3395,Z5133⟩,⟨⟨(R u96 Z1445 96),(R Z6801 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2458 48),Z3649,Z5293⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5702,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1752,(R Z7288 u123 123),Z1752,Z1752⟩,Z2775,Z4922⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6114 u71 71),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u48 Z2048 48),Z7535,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3180 u58 58) u61 61),Z5014⟩,⟨⟨(R u32 Z1215 32),Z6552,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2304,(R (R Z7801 u101 101) u123 123),Z2304,Z2304⟩,Z3452,Z5184⟩,⟨⟨(R u32 Z1530 32),(R Z6864 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2479 112),Z3716,Z5353⟩⟩⟩,⟨⟨⟨⟨Z159,Z5414,Z159,Z159⟩,⟨(R u32 Z1580 32),(R Z7138 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u122 (R u113 Z2557 113) 122),Z3828⟩,⟨⟨Z634,Z5783,Z634,Z634⟩,⟨Z1821,(R Z7401 u77 77),Z1821,Z1821⟩,Z2823,Z4942⟩,⟨⟨Z1014,(R Z6236 u77 77),Z1014,Z1014⟩,⟨Z2164,(R Z7589 u101 101),Z2164,Z2164⟩,(R u112 (R u96 Z3309 96) 112),Z5053⟩,⟨⟨(R u122 (R u89 Z1340 89) 122),(R (R Z6670 u61 61) u125 125),(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,(R u112 Z2376 112),Z3522,Z5226⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5505,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1633 32),(R Z7193 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2664,Z3877⟩,⟨⟨Z739,Z5814,Z739,Z739⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7478 u61 61) u77 77) u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2890,Z4970⟩,⟨⟨Z1095,(R Z6372 u101 101),Z1095,Z1095⟩,⟨Z2217,(R (R Z7662 u85 85) u101 101),Z2217,Z2217⟩,Z3335,Z5071⟩,⟨⟨(R Z1411 u123 123),(R (R Z6762 u68 68) u123 123),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u48 Z2410 48),Z3618,Z5269⟩⟩,⟨⟨⟨Z504,Z5564,Z504,Z504⟩,⟨(R u96 Z1655 96),(R Z7228 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2750,Z4863⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5871,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2009,(R (R Z7510 u85 85) u123 123),Z2009,Z2009⟩,Z3005,Z4994⟩,⟨⟨Z1164,(R (R Z6462 u85 85) u101 101),Z1164,Z1164⟩,⟨(R u48 Z2261 48),(R (R Z7753 u61 61) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3425,Z5143⟩,⟨⟨(R u96 Z1452 96),(R Z6811 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2463 48),Z3663,Z5305⟩⟩,⟨⟨⟨Z557,Z5724,Z557,Z557⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7306 u61 61) u77 77) u125 125),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2780,Z4926⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6140 u71 71) u101 101),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u112 Z2064 112),(R Z7542 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u122 Z3201 122),Z5018⟩,⟨⟨(R u96 Z1232 96),Z6580,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2316 u61 61),(R (R Z7810 u101 101) u123 123),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3460,Z5192⟩,⟨⟨(R u32 Z1534 32),(R (R (R Z6880 u61 61) u68 68) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2483 112),Z3759,Z5364⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u69 Z275 69) 70),Z5427,(R u70 (R u69 Z275 69) 70),(R u70 (R u69 Z275 69) 70)⟩,⟨(R u96 Z1600 96),(R (R (R (R Z7151 u61 61) u71 71) u101 101) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2605 113),Z3854⟩,⟨⟨Z677,Z5787,Z677,Z677⟩,⟨Z1839,(R (R (R Z7422 u61 61) u77 77) u125 125),Z1839,Z1839⟩,Z2830,Z4946⟩,⟨⟨Z1022,(R Z6310 u77 77),Z1022,Z1022⟩,⟨(R u122 Z2170 122),(R (R (R Z7611 u61 61) u101 101) u125 125),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3319,Z5058⟩,⟨⟨Z1350,(R (R Z6686 u61 61) u125 125),Z1350,Z1350⟩,(R u112 Z2386 112),Z3528,Z5237⟩⟩,⟨⟨⟨Z360,Z5537,Z360,Z360⟩,⟨(R u32 Z1642 32),(R Z7198 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2673,Z3881⟩,⟨⟨Z747,Z5834,Z747,Z747⟩,⟨Z1930,(R (R (R Z7485 u61 61) u77 77) u125 125),Z1930,Z1930⟩,(R u122 Z2984 122),Z4974⟩,⟨⟨(R Z1116 u6 6),Z6388,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2230,(R (R (R Z7672 u61 61) u85 85) u125 125),Z2230,Z2230⟩,Z3351,Z5083⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z6778 u61 61) u68 68) u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2430 112),Z3633,Z5274⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5583,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1712,(R (R (R Z7237 u61 61) u85 85) u125 125),Z1712,Z1712⟩,(R Z2758 u53 53),Z4904⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z5992 u68 68),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z2026 u71 71) u101 101),Z7526,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,(R u57 Z3012 57),Z4999⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z6476 u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u112 Z2275 112),(R (R (R Z7768 u61 61) u123 123) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434,Z5147⟩,⟨⟨Z1466,(R Z6841 u68 68),Z1466,Z1466⟩,(R u48 Z2471 48),Z3670,Z5318⟩⟩,⟨⟨⟨Z565,Z5744,Z565,Z565⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7318 u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2786,Z4930⟩,⟨⟨Z967,(R Z6175 u77 77),Z967,Z967⟩,⟨Z2084,Z7548,Z2084,Z2084⟩,(R Z3235 u61 61),Z5028⟩,⟨⟨(R u89 Z1281 89),(R Z6604 u101 101),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2348,(R (R (R (R Z7817 u61 61) u101 101) u123 123) u125 125),Z2348,Z2348⟩,Z3495,Z5196⟩,⟨⟨(R u96 Z1548 96),(R (R (R Z7052 u61 61) u71 71) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2506 113),Z3763,Z5375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18912 ok18912)
