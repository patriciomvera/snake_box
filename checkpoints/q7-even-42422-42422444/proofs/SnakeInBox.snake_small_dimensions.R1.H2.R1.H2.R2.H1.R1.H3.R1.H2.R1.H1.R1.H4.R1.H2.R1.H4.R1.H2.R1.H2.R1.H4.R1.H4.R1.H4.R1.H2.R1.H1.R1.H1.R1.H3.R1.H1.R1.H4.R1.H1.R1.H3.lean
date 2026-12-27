import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s28934 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7526956208386795044880) (lf 1138821) (lf 1138821)) (node (lf 103365704188044) (lf 8043735281518988918842) (lf 103365704188044) (lf 103365704188044)) (node (lf 7583965263) (lf 91268860657676) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 115459727441956) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 9298276037806919712880) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 135249460641806) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566525) (lf 111063962566726) (lf 8389566525) (lf 8389566525))) (node (node (lf 47832447000599) (lf 8043591150937750011934) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 91270269943830) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 134150351650836) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 86441664369572614550765582) (lf 9298077842039919706156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 16375513121) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 909835981346619414) (lf 136905372803273) (lf 136905372803273)) (lf 3359067))) (node (node (node (lf 581647) (lf 9371765723749927010320) (lf 581647) (lf 581647)) (node (lf 1071961176664227982) (lf 9298077857433082495048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 81373390077966) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 8560235096289913225252) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1187857) (lf 8043564128240474112028) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 1157509776025010188) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 9002956941965119864846) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099197104318) (lf 135254024044626) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1270046982769180699) (lf 8043699237328807100446) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516145) (lf 10335035418) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 882790193923571734) (lf 6376087639) (lf 6376087639)) (lf 3359023)) (node (node (lf 29140078370853) (lf 8043618181331607306286) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486246157188972619) (lf 1157536168062566468) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389484621) (lf 1126035154961088534) (lf 8389484621) (lf 8389484621)) (lf 3178857))) (node (node (node (lf 109962438312068) (lf 6715326495137909162008) (lf 109962438312068) (lf 109962438312068)) (node (lf 16174686353) (lf 9298140910026889052236) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1071934784021905422) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 7453376409769309945894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004497941) (lf 8855274910680699322396) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9529729038) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 1107966880112623636) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 8781560004074392862770) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539944263826) (lf 8043618178033072422952) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105521) (lf 1157559255659610148) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 11140382742) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 100067236446375) (lf 7527172400960118521908) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535388872717) (lf 1157540566511796298) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573198) (lf 9224119719063502241818) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 9298077831044803428376) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299813) (lf 9372026969911710318676) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771141) (lf 6567788565847425204238) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302006923448) (lf 108863597101106) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117108525703317) (lf 8855419025868775440412) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004372998078618) (lf 1157515274120101908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439131) (lf 91269397528596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 8781596046065551425610) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730837) (lf 7822230229749414133804) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 17248583748) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 16778215446) (lf 1810593) (lf 1810593)) (lf 3244363)) (node (node (lf 11879653543) (lf 7896125297933001785398) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1126027460996972648) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161841) (lf 9076689881661633511450) (lf 7584161841) (lf 7584161841)) (lf 3416479)))) (node (node (node (node (lf 1155205) (lf 5829873768000938803216) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 9371909862027747311674) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448785) (lf 108861046964236) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 137449960325156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301854223) (lf 9297870667660967264284) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 88520216551438) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 7748434229762512535566) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243729007) (lf 134153707094086) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 5838921751) (lf 7379535385880762466334) (lf 5838921751) (lf 5838921751)) (node (lf 4228243487) (lf 108862456250390) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 7305793440084505690132) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 9371873825534146887724) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906183) (lf 16778215457) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355549880520) (lf 1044946171204288534) (lf 136355549880520) (lf 136355549880520)) (lf 3408225))) (node (node (node (lf 11342585989) (lf 9371900831738748370960) (lf 11342585989) (lf 11342585989)) (node (lf 3288702993) (lf 9298239987019668127816) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 8559955861018387841038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 108862791794726) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10035389090458612408332) (lf 8043591149838238384156) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639513) (lf 882794047046451212) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 9224470993237368012814) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 137454523727976) (lf 1056893) (lf 1056893))) (node (node (lf 87421711769739) (lf 8043708244528061857822) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564861) (lf 1157536165243994138) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1044919782924828694) (lf 8523604055) (lf 8523604055)) (lf 3195187)) (node (node (lf 160532187676709) (lf 9150512897748741242926) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593524939) (lf 1157559257807093828) (lf 119860593524939) (lf 119860593524939)) (node (lf 8389533741) (lf 7453223280784909303834) (lf 8389533741) (lf 8389533741)) (lf 3211631))) (node (node (node (lf 13624254603) (lf 9371657641756916432920) (lf 13624254603) (lf 13624254603)) (node (lf 168229171789875) (lf 9298276018015710412876) (lf 168229171789875) (lf 168229171789875)) (node (lf 46734814781461) (lf 84671925010446) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393785) (lf 9224263840848648126502) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243022086335823893) (lf 7527172387765978988572) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11584834534455804051482) (lf 945844441963970574) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905995) (lf 84672327663636) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 9224443991430813040690) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 9371864816135868874792) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 17248337958) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 945847186716147734) (lf 761937) (lf 761937)) (lf 3178821)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1157559258209747018) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 111061009776666) (lf 140203907735759) (lf 140203907735759)) (lf 3408249))) (node (node (node (lf 112711552835723) (lf 9372026936926361485336) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 9371927891819419615318) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 7748380186566983991310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 130853829984306) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117108525670533) (lf 9298239962830412316700) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 1157532866306408468) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 7748380189865518874644) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227927) (lf 9224444004624952574026) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 8855256905078282829868) (lf 1302559) (lf 1302559)) (node (lf 5839118407) (lf 13556596769) (lf 5839118407) (lf 5839118407)) (node (lf 2105553) (lf 945853783786012694) (lf 2105553) (lf 2105553)) (lf 3359055)) (node (node (lf 15637749927) (lf 8855419040162426601526) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 1157562559160598638) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 9224281848650087874586) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539325)))) (node (node (node (node (lf 10000375941) (lf 6346391609265000529936) (lf 10000375941) (lf 10000375941)) (node (lf 105015105872015) (lf 9371927876426256826426) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 134149814779916) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 7453376408669798318116) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113811198713999) (lf 6862963500321660567580) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653869361651925158) (lf 141301337702433) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9002902898769591320590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747966) (lf 127556905664586) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10330573028833030774806) (lf 7896044219945569435678) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325103) (lf 141301337702422) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 9002920916466635718676) (lf 14832853205) (lf 14832853205)) (lf 3260709)) (node (node (lf 270365) (lf 9298140892434703007788) (lf 270365) (lf 270365)) (node (lf 15638012101) (lf 945853789087875122) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621220008) (lf 1126010965704917014) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3514795))) (node (node (node (lf 13490266245) (lf 9298275985030361579536) (lf 13490266245) (lf 13490266245)) (node (lf 11879702701) (lf 9298086866831360507980) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 738668406630432782) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 130853024677926) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10403094675) (lf 7896026204447548293148) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1157559254048997388) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 9932292116) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 135256305746036) (lf 2105597) (lf 2105597))) (node (node (lf 120407060603027) (lf 9150566932148176764958) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105535) (lf 1157559254988521498) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 747687700647411734) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 98967590600869) (lf 9150666020136072118318) (lf 98967590600869) (lf 98967590600869)) (node (lf 119860593516682) (lf 1157536168196784198) (lf 119860593516682) (lf 119860593516682)) (node (lf 1639371844128178220) (lf 6567788572444494970906) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3457393))) (node (node (node (lf 1155085) (lf 9371720692151699734552) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 9150666037728258162766) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 90169483231246) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 9002920926362240368678) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981059645553180693) (lf 8043699236229295472668) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 138001394393243) (lf 1098966829294845966) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 90169885884436) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326221) (lf 9002920943954426413126) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025421) (lf 9150566937645734903848) (lf 33537051025421) (lf 33537051025421)) (node (lf 178126521466949) (lf 1157555957258895398) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 13153894422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342661)) (node (node (lf 57728185999397) (lf 8855419039062914973748) (lf 57728185999397) (lf 57728185999397)) (node (lf 990906280989720716) (lf 1157552661676752978) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139654084813006) (lf 134150754304026) (lf 139654084813006) (lf 139654084813006)) (lf 3506553))) (node (node (node (lf 112711552835717) (lf 6420178592157042720796) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 9298276023513268551766) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 97866064740366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13946306040904549089338) (lf 108864805060676) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7822122132367603810436) (lf 8043537107742221467678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009373) (lf 1044923634168954900) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 9076545763175022510100) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 8781695129655400267858) (lf 3424537) (lf 3424537))) (node (node (lf 34636696870927) (lf 9371783753541599313964) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362935495) (lf 14093533217) (lf 14362935495) (lf 14362935495)) (node (lf 1908841) (lf 1125997771565187094) (lf 1908841) (lf 1908841)) (lf 3227987)) (node (node (lf 1417261) (lf 8043681238323460374586) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 1157562559697469558) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 7748380198661611896868) (lf 2007251) (lf 2007251)) (lf 3441023)))) (node (node (node (node (lf 13221666949) (lf 9371657637358869921808) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176731410598) (lf 9372062984415078187066) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432137) (lf 9224173754562449391628) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 9076689887159191650340) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927828394321764490) (lf 9297933718055750565916) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1107989974220161190) (lf 141304022384673) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568621101254) (lf 8560199055398266290190) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578889967) (lf 137452510462026) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 134151224066070) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 738675003700232214) (lf 14832804045) (lf 14832804045)) (lf 3424553)) (node (node (lf 1319069) (lf 9372026947921477763116) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 1157560356110778418) (lf 1663051) (lf 1663051)) (node (lf 8255299691) (lf 1099009158747635734) (lf 8255299691) (lf 8255299691)) (lf 3228003))) (node (node (node (lf 13490266265) (lf 6862891440528599253016) (lf 13490266265) (lf 13490266265)) (node (lf 11879686289) (lf 9298113888429124780108) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 882783596853772302) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672183) (lf 7453286337776762372134) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161240211) (lf 7600896313666168111132) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 141296773808142) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 945837291111366676) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 9224254840246463135794) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 9372026940224896368670) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 11006148641) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 909817289648668694) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 1368103) (lf 9372062977818008420398) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1157560357452955718) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 7748380193164053757978) (lf 69826572574799) (lf 69826572574799)) (lf 3178869))) (node (node (node (lf 42334217805837) (lf 8043618169236979400728) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 9372062995410194464846) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 8781388847497343172622) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 9076843010646034153510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99516339626131) (lf 8043708243428550230044) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004373065261234) (lf 1157562552718147598) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072629275) (lf 8560027921910960783380) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 9224444002425929318470) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 8855220876281263800364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284611965060) (lf 11945787425) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105567) (lf 15570108438) (lf 2105567) (lf 2105567)) (lf 3457353)) (node (node (lf 97318121824421) (lf 8043618185729653817398) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556239) (lf 1157562557281550418) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017433774) (lf 7305793443383040573466) (lf 139654017433774) (lf 139654017433774)) (lf 3244411))) (node (node (node (lf 7527046280383705464964) (lf 7379409283991684235292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 9372026973210245202010) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 115458251046926) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084797) (lf 130855037943876) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 2080579607) (lf 9371720695450234617886) (lf 2080579607) (lf 2080579607)) (node (lf 12685058221) (lf 1125988427461771284) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 108861583835156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315)) (node (node (lf 52228882882575) (lf 7896125292435443646508) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729796874311) (lf 15570108449) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1071964470836232214) (lf 66527500509225) (lf 66527500509225)) (lf 3391829)) (node (node (lf 846773498580074636) (lf 9371864826031473524794) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 801717702841516044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 97867541135396) (lf 2023603) (lf 2023603)) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1204357) (lf 8855121781696298680336) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 8043744288718243676218) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465169) (lf 7305658327697637818380) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 130852890460196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603766799) (lf 8043492070646436053020) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 9372063014101892137072) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 137448483930126) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658288700) (lf 115462009143366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691241495) (lf 6863008537417445982238) (lf 3691241495) (lf 3691241495)) (node (lf 8523341883) (lf 270358) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 135249863294996) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 105014032031887) (lf 9371864818334892130348) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502125765) (lf 17248977012) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 945864778902454294) (lf 136905372803241) (lf 136905372803241)) (lf 3391835))) (node (node (node (lf 319511) (lf 8043618164838932889616) (lf 319511) (lf 319511)) (node (lf 3288719401) (lf 9371864833728054919240) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 7231790287708884205582) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 8781596025174830497828) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 6862999529118679597084) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639541) (lf 9395511308) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 9076842997451894620174) (lf 5973401625) (lf 5973401625)) (node (lf 9445881518900173848766) (lf 137453047332946) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1270064576834273307) (lf 8855355976573503766558) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056831) (lf 10805788698) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 891797393312530454) (lf 6376087631) (lf 6376087631)) (lf 3457327)) (node (node (lf 1315079681447624741) (lf 9297996778346138517550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 1157540566109143108) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389484589) (lf 6125057707475405668378) (lf 8389484589) (lf 8389484589)) (lf 3211625))) (node (node (node (lf 109962438312080) (lf 6862900447727854010392) (lf 109962438312080) (lf 109962438312080)) (node (lf 1466419) (lf 9371927886321861476428) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1098956382188781582) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371592886) (lf 7748524314949199642662) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46731190542357) (lf 9150422815860589019164) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450035) (lf 10805690382) (lf 67624193450035) (lf 67624193450035)) (node (lf 1794139) (lf 1125981278890541076) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 9224281861844227407922) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 7527172394363048755240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105505) (lf 1157562554194542628) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 882796790993436694) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 11678318759) (lf 7822338320538517733428) (lf 11678318759) (lf 11678318759)) (node (lf 5167947789) (lf 1044946175029739594) (lf 5167947789) (lf 5167947789)) (node (lf 13503584177088541573166) (lf 97866870046746) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3277175))) (node (node (node (lf 112709673787531) (lf 9371864807339775852568) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 9372081013107238862932) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 7231871352502177021966) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854496202495295672) (lf 111062620389426) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117108257235077) (lf 9150566931048665137180) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548349) (lf 9932382228) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 6567788569145960087572) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 9224317903835385970762) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 8855247897879028072492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 13288128545) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 882803388063301654) (lf 1777873) (lf 1777873)) (lf 3260747)) (node (node (lf 128104984289447) (lf 9371864823832450269238) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858267791) (lf 1157562558757945448) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 9224263834251578359834) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441021)))) (node (node (node (node (lf 1220741) (lf 6862891436130552741904) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594819598) (lf 8855419042361449857082) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965257) (lf 111060070252556) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 7305712384087305895972) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 96216999387275) (lf 9371657643955939688476) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418983) (lf 2105377) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976631495) (lf 8781451897892126474254) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243728991) (lf 135253218738246) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10256777044239291973655) (lf 7527109338470707314718) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341871) (lf 141300532297750) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 7453376399873705295892) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 999903581619609742) (lf 9371900847131911159852) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270279) (lf 16778535034) (lf 14564270279) (lf 14564270279)) (node (lf 136355549880488) (lf 1071967769371164694) (lf 136355549880488) (lf 136355549880488)) (lf 3440993))) (node (node (node (lf 13490069637) (lf 9371909838938003128336) (lf 13490069637) (lf 13490069637)) (node (lf 3288670225) (lf 9372026963314640552008) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 9002677718788222386190) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 111061815083046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956877) (lf 8855247889082935050268) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 1157532865769537548) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 693635708220522516) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 134156391448686) (lf 1056889) (lf 1056889))) (node (node (lf 102815008792731) (lf 8043735266125826129950) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 1157540563290570778) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 1071941381091704854) (lf 6376054815) (lf 6376054815)) (lf 3277107)) (node (node (lf 99517413531813) (lf 9298086850338686091310) (lf 99517413531813) (lf 99517413531813)) (node (lf 981897982156300426) (lf 1157560357318737988) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7583932461) (lf 8560027925209495666714) (lf 7583932461) (lf 7583932461)) (lf 3244399))) (node (node (node (lf 10403045515) (lf 7527028270378879615000) (lf 10403045515) (lf 10403045515)) (node (lf 168229171806259) (lf 9372062994310682837068) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 7453178238191565750286) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 7748542329347709157414) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243039678521868309) (lf 8043681221830785957916) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 94905178124558541550665754) (lf 1157552657113350158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195859) (lf 8559982885914686996500) (lf 67626341195859) (lf 67626341195859)) (node (lf 3383707) (lf 9002902928456405270596) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8855364989270316662824) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459212463857270853) (lf 891803996489564198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 1071947978161569814) (lf 729169) (lf 729169)) (lf 3227973)) (node (node (lf 26940786663461) (lf 7822347327737772490804) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 1157560357721391178) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 115459056353306) (lf 140203907735727) (lf 140203907735727)) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 9372080980121890029592) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517816152213) (lf 9150666042126304673878) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 8781397854696597929998) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727731871803) (lf 134152364916786) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117110136348821) (lf 9372026939125384740892) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 1157533965818052628) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 8560036929110215540756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 9076897073632771997770) (lf 3277079) (lf 3277079))) (node (node (lf 17044242358287) (lf 9371765739143089799212) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 13557309514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1044932977064558614) (lf 1712289) (lf 1712289)) (lf 3539279)) (node (node (lf 12416524453) (lf 9372026953419035902006) (lf 12416524453) (lf 12416524453)) (node (lf 131406606491851) (lf 1157560360539963508) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011328954544) (lf 8560235090792355086362) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3359103)))) (node (node (node (node (lf 11074117765) (lf 6862900443329807499280) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 9150666026733141884986) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 135249326424076) (lf 14027448521) (lf 14027448521)) (node (lf 16980549845) (lf 7748524313849688014884) (lf 16980549845) (lf 16980549845))) (node (node (lf 96217938911371) (lf 7527046286976412385308) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287311026) (lf 141302814277665) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 999917878962176198) (lf 9076689875064563744782) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 115457138711704186634616894) (lf 130855440597066) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330573028833030774804) (lf 8043618172535514284062) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 127554154201110) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8560235087493820203028) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 270361) (lf 9371927868729675431980) (lf 270361) (lf 270361)) (node (lf 15638077641) (lf 1157540564901183538) (lf 15638077641) (lf 15638077641)) (node (lf 909419) (lf 1044950569250865174) (lf 909419) (lf 909419)) (lf 3539297))) (node (node (node (lf 11342651537) (lf 9372080975723843518480) (lf 11342651537) (lf 11342651537)) (node (lf 11879702697) (lf 7896161338824648720460) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 747675606019391502) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 134151559610406) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12013707411) (lf 8043600157037493141532) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1157562552583929868) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 801722100888027156) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 137455329034356) (lf 2105593) (lf 2105593))) (node (node (lf 102814874558603) (lf 9298140884738121613342) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 1107974029354909722) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 11006148630) (lf 14967070935) (lf 14967070935)) (lf 3359031)) (node (node (lf 94569275629700) (lf 9298239972726016966702) (lf 94569275629700) (lf 94569275629700)) (node (lf 1679437) (lf 1157540566243360838) (lf 1679437) (lf 1679437)) (node (lf 1639378441197944876) (lf 7231871359099246788634) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 7527082313574408159256) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 9298239990318203011150) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 7231862345302922264590) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445145505848) (lf 9224281855247157641254) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86321931657363) (lf 8855355975473992138780) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001528610971) (lf 1157559254183215118) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 6567779561946705330196) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375377) (lf 9224281872839343685702) (lf 3375377) (lf 3375377))) (node (node (lf 51129237069837) (lf 9298239969427482083368) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 1157559255793827878) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 13288128534) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 10920724719606218145828) (lf 9298239976024551850036) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 1071972170840522834) (lf 1695823) (lf 1695823)) (node (lf 139654084812974) (lf 135250265948186) (lf 139654084812974) (lf 139654084812974)) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 6641539521041959993372) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 9372081014206750490710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 107761669537806) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144052860663316666) (lf 111063828348996) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7822230218758660702340) (lf 6862963501421172195358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 1157552657516003348) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 9224119715764967358484) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473689) (lf 9224444009022999085138) (lf 3473689) (lf 3473689))) (node (node (lf 52228882915343) (lf 7527172396562072010796) (lf 52228882915343) (lf 52228882915343)) (node (lf 14362984647) (lf 14094180434) (lf 14362984647) (lf 14362984647)) (node (lf 66528037642313) (lf 891820483057057814) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 3020201997) (lf 8043699252721969889338) (lf 3020201997) (lf 3020201997)) (node (lf 131405532684431) (lf 78074720927756) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 8781397866791225835556) (lf 2007219) (lf 2007219)) (lf 3473791)))) (node (node (node (node (lf 13221798021) (lf 8855211853688846254096) (lf 13221798021) (lf 13221798021)) (node (lf 1071953480082833550) (lf 9372080998813587701818) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948557) (lf 9224263826554996965388) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 9224263839749136498724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837190414786698) (lf 9371720694350722990108) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655833) (lf 137449759055994) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951430) (lf 9002920913168100835342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106334) (lf 127557442535506) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 141303619682326) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 747682203089190934) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 1319065) (lf 9298276000423524368428) (lf 1319065) (lf 1319065)) (node (lf 12175328519692063703115) (lf 1157562555134066738) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7449960523) (lf 1108016358136594454) (lf 7449960523) (lf 7449960523)) (lf 3260771))) (node (node (node (lf 92369178460292) (lf 7526974227183351070744) (lf 92369178460292) (lf 92369178460292)) (node (lf 16174686381) (lf 8855401037858544992332) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 891790796242731022) (lf 14430134419) (lf 14430134419)) (node (lf 136905775308983) (lf 7305793449980110340134) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161436819) (lf 7822257242551085383708) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 1157515273717448718) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1044916484389912596) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 7748524321546269409330) (lf 3285391) (lf 3285391))) (node (node (lf 120407194820755) (lf 9372080983420424912926) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515681) (lf 17248321572) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 945846087204503574) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 30239724216359) (lf 9372080992216517935150) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755211) (lf 1126008769299300422) (lf 6241755211) (lf 6241755211)) (node (lf 69826572574767) (lf 8560036932408750424090) (lf 69826572574767) (lf 69826572574767)) (lf 3277173))) (node (node (node (lf 1207006483456327693) (lf 9371783742546483036184) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 29140480991253) (lf 9372081009808703979598) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 9076536752677232869390) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641238713) (lf 9224416963235979001894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117108525670547) (lf 8043735265026314502172) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 141297176461332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 8781388850795878055956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 9224471024023693590598) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 9297942734051098345516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112163609419908) (lf 11946696754) (lf 112163609419908) (lf 112163609419908)) (node (lf 1826977) (lf 15972810774) (lf 1826977) (lf 1826977)) (lf 3490121)) (node (node (lf 101716168335525) (lf 9371783759039157452854) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 1157555961688080488) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 8781532969282489057306) (lf 1974385) (lf 1974385)) (lf 3342715))) (node (node (node (lf 7527046286980976582794) (lf 7526983236581629083676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 9298276025712291807322) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 127552879132686) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389615709) (lf 134153572876356) (lf 8389615709) (lf 8389615709))) (node (node (lf 30238650343447) (lf 6862972508620426952734) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 1157562553120800788) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 111060607123476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 52231030431767) (lf 8043699245025388494892) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729796874309) (lf 17248878696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361844068098088) (lf 1098986069003108374) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3424597)) (node (node (lf 103365905588388) (lf 8043708259921224646714) (lf 103365905588388) (lf 103365905588388)) (node (lf 8781650092566125297806) (lf 84671790792716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 107763145932836) (lf 2056403) (lf 2056403)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1204363) (lf 9150269686876188377104) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8855401027962940342330) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 7453232280287582666764) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 134151425392676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789811215) (lf 8855148809891132719132) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 9372081028500401651824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7231925395697705566222) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606779068) (lf 127556637229126) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838725143) (lf 8043600158137004769310) (lf 5838725143) (lf 5838725143)) (node (lf 4228309023) (lf 1318934) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 137448886583316) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 999887088878043278) (lf 8855364991469339918380) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 128106595147973) (lf 16509747233) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1126008766681628694) (lf 132506789159081) (lf 132506789159081)) (lf 3318163))) (node (node (node (lf 581655) (lf 9371783738148436525072) (lf 581655) (lf 581655)) (node (lf 3288719377) (lf 8855365006862502707272) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 7453151216593801478158) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 97867675353126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 7527082315773431414812) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 10805673996) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 9224443971639603740686) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 130857453863016) (lf 2105473) (lf 2105473))) (node (node (lf 1270064576834289691) (lf 9298077834343338311710) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 466993) (lf 17248239642) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 909811792090447894) (lf 8523604059) (lf 8523604059)) (lf 3506479)) (node (node (lf 160531650773029) (lf 9371783754641110941742) (lf 160531650773029) (lf 160531650773029)) (node (lf 113813212455051) (lf 1157552660737228868) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181279277) (lf 90170288537626) (lf 7181279277) (lf 7181279277)) (lf 3178861))) (node (node (node (lf 9597722763) (lf 8043492068447412797464) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 9150666036628746534988) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 1125977980355657742) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 8781541983078813581350) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801155093) (lf 9297996768450533867548) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 17248141326) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978123) (lf 6051225691885624573972) (lf 67626206978123) (lf 67626206978123)) (node (lf 3482023) (lf 8560235103986494619698) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 8043681228427855724584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445588753034933305504) (lf 11140382753) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 891803990382395414) (lf 778321) (lf 778321)) (lf 3522881)) (node (node (lf 12215189671) (lf 8855355988668131672116) (lf 12215189671) (lf 12215189671)) (node (lf 114912724082829) (lf 1157552661139882058) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666798638) (lf 107762474844186) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3309943))) (node (node (node (lf 95118293049483) (lf 8855419023669752184856) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 8855419057754612645974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 7305658328797149446158) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 117110136316053) (lf 9298140883638609985564) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 17248190484) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 7305658332095684329492) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326229) (lf 8781695125257353756746) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 9297969755648862617644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5302198343) (lf 13288874054) (lf 5302198343) (lf 5302198343)) (node (lf 2105561) (lf 891810587452260374) (lf 2105561) (lf 2105561)) (lf 3293515)) (node (node (lf 12416524455) (lf 9371900852629469298742) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 1157560360137310318) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731804368) (lf 8560199061995336056858) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3473789)))) (node (node (node (node (lf 1351813) (lf 8043483056850111528976) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 9150566947541339553850) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 115458116829196) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768820) (lf 7453286336677250744356) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113809185431691) (lf 6862945485923151052828) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322663) (lf 141300398063649) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 9224254820455253835790) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975227999) (lf 137452242026566) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1253401) (lf 7600896314765679738910) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 141300800765974) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 9002902902068126203924) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 1318945) (lf 9371909854331165917228) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 16778272890) (lf 15638012103) (lf 15638012103)) (node (lf 131957033337000) (lf 1098989367538040854) (lf 131957033337000) (lf 131957033337000)) (lf 3473761))) (node (node (node (lf 11342651525) (lf 9150666003643397701648) (lf 11342651525) (lf 11342651525)) (node (lf 7583703081) (lf 9372081006510169096264) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 9076464695083194810382) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 115459861659686) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14026940559) (lf 9297969746852769595420) (lf 14026940559) (lf 14026940559)) (node (lf 12416639145) (lf 945844441829752844) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 738671705165316116) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 135255903092846) (lf 1056881) (lf 1056881))) (node (node (lf 120407194837147) (lf 8043744273325080887326) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 1157552657918656538) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 1107970178647539734) (lf 8523604047) (lf 8523604047)) (lf 3309875)) (node (node (lf 99517413499013) (lf 7896161322331974303790) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263389532298) (lf 1157562556342026308) (lf 113263389532298) (lf 113263389532298)) (node (lf 8389238829) (lf 8781388854094412939290) (lf 8389238829) (lf 8389238829)) (lf 3285391))) (node (node (node (lf 13624270987) (lf 7527046284777389129752) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 9372081008709192351820) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 9002704740385986658318) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 8560199068592405823526) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039680132481045) (lf 9371846795140289593372) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11585104751533025091610) (lf 1071945231530573838) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 8781343814799604269076) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 9224444001326417690692) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 9298086847040151207976) (lf 33537051025429) (lf 33537051025429)) (node (lf 178125984563269) (lf 945847192018108454) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056857) (lf 1125991174495322134) (lf 1056857) (lf 1056857)) (lf 3260741)) (node (node (lf 31338833174565) (lf 8855364995867386429492) (lf 31338833174565) (lf 31338833174565)) (node (lf 990906280989769924) (lf 1157562556744679498) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507191861423) (lf 127553684439066) (lf 132507191861423) (lf 132507191861423)) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 6198817663272125448220) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573461) (lf 9298239994716249522262) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 9002758783581515202574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827243499579) (lf 135251876560946) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117110136283269) (lf 9372080982320913285148) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 909815645347594260) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 8781397857995132813332) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 9224471026222716846154) (lf 3375385) (lf 3375385))) (node (node (lf 34636696870935) (lf 7527109346167288709164) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 13557047370) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 1071954575231434774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162451)) (node (node (lf 15637749925) (lf 9372062982216054931510) (lf 15637749925) (lf 15637749925)) (node (lf 122609439694991) (lf 1157562559563251828) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023669) (lf 9224443978236673507354) (lf 2023669) (lf 2023669)) (lf 3383707)))) (node (node (node (node (lf 13221601413) (lf 7526983229984559317008) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 9298239979323086733370) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 137448349712396) (lf 16174948559) (lf 16174948559)) (node (lf 16980549813) (lf 8781541981979301953572) (lf 16980549813) (lf 16980549813))) (node (node (lf 113811198828687) (lf 8043555121041219354652) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107986675685277862) (lf 141303619682337) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568621101266) (lf 9224263827654508593166) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 115457138711704186097745982) (lf 134153975529546) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454292) (lf 8855274911780210950174) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292335) (lf 141302814277654) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 8781695095570539806740) (lf 16980353243) (lf 16980353243)) (lf 3326245)) (node (node (lf 270353) (lf 9150666019036560490540) (lf 270353) (lf 270353)) (node (lf 15638143177) (lf 1157552659529269298) (lf 15638143177) (lf 15638143177)) (node (lf 1007723) (lf 1071972167417741334) (lf 1007723) (lf 1007723)) (lf 3162467))) (node (node (node (lf 13490135185) (lf 5829873772398985314328) (lf 13490135185) (lf 13490135185)) (node (lf 11879702673) (lf 8043735291414593568844) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 9529638926) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 135251071254566) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 9371765730346996776988) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1157506477624295438) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 882786895388655636) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 137455463252086) (lf 2105585) (lf 2105585))) (node (node (lf 120407060603019) (lf 9371927861033094037534) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548465) (lf 1157560354500165658) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 801730896981164054) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 98967322140804) (lf 9372026949020989390894) (lf 98967322140804) (lf 98967322140804)) (node (lf 5436448843) (lf 1157552660871446598) (lf 5436448843) (lf 5436448843)) (node (lf 1957999) (lf 7305658335394219212826) (lf 1957999) (lf 1957999)) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 7896026202248525037592) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824083) (lf 9372026966613175435342) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 7305649321597894688782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 8560235097389424853030) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516071190675) (lf 9298077833243826683932) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109979) (lf 1107974028549603342) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 7305649324896429572116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408145) (lf 9224317901636362715206) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 9372026945722454507560) (lf 51131384569877) (lf 51131384569877)) (node (lf 112713432342661) (lf 1157560355305472038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827033) (lf 13556596758) (lf 1827033) (lf 1827033)) (lf 3293511)) (node (node (lf 10920940896786848227366) (lf 9372026952319524274228) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 61028197556295) (lf 1157559258746617938) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436039342) (lf 137449289236506) (lf 131957436039342) (lf 131957436039342)) (lf 3187075))) (node (node (node (lf 6346382602072256233604) (lf 6715326497336932417564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 9150666044325327929434) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 108861181181966) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957683957892) (lf 7527046288075924013086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 1157559254585868308) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 97866467393556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 9076870068527682142312) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431771) (lf 7600977387255553949740) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 14093918290) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 909834881834975254) (lf 66528037642281) (lf 66528037642281)) (lf 3293523)) (node (node (lf 97318390243469) (lf 8855355991966666555450) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 81373255860236) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056439) (lf 9002758795676143108132) (lf 2056439) (lf 2056439)) (lf 3506559)))) (node (node (node (node (lf 188431) (lf 9371720687753653223440) (lf 188431) (lf 188431)) (node (lf 1071961176731410574) (lf 8855355999663247949896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 5682263785514463297550) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 7748542328248197529636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837191354318991) (lf 6715398554930970476572) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639543) (lf 1157503178955145228) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 9076707889463073259534) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099734106302) (lf 130855977467986) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738724379) (lf 8043681222930297585694) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 141303753916438) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 10334978070) (lf 16980353229) (lf 16980353229)) (lf 3506473)) (node (node (lf 1319057) (lf 9372062976718496792620) (lf 1319057) (lf 1319057)) (node (lf 1486246156383649867) (lf 891820489163980868) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255266891) (lf 1126030756914511894) (lf 8255266891) (lf 8255266891)) (lf 3309923))) (node (node (node (lf 109961364504708) (lf 8043483061248158040088) (lf 109961364504708) (lf 109961364504708)) (node (lf 11879653521) (lf 9298122895628379537484) (lf 11879653521) (lf 11879653521)) (node (lf 14698569875) (lf 909805195020648462) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 7453367402570055188518) (lf 17114783959) (lf 17114783959))) (node (node (lf 945853788618653843) (lf 7896044218846057807900) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16711622809) (lf 747686058359308302) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1071938082556788756) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 9224263847445717893170) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 8855211866882985787432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105529) (lf 945846092506480676) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 1071946878649925654) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 3691323431) (lf 9371765743541136310324) (lf 3691323431) (lf 3691323431)) (node (lf 5167996941) (lf 1157562556476244038) (lf 5167996941) (lf 5167996941)) (node (lf 62129856700463) (lf 9002758790178584969242) (lf 62129856700463) (lf 62129856700463)) (lf 3309941))) (node (node (node (lf 1207006484530167821) (lf 7822338305145354944536) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412517) (lf 9298122900026426048596) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785941) (lf 9224110705267177717774) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812360920) (lf 9003083055948826001446) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117110136283283) (lf 9371900838335818137628) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065261210) (lf 1157509776561881108) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 9076536755975767752724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 9224480031222948347974) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 9371729710346070769708) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561655931012) (lf 17248436274) (lf 116561655931012) (lf 116561655931012)) (node (lf 1810649) (lf 16375513110) (lf 1810649) (lf 1810649)) (lf 3539273)) (node (node (lf 11342766245) (lf 9371846809433940754486) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 1157559260223012968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211049) (lf 7453376403172240179226) (lf 7584211049) (lf 7584211049)) (lf 3375485))) (node (node (node (lf 7527046286980775231620) (lf 7600770212876601507868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 9372063002007264231514) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 130851414065166) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615677) (lf 135253084520516) (lf 8389615677) (lf 8389615677))) (node (node (lf 47830836387863) (lf 8043564129339985739806) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 141297579147286) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 115458653700116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293467)) (node (node (lf 86441664369572614550798358) (lf 8855355984270085161004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532535098593321030) (lf 15972810785) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1621357445551554600) (lf 1107993268392067094) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424599)) (node (node (lf 96768634421388) (lf 9298086856935755857978) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125265038) (lf 90169349013516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 108862657576996) (lf 2056371) (lf 2056371)) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 9799024772) (lf 9371630615761105649680) (lf 9799024772) (lf 9799024772)) (node (lf 61026049777679) (lf 9298122885732774887482) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 97865930522636) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 135250937036836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863553039) (lf 9150296715071022415900) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957927) (lf 9372081032898448162936) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7453286324582622838798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204125884) (lf 130855172161606) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 47832447049751) (lf 9371765731446508404766) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 2105366) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 8560090972305744085012) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 999903581619609754) (lf 9298086849239174463532) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13490512069) (lf 17248993398) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 945866977925742614) (lf 136904835670185) (lf 136904835670185)) (lf 3375457))) (node (node (node (lf 581671) (lf 9371864802941729341456) (lf 581671) (lf 581671)) (node (lf 3288703017) (lf 8855419050058031251528) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 7748299121773691174926) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 107763280150566) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10035389090458612408334) (lf 7822230220953321111580) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 17248124940) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 9076897040647423164430) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 135255500439656) (lf 1056895) (lf 1056895))) (node (node (lf 87421711769747) (lf 9371864810638310735902) (lf 87421711769747) (lf 87421711769747)) (node (lf 96718788214909369626001440) (lf 1157532866709061658) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 945840589646282774) (lf 6376087583) (lf 6376087583)) (lf 3162419)) (node (node (lf 160532187643941) (lf 9298077843139431333934) (lf 160532187643941) (lf 160532187643941)) (node (lf 120410282221707) (lf 1157555959272161348) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389533773) (lf 6567779565245240213530) (lf 8389533773) (lf 8389533773)) (lf 3244397))) (node (node (node (lf 10403029131) (lf 9150296712871999160344) (lf 10403029131) (lf 10403029131)) (node (lf 168228903354419) (lf 9372026965513663807564) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158341) (lf 6051225688587089690638) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393817) (lf 9002902911963730853926) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 46732801187861) (lf 9371783744745506291740) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949019) (lf 882794047180668942) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 6125012668180596998164) (lf 67626206978075) (lf 67626206978075)) (node (lf 3514795) (lf 9224317890641246437426) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 8855355982071061905448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 11141390374) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 909818389160312854) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 12215238823) (lf 9298077846437966217268) (lf 12215238823) (lf 12215238823)) (node (lf 121509793849541) (lf 1157555959674814538) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538449985582) (lf 108861986488346) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 9371927857734559154200) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593222676) (lf 9298140915524447191126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 7453232281387094294542) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827377979483) (lf 127555295051826) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99516339626117) (lf 9371927859933582409756) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124077) (lf 1157522970701611028) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 7453232284685629177876) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 9224416983027188301898) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 9371756731943835041836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839069255) (lf 17248600134) (lf 5839069255) (lf 5839069255)) (node (lf 1777825) (lf 909824986230177814) (lf 1777825) (lf 1777825)) (lf 3342667)) (node (node (lf 128105521160359) (lf 9371909859828724056118) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 1126030759531855982) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731607728) (lf 8781559990880253329434) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506557)))) (node (node (node (node (lf 1613957) (lf 9371648630159615164432) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 9298140900131284402234) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 130851279847436) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 7453367401470543560740) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113810124972175) (lf 8043537106642709839900) (lf 113810124972175) (lf 113810124972175)) (node (lf 855785096552530086) (lf 141300800765985) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135804653068487) (lf 8560181040999756775438) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634747998) (lf 115462277578826) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84628054252200188107210772) (lf 7822257243650597011486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 115459526115350) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9224263830953043476500) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 270367) (lf 8855419034664868462636) (lf 270367) (lf 270367)) (node (lf 128107132035269) (lf 17249026170) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355079848104) (lf 1107996566926999574) (lf 136355079848104) (lf 136355079848104)) (lf 3490145))) (node (node (node (lf 13490135173) (lf 9372026932528314974224) (lf 13490135173) (lf 13490135173)) (node (lf 7583703057) (lf 8855365009061525962828) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 693632409685639182) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 127554489745446) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252850316) (lf 6863008536317934354460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 1157540562351046668) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 747678904554274836) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 137454926381166) (lf 2105599) (lf 2105599))) (node (node (lf 102814874558611) (lf 8855419026968287068190) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564833) (lf 1157555956453589018) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 1125984577425457174) (lf 6375989279) (lf 6375989279)) (lf 3326259)) (node (node (lf 810742502202318980) (lf 9298140893534214635566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119860459298954) (lf 909835985037639750) (lf 119860459298954) (lf 119860459298954)) (node (lf 1639378441600843852) (lf 91269800181786) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3309935))) (node (node (node (lf 13624369291) (lf 8855211858086892765208) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 8855392031758801862734) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 6125057700878335901710) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 8781559997477323096102) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243039680132513813) (lf 7822338307344378200092) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103916399648923) (lf 1157555955648282638) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 6125057704176870785044) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7748542346939895201862) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069845) (lf 8855419032465845207080) (lf 51129237069845) (lf 51129237069845)) (node (lf 178126521434181) (lf 1157552658723962918) (lf 178126521434181) (lf 178126521434181)) (node (lf 729121) (lf 11945787414) (lf 729121) (lf 729121)) (lf 3293509)) (node (node (lf 57727112241189) (lf 8855392017465150701620) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 1044950573076250706) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773255855) (lf 130852219371546) (lf 140203773255855) (lf 140203773255855)) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 6346391615862070296604) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 9372026971011221946454) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 9224119712466432475150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13946297033705294348346) (lf 137450899849266) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 6641530511650192507012) (lf 6862945487022662680606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107765) (lf 1157540562887917588) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 9002758786880050085908) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 9224480033421971603530) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915351) (lf 8043618180232095678508) (lf 52228882915351) (lf 52228882915351)) (node (lf 13826064583) (lf 17248632906) (lf 13826064583) (lf 13826064583)) (node (lf 2900074) (lf 1107983372787269654) (lf 2900074) (lf 2900074)) (lf 3195219)) (node (node (lf 8560118009301034123428) (lf 9372080996614564446262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532717199) (lf 1126035157578367094) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056437) (lf 91270471270436) (lf 2056437) (lf 2056437)) (lf 3408255)))) (node (node (node (node (lf 11074183301) (lf 8043492064049366286352) (lf 11074183301) (lf 11074183301)) (node (lf 855780697969049742) (lf 9372026955618059157562) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 7748434228663000907788) (lf 14027448465) (lf 14027448465)) (node (lf 16443416757) (lf 9002902910864219226148) (lf 16443416757) (lf 16443416757))) (node (node (lf 783713206245908618) (lf 8855211860285916020764) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287311014) (lf 141303753916449) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108004270019068102) (lf 7748542316153569624078) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 115457138711701987074490430) (lf 135253487173706) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 130852689133590) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 9224443974938138624020) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 1319071) (lf 9298239971626505338924) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769540) (lf 1157559256599134258) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 876619) (lf 1098993765584617494) (lf 876619) (lf 876619)) (lf 3195235))) (node (node (node (lf 13490266257) (lf 6346382606463792283672) (lf 13490266257) (lf 13490266257)) (node (lf 16174686383) (lf 8855392030659290234956) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 801718802353143822) (lf 14698602707) (lf 14698602707)) (node (lf 140204444672215) (lf 137450094542886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013756563) (lf 7527109337371195686940) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 88520215674894) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 909808493555531796) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 7748515314347014651954) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 9150666011339979096094) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 1157562553523453978) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 882795691481792534) (lf 14967038159) (lf 14967038159)) (lf 3473723)) (node (node (lf 98967590576260) (lf 9298276001523035996206) (lf 98967590576260) (lf 98967590576260)) (node (lf 5167996997) (lf 1157559257941311558) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574827) (lf 7453232287984164061210) (lf 69826572574827) (lf 69826572574827)) (lf 3539313))) (node (node (node (lf 42334217707533) (lf 9371765728147973521432) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 9298276019115222040654) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 7453223274187839537166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554793) (lf 8781596026274342125606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108257235091) (lf 9371864809538799108124) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844221082) (lf 1125988427059118094) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072694811) (lf 7453223277486374420500) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440913) (lf 9076870049835984470086) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 9372080988917983051816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853765) (lf 1125991177113255974) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 14093533206) (lf 1827025) (lf 1827025)) (lf 3424585)) (node (node (lf 10920940896786848227364) (lf 9372080995515052818484) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 43435743043599) (lf 1157560358258262098) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788145326) (lf 8560090975604278968346) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3219847))) (node (node (node (lf 7526974222789667537028) (lf 6862900449926877265948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 9298239996915272777818) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 111060204470286) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615733) (lf 127556503011396) (lf 8389615733) (lf 8389615733))) (node (node (lf 7822230220957885309060) (lf 8043555122140730982430) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107357) (lf 1157560354097512468) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 107762072190996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522841) (lf 9224480053213180903534) (lf 3522841) (lf 3522841))) (node (node (lf 34636696838159) (lf 7822338316140471222316) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 17248698450) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 945863679390810134) (lf 62129453998121) (lf 62129453998121)) (lf 3342675)) (node (node (lf 103915460010125) (lf 9298077849736501100602) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 9395421196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 9076545771971115532324) (lf 2023635) (lf 2023635)) (lf 3539327)))) (node (node (node (node (lf 319503) (lf 7822230214356251344912) (lf 319503) (lf 319503)) (node (lf 8781505959783715618958) (lf 9150503904843137646664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 6051198666989325418510) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 8781559996377811468324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354310794) (lf 6862972507520915324956) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639465) (lf 1157506477490077708) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 9224281842053018107918) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099733975230) (lf 134154512400466) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738740763) (lf 7822338308443889827870) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 137449758998550) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 801725399422943254) (lf 14832738461) (lf 14832738461)) (lf 3522857)) (node (node (lf 1351717) (lf 9372080991117006307372) (lf 1351717) (lf 1351717)) (node (lf 1486246157188956235) (lf 1157533969039278148) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8389533803) (lf 1126034055449444374) (lf 8389533803) (lf 8389533803)) (lf 3342691))) (node (node (node (lf 109962438246532) (lf 9371648634557661675544) (lf 109962438246532) (lf 109962438246532)) (node (lf 16174686377) (lf 8855419052257054507084) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739747986) (lf 945833992576483342) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577650871) (lf 7748515307749944885286) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1157516373229092878) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1098959680723664916) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 7748542335944778924082) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 9371765736944066543656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1450145) (lf 1157552658589745188) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1125990074983677974) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 100617059377319) (lf 8043618184630142189620) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448837) (lf 945866983227408458) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 9076545766473557393434) (lf 69826438094895) (lf 69826438094895)) (lf 3211639))) (node (node (node (lf 86321394720907) (lf 8855355973274968883224) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 9371927890719907987540) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 91268994875406) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812229816) (lf 107764085456946) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339658901) (lf 8043744272225569259548) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126003273486450842) (lf 738678859507204116) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733439179) (lf 9224110708565712601108) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 8560235117180634153034) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 7527082324569524437036) (lf 103914386186389) (lf 103914386186389)) (node (lf 116561924366468) (lf 13153894433) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105565) (lf 16509747222) (lf 2105565) (lf 2105565)) (lf 3162443)) (node (node (lf 128104447402149) (lf 7822338321638029361206) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300615) (lf 1157560359734657128) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 7748524308352129875994) (lf 7584161873) (lf 7584161873)) (lf 3391869))) (node (node (node (lf 7527046286980976582788) (lf 7822131141761518780444) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 30239992635415) (lf 9372081016405773746266) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 134149948997646) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566557) (lf 137452107808836) (lf 8389566557) (lf 8389566557))) (node (node (lf 3691192343) (lf 6862999530218191224862) (lf 3691192343) (lf 3691192343)) (node (lf 4228341807) (lf 141298250317846) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 130851816718356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326235)) (node (node (lf 86441664369572614550798350) (lf 9150503889449974857772) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101532535098593321028) (lf 17248927854) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361843598065704) (lf 1126007667169984534) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539287)) (node (node (lf 103365905588364) (lf 7896161328929044070458) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 7305649320498383061004) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 111061680865316) (lf 1728691) (lf 1728691)) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p28934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c360819f1f6d3fb64b586af0d6627b435889ef0c0a26f407289e49fd71abc35a89eb0d621dcc4f74f7180a21abc35a89eb0d6627b425089dd0ae612ac20586a5055219543e586c3120e064c36b88b500d6208411780a8920f014435786b513d61acc4f684a113ba15cc25586b113de241c2d3882100de278a4f2c56506860cf408a496b8d5e1ad44f584a10d6227bc4b5835d1efe1dca4b5c6af13ca157c2b486af0d6227bc35a89eb094227742d389e307a201441e680490d6627b42b9856506860cf42d4896b00de01c40398821116a3dc415482a310ae26f400380d502293fa635986b1067a0ce4310835f0be6006400d82729f8f012400349078d621abc4f782f50a1e1ad44f5840f045e065435989ed0d4a0d0c4834f718d621abc4f782f50a1e1ad44f5840f045e065435989ed0d4a0d0c30184a7120f19543e487cb0d821b0c38186d70f1605640528551022e05cc0408189120d128635786b513d61ac44f78fe70d5e1ad44f586b313da12842ba893f006e208401c88571fda3fac7b88fc69fcb05947c1c04f000d3dc635786b513d6103c35989ed095e064c35889ef00a202a436a86d70db21b0436186c50e061bc43a0878d0222279c45a80730ee5279e35886af13de1a942ac83430662143c17a855102b20c9c0bd81171ee1128635786b313da1ad44f586b113de15a42b2855f0b52169c4b589e31fe63fbc7f483cd07a20124028806f00e6208445a8195045e143c17a8fe10daa1b04381815902b602fc7f2846b0942279c2198f829fe71abc3598fed13d93fc603480069fdf1abc35989ed13ca129c35889ef0c061a9432a87cf0d8a1c6c3e586c30dae1ad44f585a713c616a44b585690abe0d0419c8feb1fc20f441018391033e2f740eb8621035624fa7f0c05100de20840ca8fe09fdb0a9c154893f0072215a7f5c22d045e24fc01b88209fd31abc35a89eb0d6227bc1a98fe78b4e278a7f2c1170d5e1acc4f686b513d61ac44f786a50ad215942af8343067202fc23981630c0222d432a814b0f9616a42d386c312d6278c36b83d100de20847f1c22f1fc3103c0544fdf8bda12527eec7c91fb71f843ef4fd98ade1adc3ca4fd78e261d3e3c2874e9fab16245ee46f78d921bda57bcaf70c8a2bca7e9c66b166d3f467c687c89f9f0d343a4c56f0e923f363ea87949f97002c0034fc98abe0d0c19c8167016205927e3c6af0d6a27ac35889ef06820ce42d481ff12d53f1605c80069f87012c0a34fc181723efe02580069f7b3ef417582e711313ef644882f311893eee35584a10a4215420c4c3310ab20622097c133025e001a7dcc5510d261fac3c34fb78e62099a7d4c2a30d560b943368fa89f6b08c40ff4143897211b20a0c143000a05022f5c6b5083e17aa555caa915560d127d9c5f505253ec635a85ea95bf2b8456f83449f5f02c40774fad8e7a0c9a7d5c5dd0b893ea63498f9d9f3a0c9a7d3c04700e93e9636487929f471b0c3e54fa18aa21c0c3f0878888a7140429084529f3f066428f807302c9114e24e84270aa2114c3c487798fc21de23c7c6c70f1e15427cec73b0fd71fb43f546e78fae1b9a25ec4bd0cc13e6e09287710df31f0437c4f99858e397a7cbc4a708ad3e562c3866296b706ac17c827496932d745ad8344968f2d1c5a483449f270c3c16b4f918ec21dc223dc47b08f2154239ac7ed0e691a5e35386969f1f1aa4287832702b61cf47c6c7e10e053e2e35685e3064e1ec43d987408f7b1dc43e087d88ed31fb43b446bd8eea184435e87bc8f4b1f543d24f8984e206da3cbc7970add1bae3d686ea934f1ad435886af14b616ec529495b8d62256c4d34f878ab20d0c198813b030d3e162af8559017602dc27c4f838ad2157c003800f1f0300241e84f7f86820ce400d801504051d563c287549efb0dd41bb8bab1ef7003c1ad4f79801e001a7bbc017000d3dd635a86af0ba11d863e087609ee71d243ea87269ee3061c48347738b5225aa38ac4471eb11afe35f87148d771aec3b94f6f802a0f241af46b78d6e1c3c0d44f6d888e3dae2168f6986a23d9e789876c9ecb006400340ed81da037400346df8faa1b7a7b1c14b02453d8623a842e9ebf09247a8842c9ebb1e143ba4f5b8c0e3d623cdc79b0add3d662b7842d0f371e6c7abc7ad0ee53d561c285888d771aec78ec79b1e393d4e217824b1ea31dd43c2872c9e9f2fac2238baa9e9b2f941ea8bb89e970a04791c56f1e46092a7a4c015000d3d1e1de8f1a9e8b0f542ee8a2e9e87031457a4f418aca157c00b801b08e53cfe0a580ce9e7b09fc58e4f3b816a001a79cc28104953cde3cd856e9e5b3cb479ac1a90e4e3cce3ea870e9e633cb4797cf230add3cb612e82488d9b1f543664f2b8b2e3c6a794cf010ec13c9e12f8f258ade0924791c79b0e571eb43954f2187663c6a78bcf1707413c3e2b783d50f3a1d941d0495b8d6a1ac4787895a9e2b3c541a647658f0a1d9278fc3b7073d3c762c9856e9e373c5c1cf4f19802a3c1a78bc6b90ec13c563af8f138faa1d22788c0450156026a787c6b50d6216ac2d689b292b7256c2d389589e1b008c5834f0b82960172784c0091e0f011400347538fae1d4a35cc6b91e0b1e642b74f038b5616b453b4f018f821e6277fc023004e2c2a77ec40b045a15dc2f14efb86820cf40df81ee9df315a42b2836d072d) (q (ReplayFast.packedGroup 6 0xd0c19890130c5229bc24a80b9030d3f5e1a180451fad404e35786b501a621a42b28559201a02e458e8495202d40362ac83430662061a55fc55f06860ce409381629447002435786b501a621a42ac8343067a0ce41988b07201a2afc00390132032288c80a8276a033404c35a86af13aa288c35886af0d6a2a143598a830c0a157c1a1833915ea209c06080b702c623aa511c6b50d5e15942ac833d066217b42f88297092a288a80bc10114dd405612780b70942061c07d8938a0271ad4357855906860cf419880b10166061c1478939202303ec250500f867a0ce413a80b304f1260e530898313a92afe0228f0d157d403658386af0d6a034c434855906860cf41988081031624e407d816b09420a3c8068857008e2c92806c6b50d5e157c1a18339049e02cc05b89d502c62b7406088eaa01702ec13b4f938326044c0548a958de21f3436b4a2394de040425049b5817e1abc35986b51506034c43482a9095e064c02886b1150a2c6c08786030c0a1bbc53089d50d8203ac3818fff11d51cce35886af0d6a2a143598a830c06181453080e513a9074e3f6873281a7002402881d3000e0d0c19e8565022a02fc35886af0d6a2a143598a830d4a157c2ac8331016202d406b80d501a6061c53089d50c4223ac49c85090c060bbc54a8fff16621c2408d86c714f21f9c39ec4f90cca1a0a0e9c343067a159408a80bf0d621abc35a8a850ab20cc4022818b1272074c38bc8eb0dab019c0328a230489074e0c78047008a014435886af0d6a2a143598a830d4a0d0419c83310a1e0bd47ff87030d821c5c39e86d51332402c4aa82a7044e0c9c1848305060226d42508a17042e3e4c0dc824d03a606844ea500b8d5e1ad401c8033145620bc114900a8dab1ac435786b5150a143c0c780511ffe1c0c36086d5008a0d0419c833100c201a44178245081202a4112822b136a255410b81dd03f5402e20681910daa02a27d0cfa102b14026154865102261f44803c7910de940160268006a0071ad435782150ba540060588fbe9fff0bd40ad4827972e2d4c19e833116360a3c4134ffd9ff61e1a7f2c55f06860ce47f280f08d8b1b1436c4ffb8fda1c2a7fbc5650ab202d42494ff580320d7a22fc45f0d621acc31082711fa93f860898f7102b526f639487bf8fae1efa22fc24508be290c0058617137a3d0e0ee81b4948f10ac7a8824688bf17cc22f82451e8612842f685650ab212545234fd7808e06227a1c33d06620a3a523ca470d6a1acc3578f429fab09144de8a4294970d9c1a74a438d6a1ac43578a4314962a125d5cbab076e2f2a7a1cb990b4e2a0c79ec62914dd2e6635986b10d5e2a1c3148a72949716ac4cf4a438d6a1abc5214a4797323cf45aa4a438b4e288e2d6899893f31acc35880db01b218824e4c0fb0c522c724c1c6051e8525261c8835a924f0d4446bcfd7034d218e35a86b303d2162a413c27f09411b2636486dc8e6318140608af484cf05ac5654245848a26f47fa42458d661abc52586b5148e09144a4857516f61acc35a858b048b3fb4009819f0d5e1acc52586b1149a1ad452386a5048a288c25585730b52260c0d589c906b6181417782a30caa1f24360873104ce02fc7ea82c38d661ac42b2855f0c4217c423542458d5e1ac452686b5148e3fdc357803910c600dc41386b314961ac452686050489099605d8006848b1acc3578a4b05461ac452682ef0d6a291c11781951fda004c0cf86a50abe0d0c19e8339066212bc7fd80bf0182235c0b180471ffa1b0439887df04ca090c16183270e7e1b0c3e586510c4604bc4fc824505261282161c6af0d6229343528fe1124e04ac09689f914860b0c28286829fc31abc1808fe09ffb1acc3578a4b05461ac452682ef0d6a291c11781950d4a1cf4193812f000e27e40938301124d3fee35986af149612bc15186b1149a0bbc35a8a47081e08bc0ca8fed00a2067c352855906860cc413387310d821b54377873d014a043c193808102ee062c4934ff9895e044a7fac6af0d6a291c3588ff514993fde4e481ab1feb16a44c14ff38d6a1acc0ef858a9fdf0a4414084a09fdb0ce41a086af0d6a291c3588a4d0b5207fc4c14feb8e920d423cac7950add3ca62b78f2907393f9e1a68fd703493f8609789f89f6f044c7b8c7030fc21bba4f6c6c50f6127ae030800693bb0d0419c89dd13cf06b44f2c009040527761a08339000e26f40d5803f00c207fa4dec341067207ea4b5c6b50d66162c01c8588927f1ad43598bdd1682241e0f68590916b19541bf87cf0f661d6242bc009000d1dce006800689431ad435886af13de27ac3b986af0d6a27ac35889ef09423f9a410c0bf08e5128635786b313da241c42b82a9032612844ee84ab0d6a27ac205893f00a201cc03788b5104208bc7f086d50dae1b6436086c30d8a1c0c37887410f1a279c088493f8d5e1acc4f686b113de25ac30289bd120e215c15486b513d612844ee85730956102c2b4855f06820ce41e88203068e067c0d5837f127e1d7411681d713c71b2438f496b8d5e1acc4f6890710ae0aa435a89eb094227742b984ab08161ac44f786a50ad2157c32a85a70f9e278c362875906fe3dc41a383d0920f25ac35786b513d61acc4f684a113ba15cc25586b113de1a941a083391fd63fb44f280bf01ca03844de88b505de0a8c32a89070f92) (ReplayFast.packedGroup 6 0x19ac05b845684a3038c08b86b50d5e15941a1833d04a61b2c3778115078221a4060825113a91bbe071804f04a61b2c05b80650ad2157c003801700320f444e446cb86720cc416c43c18d6a1abc2b28343067a04541e0886888af038c08b83990d621abc35a8a8505ea143c0c886b315061a9419e833909ba1e0436587010fba055c34180bf0c02181413b89d484a7038c08b8399160e1ac435786b5150a0bd428781910aca15641a1833d0662199416a84dd0f0217d42fd86cb0526125438084a114de055c08080bf022a21a2071c399160e1ad435886af0ab20d0c19e8331030e24e40718a790236094c43480fb09420f0406089d508ae2cdc339824d1f65115e35886af0d6a2a1419c83310cca19ac50b824d05b50f0635786b30d6a2a0c15484af0d622a1417a850f032209b67db815684a71abc35a83310ab20d0c0c389390a4e046c3588a8505ea143c0c88565067a0ce408a80bf0e66055c59887010d961e0426e86650cd6285c2f982da81c71ac435786b5150a0bd428781910aca0d0c19e80e304a621a408a80bf0e66055c59887090d8e1f9c39e425381c61abc35a83310ab22c1c1a1818712721ac454286b31506159407e80fb14de128412986ef14c1094e15484af05ea143c0c886b30d621a9419e83310882180c0618b3102ae2b74310826d0e06115c14940e38d5e1ad41988559160e0d0c0c38939067205bc08c8a1701c629841e088690186094a1e0c6b50d5e038c53083310ab22c1c1a181871272046450b816f0aca0cf419c8115017e094e1e0866505b9038e35786b50686159419e87df10d2045435786b5066215645838343030e24e43ef886902d61ccc0718253009a0e9c22f8ad284a7094c00347df8d5e1ad41988559160e0d0c0c389390aca03f407d8a6f09421bbe218863f09291b0617a850f0d063f7432842538d5e1ad41988559160e0d0c0c389390232285c0b786b1150a0bd428786b315061a942b2833904a60b6c33284ed017a02fc1e08a6101ba035c4ea88690c0a0a8c25780fd0d0629bc3ef849508af1b0431187c90ca10f0635886af0d6a2a1417a850f032201943598a830d4a180c25386830fbe1f8c3f386c10d861b1c37787890ef61c242a884571ffe0f047f683a314aa100c1ff882f145600dc01a895510d20a9c089499988d20f4422f42538d6a1abc2b28343067a094c05984a1022a26624e4c339068207e4077473d85ea143c352855f0ab218042f8873c933303ec434498380ca0d0419c81ff1485185e2b4855f06820ce402781ff02fb0f3c077ca430489034e2b28343067a035c08a40658d621abc35a8a850d662a0c02880d310d2064c25782a900ca27540778f7101de002435786b5130624e406988690326157c1a183390c2e058c08b8047025e26640038a170fba04c418086cb14f21c2c293817c8c2f03bc35886af0d6a2a143598a8300ca275430280090c2e001c4fc8b1a93331ac435786b5150a1acc541806513aa181417780090d4a011c0978007142e04c453c85050cd61a0a077c6af0d6a260c49c80d310d20cf419880fd01f629bc25080ef0e2f18fc14946d58326143c0608ffe8c2f1ac435786b50daa2a12077c6b50d5e034c4348983127203f453786b1150a01944ea80090aca15642fc84950176001c02280470e2e052406080ef15ba05ac55a40658c2e17cc032440982363f4a032c61700121abc35a89831272034c43480650812001c12790111635102635786b5130624e4022804715a62cc40b58b1a80cb185c2fc80651446002435786b5130624e406988690d622a143598a830aca157c1a183390c06298423680bb000e011c0b188eb0812046408d8a1714f2093421884a1139229ba204cb2d0c8a2cd2075caf715e9019630b80090d5e1acc35a8a8301a621a415484af032601443588a85017e02cc075800702261bbc37886c10d861c0c36b8fff11d6019402f8067133220bc1228229081202a2511c8631445185e35a86b31e7a162c30b49b58de61c6e3d9871a8c2f3cf435786b50012288c3598a8301a621a415484af00a21ac4542833d067200ec0e289b50c02402413981b300d623ac28782f51fc2030c30b8a609fc3064c7f050098d5e1acc35a8a8301a621a425781930d4a0cf419880bf201126d635786b51e7a260c49c86b31506034c434833d067209dc80e8a230d6a1abc0e289831272034c43489b501fa18fc53740eb8d621abc35a8a850a1e142447580eb14c126d635886af0d6a2a1458d867f13693cf619e8f3d14460ce40ee8274a03b0cf41988293094203ec58d8b150c8a2c7280dc48d05254026149862320113cf635786b5130624e40698869067a0cc42f885ed0526128407d86af0d661ad454185650ab22c7424a8f3ca0331f3437849839fae260c42b900d8ab20d0c19880b7030d260e19e8331201a260c1494fd196822bd412d8b9693073f5c42b86af0d6a3f5c19885590686061c80b81170c461acc54180d310d20aa4257819300a21ac454286a5157e02e447589830a1e0bd430081591fa2194280bc011202702c4003500d9fae1abc35a80d310d2404c2f685f71306004400380b12019260e35886af0d6a2a143598a830aca157c19e833904ee11b44c1501389423f5c80988569ee323ac28780c11ffe3dc408750158e7e0c9a809c6af0d661ad454185650ab2))) (q (q (ReplayFast.packedGroup 6 0x6440fc86010d662a1c03286a50ad215942af833d06621cf415484af074e15cc2ba8a2d12ae0e5c018803702fa20cc028822f081e3e4c05480c30da61b6c36c8a630fda1e443d9846b0e421f4437986510222188c45a80071fae24ec07e80fb14e627bc77c8297037e296c0dc89bb010a0c242de8208916b0cf419c8005017601d442dc1ab04e5099e35886af1fae011c022893b04ce2cb21d3c1f908f617c41d3482f87860f44526477b80c2018c22f899e8e7b1ac435781f90e0b0d0c2b2833d0e090e9e35886af0aca157c23583a714c511ee35786b103f218043598a8700ca1a941a18565067a0d1c23d8a2d0e120aa4382c11510d511ee35786b111da1ac435786b3150e11ec241c2a70552255c01c886a88f70e1c2f881f90c021ac435786b3150e019435285650ab21cf443584af08f615d44ab8037106608bc207877b0ca2188c2488a73090629341a98a6301862bbc3828aea89070644286805501521b7436c87470f661e4c3798551090604423bdc065081e08bc35886af0d662a1c25781910f961f443e687910dae1bd4054811300aa030c526835314c511ee35886af0d662a1c39e886b095e0e1c2f8819103f2180403286a50aca15645798bd10caa030c3e587d114c61f343c883530f161bd45268111080e143423d849314e51cf61c385f10d621abc3598a8700ca00e44ab857517a22ed438285ed17bd1c1635886af0aca1564311847d092229ca381c6b10d5e23b40fc86010d662a1c03286a504ae0a8c16183470e0621ac384870514591c262058573095622d2382c1f90586003c35886b30c420d4c01c81b51fa91c0e35986b104ae17b42f981f9058617c431086af150e01940608af30ae628b41a9873d14991bbe0b185df808e3f1222fc6b10d5e01942d58a4c874f2bcc5d2844917a10b6e5e88b1508fe29ca0fcc5f1074e218c2f981f905b61ac435785650ab20cf419885ed12d6124414886ee874f1ac435781f9074e0b6c3598a8700ca15a42b2839708a728b42b98b7a874f002c0fc82db08be02fc35886af00ca1a942b2855f0ab20d1c2f8846714c60d742f785ed07220e9c2488a7f14e6109c5488bd10bbe114a1d3c4f509f20e9c80946c793de190c42d41f98d8e117c2b4855f03f2119c1e841f98d8e1acc35883410672188413881f88d8f117c35886af06861564198801100d21b1c00380b50166061c31446c788be01a480b4409810a24ea16dc45f02fa014416d804900ce102438186c716f51c0e22f86b50d6615a42af8589070a0f32363c6b10d5e1acc543845f00ca15a42af8573145a1b0e1c383cc88130194357870308be02fc30080650d661abc2b4855f0322143c17a815b0e0a16a436183cd133a1dec1a384671f2e262a16dc60102fa062400880bf00a21ac435786a50abe15641a183390662001c4fc80b50166061c417899f11360bd40c8850f02b61c2436387e70d06199416d84f9081120be19885590686061c03286b10d5e16a4314c93b0bda0f0635886af0d662a1c2b28559067a0cc424a829314e61284314810716390626023901682fb05f40c483c108be02c47b2882e87830f04250833d066217cc2f68292918f019435886af0b52014c4764869801e0e1c1ad43c18be20f02417c56908af157c1e843c18bda0d0c19e8565022a0f040328559092a20bc42d85a90d661abc4ce898d0c52115a42dc6b10d5e2e6422b8a72905f019435886af10a216a4435482581623dda3f1c7910e111cf603286b10d5e15942ac8343067a0cc424a81150526169c377c4a1173229cc435845782022c720c4c339066206242f782dc84db09b447388c7023e222a136c4571236046c50841898abe15640c485ef0be213e20c4c5ef0be6157c19c834302ca1abc2b483410dde1ccc508826d015e0624412891b02362a8402981ff081109b635787331422157c19c834302ca1bbc0be85650ab20cf4198873d166e1f8c1368b2909a62cac08a818715fa216c48d80fb01fa128480d8a088fc70fa41d847df86a60f4239ec6af142215641a183310236061c48d4733964a2e3c1638b5c8ddf1ac435788ed11ce231c3358b8e82fb0d0419c81ff02fa1bba204c6b10d5e267c47c8993081225c238bc33d022a00f20bec04d02f91bbe30b834106620f040be80ef074e0e947ba821d0abe0ce41a1816500ca1ac435786ef11da1c0e2d4889a8ddf0d0c0c48569068202bc03286b10d5e1bbc2d488331376296c029808715391bbe03286af1312257447c89930b7a046c597417d8ad2157c0be46cb870e00fa22bc11d023224d21e0c341067207fa136c5690abe0f3c22f40e3870e00f2032c33900ca157c1a186af0d6a038c4758167001603a60b28fc90c2e001a073c6b30d62039c074862081c7038c03285690abe260c1e78fec84a32ca41de8aa081c71ac435786b5150a0bd428786b3150615941a1833d01c6045c1288a6104da21a408a80b1078109b625381910552030c13643c181c6013c7e5425181c61ad4357825114f213bc0278b0700ca15a42b2855f07823de44cc846a878313cc35a86af0aca0d0c19e83311f0a02c47c38115127221a407d80fd09421c5c537425383fe03ba128c6af0d6a15942ac83430662094429185270a42295449c8a6f03160fa424985f70931094626180e3009e052435886af0d6a2a141288a17028a) (ReplayFast.packedGroup 6 0x28b44ab83fd072e00e401b803110d620cc0c982a9095e103c03580a91f261b6c36e86d9017e1e443a387b30e861e4c3798111031624ec07e8a73092603c437780bf005e1ac4357833d067223b406180c114c6275c1a98279035601fa078c6b10d5e15641988343031624ec05f86a50abe0ce454e816702ee05e4476832702aa1542035c6af0d6201943598a8700be15cc516857512ae00dc419803910d600c42b485650ae20e5c1a1855f0672014403580f1017e059c47680530182267c0d589d681e3014435886af0d662a1c01780e911da231c02a899f149a06ac1a989d701e6298c3038af481d30d0c2af833901d101ae02880650d5e1ac43598a8700be15cc516857512ae00dc419840f007221ac25782a9032600c42b485650ae20e5c1fe802f0686157c2ac833900c2044c37887cd0dae029c10f806b01e6403c00380f11fca05941fc81290812296a079c0f31f9203da035c0510d621abc1a0833906a601aa10fc02f0d621abc3598a87067a0ce40758af504f22b842fc89d704ba2b9a030c02f0d621abc1a1855f067a0ce405f816704f223b406089d680bf1ac435786b3150e0a5c241829707fa1c241c885490d5e1ac402f8833032a01843c886db014e02a41ed87b70e8e1c7c3d887b30f9e1bd43598a870d4a087c4ab803903da21ac25781130caa02fc22743db80a2019435886af0d4a15a42af85e307b620bc5cf421f80a21ac435785690abe0d0419c81d7033e0f44035c203149a015c4cf40618d5e1ac402f8833052e1c241c8854907fa1acc54380650d4a1c743da85e30b6a087c0dc81e912ae0a9c0ea405f852e1c241c883fd005e1ac435786b3150e0d0c2b48341005602bc01b803500a2255c43582a7032612bc39e805f14c6117c4cf806b00c223b400380c30a96044c17686f513ae1e44807871d033e075a02fc6af0d621cf452686b3150e12bc028802f0aca157c2398469017e02d4003805f00c223b44cf850d05e23f8239ec6b10d5e1acc54384af00a200bc2b2855f00c601bc0368007133e23b4178854b14c611cc05a84688a97030c2858fe08a9300bc35886af0d662a1c03283430ad215942af83410a9615242078407106629340578037006a01bc036805112ae21ac4cf88ed054e0bc47f080c312691c2614b83fd00ca1ac435786a5068615a42b2855906822b2c1cb8bb507b61c242f1840f0802101c4198a5b149a02bc1e483f88e1315a42b28297072e003c35886af0f621ecc384873d10d51dee579827904c6275a39ec3430aca0cf43e581148e131bcc3e78a93176a1ac435786b3150e1a942b28559055212bc32981110c46121439e43fd80ca1ac4357822d045e255c01b883287b71ac435785690ab216d41ed83fd14b51c0e01786b10d5e15942af834708a21c0a10fc5690ab20d04198821e889f00bc35886af0d662a1c2b2855f067a0ce413c847313ae181c53142978d621abc516802f06861564198818b127624e4435829717ba2b2c2278b14852f1abc358893910d628b435a86b30b2207a40f68297104e1c24005803d0ef6001a384c6b10d5e1acc54382a9005e019435285650abe0cf419c827913ae25543848af5068e031438148278d5e1ac449c886b0ab20cc41a1818b127628b40178827127d0a5e35886af0ab20cc41a1818b127600bc80788b513ae0a5c4aa882795fe113c55d4297805e15942ac8827163602ec249829692ab1ac4357855906620d0c0c5893b04c62b6c55a844f82f2113a3bdc56906820d0c05786b10d5e1dea49cc6b10d5e15641988343031624ec35a86b30aca0cf408a800b0f9616440f4803310662b1435886af06820cc4041821713750a5e35886af067a0cc4539810713de0a5c2fc828e916b1acc357833d066202d40598ff7051e190c1e047cb8d621abc2ac83310686062c49d856915962ed458a816b165a02c4003804f1169113e0c786b10d5e1acc54384ab00ca15cc205802f0d4a15942af8559055203f453984990c46194c3e587cf0fa21f343d987910f161d6437a855106fe044c2278347126b02fc381c47314c5087e1fe821f0e0523ae10f89ba916b2f141fc83d714b51c0e35886af14b601944dd85bd0d621abc52d86b51376175c0438ace8c531e4436d41f9845e103c052417d831605e449d402f82fa15c40fc86010d621abc3598a870d6a1a941a1855f067200bc31488eb02ce23b449a886b055212bc32a87cb0f9a1b5c45a819100ca1ac43578341067220cc01d822f081e07b4381493592d605f2475c17d0d621abc475896b10d523ae028817d0ae2180435886af0d662a1c03286a503260aa425786550f961f3436b88eb1fc620ca475c6b302fa18a435a88b5806e162a39ec49914e511ee359847a805f05f42b881f90c021ac435786b3150e019435a86a50686157c19c8003001e0024161816711da06440178a2d0b22102c255802d005221ac41982a9045e19543e587cd0dae02a402989dd133d00be35886af067207e42af83430012059c4768191001a05f42b886010d662a1c03286a5068200bc015886b10660aa4257822f081e19543e587cd0dae1c0e05480530406267a1aac35506ae3fa2314c6b302fa11ee35a858882fb0ce40fc855f068605f40b38163008e1ac43578009000e02e455f80b70c510e9e5da8b1508fe2f420bec47b0d5e1ac438189d711da)) (q (ReplayFast.packedGroup 6 0xd3216dc96f0cd22642153c3bd15650a5e2df85bd00c9099e0ee8b5084cb021404388fc84c31364129c59d1e3508e65208a3f0b5225ea10fc2450d6a1ac451785b912ea16a451842078c8a2e0a0bfc19101860a94089417d847202ba0b3c59b0b8a0e743b287ae82cb170c2ba862e82ab1064289856c82531ab42f140f7884202ba077c6b1056e186c32f40eb8332059a074c00f129103161578034814315447fe818080c3005c0da4035896e0452017c0a1005e002401a80450d621abc1a1855906720cc480b8007016602d416b8187143624ec39985f5078100be0048035008a020435886af00ca0d0c2af83390156001c419802f032a08bc20780a711da1b4c0b1812f157e04c43f68117143624ec53f870b0602149c0bf402f80c200bc35886af0aca157c2398a63018a030c38240c58d621abc017856500c2157c2398a630d662a1c19e833915ea2ba4303844713ae402c57740a186820ce4129856908ae0186030839108f6018601a8081005e1ac435786b3150e01941a1855f067a0ce403080e914c6129c05085730aea28b44ab8037006200e41fe8007106621ac0ca840f014e0aa436c87b30de6044c05f80c50186275c4768277016e058a050c06101d61ac43578bb501422bcc00c80f7000d028635786b101d2298c3598a87005e2f7430389d700c20cf419c80bf0896028413b8bd100360992074c06101d603bc07481290142006c003412981d603bc07480611ec903a65da86b10d5e03a457980f7816a3fdc16d40e9805e2f7435886af0aca157c19e8339017e11b405d80e881df018401a8081005e1ac435786b3150e01942b2855f0ae615d4516895706a60d5c01b83fd00722934003883310d6101c0ca82a9095e029c36e86d90e8e1ecc3c986f3022602fc2368433086a29cc53f85031f75018601a80810d621abc3598a8700ca0d0c2af8339008a012c0b288ed03222dec2b98575145a255c01b83fd007220cc435840f055212bc05386d90f661bcc08980c30182018453189d706a606ac07740f1879e0d62075c38700ca1ac435786b308a62a1a074c277172a097c4eb405f8d6a1acc7aa4035958a017c074838d01d200d402f802f0d621abc3598a8700ca15942af833d067203ac13c80a113ae15d44ab83870072087c239886b018a298a075c0e9006a017c35886af0d662a1c03283430ab20cc4075857512ae00dc01c883310d6062c49d8083010a26ec52d8efb06da1b1a075c6b10d5e0d0c2ac83310016062c58a893b02d62cb4058800704ce185a074c03500be0d8435886af0d662a1c0328a2d081615cc255837d0eb21ecc379847b1526028405f80e910d60aa408940e98d5e1ac407489d7006a01943598a87145a15cc23d80a11526102c255805f06c20df43ab87cd0f161a941a185590662039406f818b162a298c476893b02f2142c2a840e980ca1ac435786b3150e28b42b9847b006a028400580bf152600bc5ee8b3f081612ac02f836106fa1d643d986f30eb61e443a186a5068615a42ac834106620a8c30382610226298c43580d7000e062c58a8267127605dc0578327045e20ca050c02f17ba2cfc35886af067a0ce43bd4035814202fc0cf86b10d5e1acc543806501d60ff40748037006a255c4358575054e03cc0c984af136a044a074c0eb00be0e1c2a483fd0142005c05f86b10d5e1acc5438065106603c42ba8957007221ac15484af1f26014435886af0ad2157c07483d111da015452640f18d5e1ac4419819501d6017c1c3854907fa028405f819f0d662a1c03286a501e216d42f187b10f6e1ecc3a386f30e3e03cc4ab803910d60aa47fc40f3854e075a078c05f01d60e341a0833101e2077410e81c281e32f6c56586b10d5e0d0419880f3169d03ae0508017033e017c1b0802f0d621abc3598a8700ca1a941a08331145a102c2b984ab06fa24fc3ad87910f6a03ac56580f1106600fc11781dd0bc62d3c2da80f3840e23aa078c0eb0d621abc51680a1002e0d0c2b48341015e03cc078801706ba0d6c031806f01da06da078c0650d621abc3598a870ae600bc2b2855f174a11a40788a6281e703ac03286b10d5e1acc5438a2d0ae6028400b80b5000e099c58a40f180ca1ac435786b3150e15cc1a48447149a2f440318f3a81d71ad435989068143067c02f802f0d621abc3598a8700ca1ad41a185690aca157c1a0833d0672028441980af001a03ac5168573127e03cc48380f081e70d741ad846d00c601bc003900b036d03ae01786b10d5e1acc5438065070e0e3401b80f112ae15d45ee40a180be00bc35886af0d662a1c03283430aca157c19c80eb02ce23b40508387071a11cc0788a6317ba2bd455880c70aea014c4eb89570356267a050c343001a02842b2871681d70194207822f032a017c1b086b10d5e1acc543805101521b7436c87470f661e4c3ae86f301d628b42b984ab06f903ae02f802f0d621abc3598a8700ca1a941a185650abe15641988387071a11cc53184a701d603c45698bdd175215d422689570aa200e443582a902fa0442078c6b10d5e1acc543802f0aca157c2398a6301d60cf419c844b0e06181c5d189d70bfe09da075caf515d203ac22385f715dd01ae257840f045e06542b980a906fe1b743a3875c80bf1ac435786b3150e01941a185690aca157c2ac83390662017c2b885730aea) (ReplayFast.packedGroup 6 0x1d9a5d2c6831fb63eb25cfc48108552e6613d81c4847707b41c68ae103660dbc11d8a78972b00946b649f983e227e25aec283049512f615d84bc96b70be41188344955f0dbc2598494955b2abc556834496a30edc49c4b4f8c8a15fa4ebc1ed13ad2cfe2238610966b0a04123460d8c8a1832598c23b0bcd2cbe34085050e892cb61eb839c9657135478f4b27882a0dba58ec1df03852c6e7ce869496231354782856f0ec23d744c14b0b905e1eca57fc47506e52bf63af8af79e26209a579ccef016236f2575c0131e0d2526240894895c307b41c6858c95bb10ac56dc37515b311d41b84ad387660d7a565c39d0b56171255dce13004a34ea523c391148d26761db895280ff01fc000807a86570ac432f429990d20e1c1d9899c852b0a641958294957301dc11882fb03f52ad61418f2295430edc5424a9d8182044a549c00f06b12a4600a835a950f1e943ca4a858ade2a0e3a7895394520f4c4a94a7f9e260d3253cc4150bcd29ce1d08a6f9f2210b2534c21514cf07a40e14a638bba15f20f1c1e303852986225842a92d713544b54a278506289a52dc35f088210b252cc6d10ea123b61b9837107a60dd44764a5587020dba526c38506dd291e007835c94870ecc0744a4187aa0daa518c38d06dd1f8638683268f8b1f843e24a2f871a0dc2516c38506e128ae1d9844106bd28a61db8f28944f09741234a23870e0dc250dc0ab007d285e1db839d07a60dbc1ba87b894230f4c504c38706dd27e60e481b293ef09ec0e481c4835f07740d749f58c8a183a4f7c7e10add2526141894893af00340d949d583ba07124e4c1dd038526ee0e381c303060ab61568292936b07740d949a9876e0b4e26a8f1a85a30b4416949a787a63ca24cfc25f048d1f261de8f2885a70b4c1a2420f8f923f6c34141d9841e07640e14999882a26624cec7ed06dd266611f8fb093130edc2248350834707240d149838f660e84417c475105d25d626a836f06e20f4c23a896b87423e443d9495d8392070a4abcf5d0e25255610a81c292a70dbc4a8c3750699253e1f9836e920f096c48349498896097c5234945840a071a49fc37512770f4c1b7493988921f5249ac25d120f3cd412348ed9e2a0e72475c0471e91231e32288b58f2e1efc318486b8f1e1fd2419c37506dd20be1e98372904f0edc1a847ed87a60e723f0cf5d08551f663cd87b28faf3e441cf47d59ed210aa3e6c047016205740a247c184961eee39787668f730edc1a647b389aa10ba3d6c4671fe91e9e1818fa88d831aa4360479183223e3a387c04f0e1d05fe254817e8d97003c365478583223ffa39cc6b31f29195635586548ca71aac3294159832205620abc19102ad056e0c8815a8d271a9c34946958d4e1a52347c6a70d1d1a4635386908147065405146518d561942054c195015102960ca80a48227064c089410f8326043a088c19302211a0e35486828e1b1e44386472f8e721cba37fc7390dfd1b9639c86e48da31ce436846fd8f0a1bf2371c7850dc51c8e3d987228efb1f343be47578f9a1d5a3c1c7e10f051e063f687808f471eb43dd46fb8f5a1bea3d0c7c10f4d1b3e3e086ce8f3b1f5c3d147938faa1ee23c6c7d50f4115be3ce856e8aa31e4c2a8478b8f1a15423c4c78b0aa11e1e3c485508e871e1c2a843278e860c9a3a0c741064d029e0ca80a68303063c0c044bd8d6612f20bec19d02f903de0ce80f6806b066c01a47cb80360d723e1c0171f1107e60ca81f88f7b00347a147b185662d6a3d7c297134d058e0cc8162815f0674057418b832e062a0c3c197030d17a635a85e88bcf1ad42f345e58d6a17923d5c6ad1df904560cd81148d0f1ac434346638d66198a351c6af0d45198635986608cbf1acc32f465d8d6619720c2c19703091a8635786a08d3f1abc34f469d8d5e1a7234dc6af0d351a163588684818b066c06247a985f63e7a39fc1d5064e1cfc38cc7cd0e311d1619385511f4a1d1239dc73b064d1d1e19387470e891e6602280ab00f11dd61f98372880f15bc791879d0f321e143e087750fb2101c217479f88fa134c3bdc3a10ebb3e4421742218ade3c043d5421b84360cb4110475b803a2b62229c59908a51c863f687208e071c0c0d24759804a008455c473d858e165479147338052025a38fc4930c851c5e32286308e1f13bc1d8470b8f5a1f0a2e3c6b30b8d1c262ba8be28b8f171c4a8857312891c162cd8f0e8e0715bc7e6870e8deb2fc43228bec8de3157c2ac84fb017213d2377c6b50d62019453b86691415102e35886af08160f6c5048667140d1b763e087aa8db7166434486c68db3136478b46d38b3a13641d0440b8d621abc2058a028d8f19c435cc6b90fb118ae26b847a8bc7164c20445c78d6a1acc5138a750af2253a2dec5bd0bc62ee22dec5c70b79129e25386428c2f29644d485bb14a1178e5d984811615171e23e8485162116fe1a0833d06720cc40138b468b7b2f5c23f8b1c8a972ed40128b148a9319c43de842e894f09ec791448388fa11ee3cd842e88bf2e1c1a08331067a0ce45a38fef1691115e13f8f2288a71a242e3444f8fae1ea2226c3d3074110d65f585f117ad102e533866914d110263cf856e880f18ac33843fd8d6a1acc35885ad0b562a044a9857914510f6e336866b005d0f061db8b2686fb27d42d489f686af0ecc794434386ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbe1ba85730af2059c1b880c506720d040fd867d00ca04dc29284ab01be1ad435886a50ad2157c3778009079e21944cb893d109e25f428281bf032610143c789690fea0c1c31386928ddf19f41ba816706e20dbc09b84c301be15a42b2855906820ce4198803d012202bc37a86ef0de2177c7dd82d88cfb0dd40b38371018a037c33e81c5006600b442d86f58bf217f42f986f490b70ce41a081fb026e130c2b984ab01be15a42af86ef022e1bc40978fa7079e216c432cb3b03e62a9a42dc0650a4a1ad435886a5132e206c44b897d0a0a065420682f500aa3e82378c6b10d5e1a2a377c3390d621abc19882d70d1719cc5c7467d86ea059c78083708b8f097478a4207840e2e1a062c5af03ba00340d981b5038a277406a80c482cf059c2fa85c68c173c6456745c782ce15c406f8375179a2fac1268bdd0882003c1ad83b30bee2ef45ec8f371e523d5c1b1842a82cf15cc03280df06ea15c40b38beb17e209345ee86450c4a110479b8bed1eae17c42158bd882cf04dc261857300ca1ad435886af0ce60afc2f785fd049a171c3058bcb02ce3df42e883b3134d182e32286271e462e5a2e3c9b1176d0de61ba8f7b1789059e2b4855907ee15cc03281370a4a12ac06f86b50d621a9454b8bcb17722f947a683791efa294c1d9850502ce1e3c18587f50d2516be00681dd008110d600689b4826f09341ba813707663dec1e04429979a0edc5d643c196de0a761db8b60849b165c5b741379e36037c5e683750ad2157c09b83cd17ba11041268bc90be23cdc5778bc0849b19142fa8bca826f037c5e683750ae23cdc7bd8f57178a2e841b88475026e17ec5e041379eee17bc5e440df86ea1ad42b4855f0ab2199430580650b2a16bc333867701be04dc12683cd053a28fa126cbdd0782093479b8f57088217c421a847508523c6c5e0443580ca1ad453286250bda10b421a43c18cca157c2ac829d89ea17c4126cf1b179104de35a86b30ad2157c2ac8a75148a1bc427d83cf11d60f3206fc5af0cee182c03286690cca0dd435a86b3076616b406f8a13132a04dc7bf835a826f0ce419882d90be6286206fc5af0c16019433386650abe156419c833101be045c27d82dd0ddd037e1ba860b076616bc7bd859500ca037c296813700ca26e45d0413786ea182c1d985af1ef6019406f868b175619dc1db85ed1791037e1ba83b30b5e3dec126829d0956101433d86a50f0e037c7c68136853b2a341db8a8e849b0f0459441378abe19942ac83750c1601942d786670cf619f409b84f50cee09341db85f1179109362af855909ea17c45d4413787661ad44708f7b02b20f0c1de8ba081bf16bc33d84ab0d4a10143c785790b5a0ecc33b860b00ca199c33283750d6a15942af855901be04dc27a8f7b1756189424a8a64826f16bc1d9860b00ca199c1ba86b5049a04dc7bd8bab0c4e18944f48ef914c909361d985af0c160194333866906ea1ad43778f7b1756189421b8a0481bf1f44332855f0ab2188c32882a9053a0a8c06f85f709e9037e35a833d0672171c377898f10ca27a44e880df049a216a2d7c5950c1619941ba86b50d62157c2ac833906623ea427a8a7707b61e5450a87a50b5e0ecc7bd8a6d0bf20b627eac19105e201647d04a6d8d6a1ac42ac80650d662a042b28bab0c4a12545364fa98d621acc35a860b15020dd42ca85f70be21e543d285af07663dec5d5864514332f241db8ba88c17182c2b986771432199c5c1866506720cc47d485f305b13ea6332855f0ab23ea47e6c5f109e92866332855f0ab20ce41988b830be617c416c84f5143129ee4d3836e8c5b1a24316460b96de15cc33283750d661ac42b4855f0ab23f342d58a49079a2f7430584f514f63f4e2698b768c1711042ce85f10f2a1e4c3058b829f9b16747e68a87950e16ca7e6c3b3076e3dec5b04fc98f261e52787c1ab03f52f765ee8f0e9f8b15942ac85fb1f7717d424a4b539e1a2d4a7d2c33d06623e941494fb784c6069a577cf5708592ba65778ba308962ba27d9c481160d3ea635986b114f619a45064a7d8442114a50cc6b30d5e29f41ed8a189f4b15942ac80bb09293bf677e8b7e9f3f11f42174f9d804a2c1a7cbc5990add3e5635a86af07ce17427c8c3b306993e3e1d98fce9f13111c4f74f8795b60d3a7c2c59908113dde22384289ee32b6c2144f558b363d261dc8f28935f1ac437785bb135e26827a1cfdb0f0d3cf63a4834e9e773c7c31949af8b7626ba30bc76505310a5e14b86b50d661abc30b4f3589a610ba797c4d308f526ce2dc89b28c5f1914344862f1e3f1c2c79b4f159e5e091a787c5690abe003c07849af8cd226ba5eacaef17aa112457a4aef888e11445774f018c7e3be277ecb8f0d122e1a77dc59b1e5116de2db856e88bf2e1c5bd86891fe6117a77cc5650ab20cf419882930bfe1252709c04b030d26e63338f16936319145dc4297852e1ad435986af136216e44dc4bc5978a2ec41bb8ba097d72ef45d6837717c5099e0138266947b0ddc7e74a3b8d6a28ec3588a3d0b5225e2192c1950f161e243629019014e0c940894bdf85f607fa0f3c1e70389249611b85e68467249408c88d48437086c10e823303892f7600a835c97b7177454385b097a3077c58e81c5036a0aac5dac31505252ece3b0839c962b0dd41b84b13962a2c4c1a246d18da2) (ReplayFast.packedGroup 6 0x1abc780882a81b315a42af8245079a0f3c00a805100ca00bc2d481a10d5e159444d898d05ea143c0ac87070fc61b143f381f90d06207430086030c0a018c4c58967000e10cc06e846c80db15a42af8245079e019401785a90d5e01cc47c885101f603f42508f011319019e2b4855f048a0f341e7801500a2019401785a90d5e1a9419c81170c1a058c03387a900da23e4428881d000e063c0b5816d055208bc0fc80d90c52259c17783268c1b068430685f110c6219c32285fb17d9219e03c85690abe09141e6805f16f5218e2fb81a10bf62fc2306c117005e0684357855f0ab213dc13682bf10c61834301885b16de15a42af8245079a165c03c86af12ea13541a98a5e90c72dbc1fc859700f215942ac8623092a0dcc1e9839d0ec61cac5ae8863090225aa431c1a117b217f45c9460d8abe045c2ac84f7005e06845b786af0c1a135442dcbd70bea2f62306c8e710ce0aa425786c08aff1ac435784f105aa19ca2a5c4d3073509161fc824484731ad4358823912f626442d3898e847307c435a86b11e0608e20d0c6b30d6a06842c4838d00f106c63a583d3176506860d0854b0be22e0a0d0c54b0bee2dec0628b6f0b3a0d0419c8677170e19143cb8f370f3a1e8c2bf860d0392095c0d081b1036a00240ff41a18d661ac41a0833903f62cec0d0899a909f21a45d5454b909e2dbc2ce8b7709a601e45b78f5908820e6c1d983b706be2d821cdcf050ec23cdc7ab854b0735213e0048b6f109e216c2b4855f079e2dbc2ce82530cfa0ef47ac84411fd23fd4558844b153d216e2ce8341067a0ce41988f471559213e7e98b6e90370edc5d14799808e215a1d0cf5d0742152e1e98f6106e501e677f80790a96218c198833d06720d045a3422184423eaa3a9ca0f02322392381c62d14891bd62d48a368de316a44b042398d6a1ac411c46ef92ca16ac4e9467d86820cf419c8331077a0edc555464d83e61c0a325c0090f3118b635986b1149216a44bf461789aa10b2305cfa30f11175e78f862c8b7f1cac123457b8d6a1acc35883410672292452285a903f625fa2a4c3ef0eb22d9a248c5770349102e01786b50d6226cc4d543fd84ae00440ae80b101e90fe603285a7005d0fde026809e87af1a242a44363890211ea1abc67717050a7648889030202210a14cc04907920eb2133c1fb00e9087e2b4855f06820ce40ff83cf154e0ef410f8b7e83770f645bf40df8d021d1206dc5f5170d01e603c8b6701b61d6435786b50bae08542df40db84ce06ec06f859706c615a42ac83d307f20d5c02280150abe0ce41af835b015601dc00380db02863f040b1426780f2037c7ba83d30b2e3ca41de8aa6844719dc5c740798532037c06285690abe15641fb8079079e2d9c1a0833903fe2dfc1ea8223043d01e62b4855907ee0a640dd80df018a0a745b383b3002a0d0419c83310446099c1eb8acf008a02ac788809900ee01e410c81fb03ba182c0da80d9157d099e35986b106820ce41fe85ab0b4e261c52b81fb0aea099c4a643fd8d6a1acc3588a5114a6191433b8be50bea2fa2111c3bb076a165c35a86b30d621a941a083390bba0f540328a5114a6193432585ad0c0a1a044c289cd1e0a1e5c0fd81ab0dba1d4c4a58fab1482088c185852915161d1214ec6b5053a2d9c7a28b7e853b2d9c35a86b30d622dfc2ee83d514a2294c512860306a6293a14cc363170506ee06285690abe0f342b28571072e0d8c06f8b83053a1ad435986b106820ce450e8a21143e0a64302857512e606ec4e043798e9e0d3a1b1c5f10aca157c2ac8339066217b42f785f3092216f45c784f505b2102a14cc6b50d6228742d48a20852f11f44f741bb9e1e250a06fcbb1004a2c32062c6b50d5e15a42ac80df018a17441fc90030b7e2d9a062c0df06820cc406285690ab20fdc5bf8297043a164c1ba85710d6a1acc2af81bb178a2ec42ee8bdd14a211041bc8f3706c60f3c7ab842b14d63c642198bc0837706ec1ea8b6683771ad435985dd14a1059e2cb8f0481bf0dd406f8167037509362cb839c837706ec5e6859714f506ee5e683b308522a44153416782ce3dd41e98b6f0b2e3c14514876105322d820b3c16716de06ec1ba836f07a615bc5148617174d059e06283750bba24ec0dd81671e0a1e5c36e879d1f5615ec10281c903863c342fa8b548377165c2c98bc682cf0d0419e83390662177449d8f050f2e1b743ce87bf06e23eac2bd8475040a072431881c303762d1a09bc283116903161fe80c502ce04dc06f8375049a1bbc26186b10d5e19cc2fa8339066219f478682d716aa17cc3228b528cfb15a42b2855906de19f400683fb06e23f0424a46ef979a0dbc1e98f290d970ecc434842887fb059c1ba836f0ae603142b88341067a07bc2bc86b5067207ec49e886502ce0dd42b4855f0ab219f41fd83fd128e0f3405586ca8cfb1ad4357834106620fcc10b85d2895701140ff40c58cfa0dd42b9816706e203141b781370956037c35a86af0ad2156437781c3038e1bc401e86f50156174c1fd46f586720d040fd80650a4a1ad435886a50ad2157c1e78865015e265c4ac884f12fa0234282830b03261014003878f1f4a1fd431186928de30ce41a081fb00ca149425586b50d621a942af8009001600a407588651036265c4ac884f112e065420682250a0a0c2c15482f50e89)) (q (ReplayFast.packedGroup 6 0x2acc5a181f3130101ee2b4855f079a01ac2ac8331030e062c0258b6f0d6201ec008882501ce19f4432898080f7159419e81150ad2157c1e6806b0ab20cc40c386b100f6218400686b106820cf419c8331018a2b7c06385fd0586271c573825d15e9031e19e83390bde09e2062c6b10aca157c19e83390182030c4e38a3904e615fc235407b96de002433e406d80d6156419881870316012c0d08b6f0d6215a42af806d079a2354214867d01ba215a036c06b0d6a1ac447485590662061c0c5804b00ce068403c833d0672017c036813b0272403405880b901ba239446280c715322f8c29286230bda17843d38277115901b635a86b111d2001c0368f7f11aa16ac44c406b8ab20cc40c3818b0096068435a806b05de0bcc17a807b01a6001c070806d018a3dfc44985a7112d03160d08341067217bc214889313ce2292035c5590662061c0c5804b00ce0684035807b000e01b406980e10bde18040d0807916de0394093805f002a0d545f182a7018a2322093c11703421ad42b2855f08522eb446988d10b52149428288930d061f743c084db084a039c57d846b0892233a073c34106720044412820281cb157c2ac8fcc81c31564198818b030e012c003855f0672039c00480ea81a7156419881870d621abc06c80d3025604b433940d381b21564198818b034201ec0c3804b000e01b419e833901c2180c2fd80e517aa2ea47bf801500362ac413c80d281cb2dbc1a083390022209400c867d04062ac45a081f3112503865b786b506820ce407080e50022006433e820311a616a444940e596de038407286050bfa3f42036c5690abe01b41e740e596de1ad419e833901c209e445585a711490386009801b1e8219f446740d983422e3a03dc5590662061c19e8339201a02c409380b901ba031c2f6827700f5031e5cd8bd90aca156419e8331052612545f88283090222c203dc5650abe11b45f686030c0a229a035c5590662061c0c5804b0aca0cf4035811500e7002c809406b8a1e15641988187022e062c02581a116de1ad435985690abe0d0419c806b079e01cc30186830fce1f8c0ab81590186031c1de885f10a616a44268203035606b4003858b1096037438440738ab20cc40c3818b009601ac03985690abe0f3c5b7856500f6038406c801b058619f423989c30e62217206cc5690abe0f3c02581a100f22dbc0038fc101ba0a9c06c85650abe2fb423686051385038603d85590662061c0c5804b00d601cc2b4855f079e2dbc2cb81a1067a0ce407280e1035a001c7e0900d01ba2f6413b85ed17e203b624089ee81cb068455980dd0ee503860068b6f077a156419881870316012c0d08565067a0ce40038fc1201a03745ec82770bda12545f884811475037635886af027604e4339407b8ab20cc40c3818b009601ac03985690abe0f3c287811700ce06845b78341067a0ce4101807b0d061f743f387350fc605641de80d304ae09cc12180b7000e037416a886512da0c0c16540dd96de0ef40d08b4303e606a4389874f06a2003c5d640d380f2034c06cc8690585034e5b783bd03422fb45a085fd03e63f444af407b8d6a0cf419c86010c0a09e403d89630b5a271203dc5a70b52257a039c50f0292045c0d08341067202fc412815704061f8c3f386830c0601cc076800b1f5d01ce2b4855f079e2dbc35a8ff50cfa1bd44bb406b8a1e05242ac8331030e045c03381a100a2056438087070fc61da436287e70d06180430186050312156419881870316012c03c83610d6a15a42af833d067201ac03983cd002a01d4047836f06a601ec13b80b71e3101ee37889ce80e7020435a85650abe0cf419c807d00f60054009808f08e609e44e589cf0a5a10042dc83dc80d7156419881870316012c35a85650abe0cf419c806b00e6001c00a801308e609e44e185a7139d01ce2ac8331030e062c025800300df02ac03b406b80a2020435a85650abe0cf419c806f00e6403405c806b04ee11b40fc89ce80e715a42af806d9e320f32035c5650abe0cf419c900d017209dc236881e80cf1564198802f01a6019c0c5818700d60bd406c406b8ad2157c12283cf01ba02041e68347002a0144032802f0b5206845b786b10d5e1a940708073107e01b42508193095e04ec09c80b9081e01ac0fc88e70ce605ec3648bd909921542070c6af11362afc78c40d98ad2157c12283cf01ba045c04083cd002a01440178065034201e40a4850f02b21c1c3f186c50fce07e434186010c060384037808f15fe0362070c6af0aca157c41485df08d903762b4855f048a06241e740d38ad2157c12283cd079e00540288065005e16a40d080790d5e159419e8115070e02fc5ee80d301c2039403682f50a1e056c3f187e70d0618147f8896680db3fc444d40678ad2157c12283cf00a2019401785a903421abc352806700da0374424883f10a2063c17a850f02b201bc38387e31f1a201c36287e7045e103c0fc868302ee05e4193864f0f0d037600e80dc8943226c037880e82f7143c28488cd06a6237206ec06d00ce15a42af8245079e0144032802f0b521abc06e88f9111601bc17a850f103205640fc86c50e0d037625782a9032615a42af8245079e0144032802f16de165c35280fb01fa128406c806f01ba08bc20781f90dae1b147d1817b1e7619420bdc6810cfe1d040bd878a81bb) (ReplayFast.packedGroup 6 0x16f45b3842f1eae3cdc2c98b7f1eea0fbc3ac40dd805e17ec5bb8065170e01ec5bf85930ade3d747d9842e818f17f401740658bea00be02f802f1f2a15247ba402f96fe2e3c2ca84090ade1afc7ae812b018e00bc03286b30d6217742d480dd0882188412b85f30bda2e3c35a86b308be2dec59d81a30b1503760638065005e16a42ee8339066204ac2f982d90bda04b45c786af0682117c0fd842d12e2130c06e412b9706031c111802e818f2e3c2ca879b025a3bf42fc85ed171e031c33b8b970cce19a42ca86b30d5e10bc23a84a6818f031c23a812f171e0f6c096859508f5031e77e85f9025e17b45c18b8f07b62dfc09685950d6a1acc35886af06820cf419c83310c8609ec0638b7b0bba2a04204856f0e5e3d745a482470c0e10b2063cefd0d5e1acc32185f906620cf414786b30d6a162c77e86af0c8617b42fc812f17062e3c1ed8b7f06720cc416c812d0b2a017c3588341067a3fcc0df81fb04ea031c4d783a312b604ac2dd8f5b150104be5bf833906623bf42fc82d9025a109402f86b50d661ac41a08a150b7616e42ee89a313fa086410e83e9025e18fc0df8a070b160e9a097c6b30d5e15942ac871e825b04b45bb85f71df904b65bb85f1005e0d5c5c7412b8d6a1ac437789c681fb1d4c49940e782362312072c9a3134a199c4d040dd8d5e0f6c334899281b3165479240c78f5e102a062c8d7069d01ee7ca805e80f315f44fc85b080cf112c7ac405f960e017c03386b30d6201ec03c8fc514e1019e03d807900ce017c35a86b30b4e3f14535408f8a620c347dc407b80f6019a03cc067034201e4365808f090217ec5bb408f80ce0ecc0d08079011e11e442d85f7109d023e0d08475018a01e41b9806707f214a45b783bb077a0ed402f86b30d621a942b485590f1e1e2c3fa86c50d1e1a4c2da8321061a0c2c1fd8081014a023c2d389b7012220c2047c6b50d6624dc047882c818b2a642fa8a9680cf019c5b78597018a0e743b0816716dd03162b4855f079a284403c406780f221a45b0806700be1ad43598a450c5a0d0419c80d903fe004c03c85650ab2031c1b880c50bea177c24a40c7848a1ad43598a4506ea2dbc2cb834d0e961d3c3b085b7073a0f4c7ba8b7e80cf06845c7805f00ce15a42af80c7079a01e42b2855901ca0dc45ee80dd08663eea072c0790ad2157c36180c681bb23ac06240c780be15ea033c6b50d6615a42af834106720f3c101870280bf031c007805f0bf2019a035c4470fa9019e02f85f307822dbc2cb86b50d66081c5b08b7b0ade16243a7895080bf031c03381a10ad215942af8559067a0cc402f806b01ca0f342f685ef092a0a4c5f8842901b9039603c85650ab20d547ef837080d7031c03580c700be17d400081a116de1ad435885690aca157c2ac833d06722fb45ec84f5001e0f342348bad0852111c51c8a37146a18142d484d5138625dc59b80e704ed01ae0078331067a0a4c02f80c700d6019c5b785970ad2157c1e680e5076e19f45d5881b175200443128ae913dd03962af856508d2156424a80dd17ae3d3c48f8a33020e277a06ec6250c4e278202fcb6f0b2e068403c86b50d6617dc2fd85f117e22fb4322856f17c61d3c2c4805f06ea2eb4214834c81b7097c78a40c781b6036400385fb00ce031c06e80d901ca062405b80fc824f1e5c3ce8a6281fb159419e811516de165c2ac833116ee2b942fa849505262e1c31286271162215406189ee81cb036435886af0abe156419c833109ee19cc12a82d681c32344490811913e5037606c8341067207fc06380db0ad2157c1e7800700d6068419e85fb01ba02dc058812701c221942f78277036d03862b2833d022a1ac42af85590672224c4c088f5109a0aa425780fd12f2125431186c10c02180c302846d04ee258206ec341067207fc2b4855f079e2dbc2ac84f701ca08e206dc0c700d6038406c80dd009604b42618141057e0b545b7859706820cf419c8331024e04ac7ba83d3073a1d8c39580db16ba2d22096c06b018e038406c80dd06820ce40ff85690abe0f3c5b78597047213c4093839f0ec63d5c2fa8b770bde10b4217844109020d7c7a7412b8ad215641fd8ac516de06ec10f40dd86820ce40ff85690abe0f3c35886af01ba19cc261812b024e1ad4358812d06fa1ad435882330b52248c08c88d2825b25b4449811911e904ae5b782511e55037619c833101b9049e2b4855f079e01e45b788690cf903965bb84d5164903860d08047008a03143ad40d390de23dc08e88f2818b1ac4357855f0ab20ce419885fd0bf60312063c55f0ab2036406380e1026a034a070c6b10d5e0ce41988673026603762fe82d6818f036435886af01ba19cc09780c681bb157c2ac8339000e04c40b180b509ed034e2fd84f6818f157c19c81630d621abc2ac8331000e02d405980c589ee0b5c339407b83421b2c03c406b83421ac435785590662061c035812b025a1a2a035c5590662061c0c5804b00d6036406e8f7880db02ac01e406b80da01ac2ac8331030e062c02581a10d6215a42b2855f067a0f3403d8007016202e406e811515f611ac2148861018628e203dc5690abe0f3403585590662061c0c5804b16de165c0d086b10aca0cf403d8429175a031408a8afb10c2030c1a8874b001200343d08ab3168607cc2d940c583421ac4008882501ce))) (q (q (ReplayFast.packedGroup 6 0xc940e9849d0582046c405840f080623042e488b8893b0a1425782a90ac20cdc332868501ce1aa426884c7033a06340cc856b067e03f43c785710fa23ec432886790e8a0c8c08d880b045e2302191c19d032e204c117891483a7158419b86650d0a039c142855b065e1a8434f86230646074a192c1970332245c08d88c281cf065c0cc80e6864706740cc82c102360c24405889f081e172c46042c1833a065c409840f080624542e4890c850b065c0cc819b1072046c42141d3863e0c8c26884c7031a12bc3c787d103a50396332855b065e028c34f86230ac20cdc342819d032e06342b5833f033603947d8849d0582244c4118a0f10b2283450586a905ea0aa4257822f050a1b2437b874702e205b4162c1f90296043a160c19d032e063416082c5043a04644988933102e0c94497449d833a06340cc819b117e2394471880d107a238416082c5064b1aa415484af045e1d1c142c7d303a719dc32840e58cca156c19780a30d3e188c3508561066e1a140cb81990ae2039416382c1058a0c940e988e3023224c20e9c21d0c4606740c681990d560aa425786530f8e1f3c3e981d313da1d1c24e80fd09820464297852b02de203446c88df050a08942e78641113913062da819d032e205c1b08225125e172c47e449d8b6a06740cb84970232205c1b08403125e172449444978b6a06740cc880d06c2100c47085c911b10c962b083370cca1a140cb819905b619ec47242db8232143c499421d832e06640cd8845023220f207ec6ab055212bc305865281cb16d40ce8197031a06640cd89131046283c45f8859141a1aa428782a9095e194c3e787d113da0d8450585c913f614bc201878e8147158419b86650d0a06740cb818d033215ac19f819b04da1a9c07e84971226208c50788bf10b214c4287821d093a08a4117822b044a0b6c505894101ca2cc47d885830b0a173450689f113f612bc20680850f160c94362814b014512760cc88bf0ac20cdc3328685141e143c17a8197122614c4186819b10b2067441186a7031a15ac19f849d0e8e1fdc3e986970c4613045058fb10ae21324506858113e2103425687448993158419b86650d0a283c0cd8859095e19dc32a44c1831a1d1c3db819b10b2067441185670676103c1b087450ae212bc3308a0c893b065c4898531061a066c42c819d10461a9c2b3833b031a0a9414d82a9054225044ec8a0d137e129c505840f0982198415b86230c76280434b8a03093a21aa260c5710b0e04a44f887b5095a1e3a253c56b067e160c7d8421d8ac20cdc3328685032e066413680fd092e22fc50782f5122614c4186819d10461a9c2b5833f0b6a179c50585bb045e103c10e80e489371e2c36280a6843b066c42c819d1046065c489818d067e0cbc10c821d0102126c4ec81bf12820a94250c0a70d8a1d0224dc0fb05361f840c040fd832e0664336866901f9125e0cb81990cce039e073891888e70cdc19f81fa81af035c08a446d816a000c235c1e9038a01042c782af0261099e19f83370332067413342df86de0dcc1ba8475067103460c98191069e0b7c06844698bde1a7a22fc53b030d0ade15b861d0cc510ce1b8841306e510a62d1861088430cd426b8f9a882f110407a440b8e9a3d5c200c44908590fee2c9879487b706740cc83370ad6158419f83cd00fe0f6c0fd43f983e606921edc19d0332004c03b43d789020ed21e7c6990ba10f1e15f82488783164c5ed4331888e0cc47bb43bb89023d4a1dac59907ad0e9e0ce819707470fa404c439d8cee2a1a1c1d01920290df617a868286f30de439642d583ca0b540214091882e0242155c2b30556071219ac4d7085d0b3e03d82cf052503ae28b80ea840300ec020842102f907f60fe833504010dae020803b096610840634361845e103c0944357855212bc0888a95014d0d5624d8555092d0d16041830903010d061548650867b135c21641f583ea07dc03d433988560cc67b3834e865301141088097062e071a122c04d07d20eb211bc5eb164e3ec20bdc23702f609141b742f988fe10aa16fc6e50ea1076600681dd086a27240ec81b504260b7c01742f383ba003458e82e1836a10d40e28315055600ba16fc00d05aa00ec07b85ae85ab0abc0e24091846a024405742d18aa60f42165c12d0ce50b0e2e885d9054f08dc7d842a386de0dcc06ec53301b90a3e1dc834c84eb134c53942739e861a0a12ac4d30859094628f80ea83d700340f581b4848b107c2f44239801a077410f4233842a071a111c519018d087e0d982f9036906be00681ae840f0ddc1a740dd896603720ddc3c70706031a0d6c53f0a8217620d1c451069d06860ce819b001a077401d417b882a173411b85e882f314ec0c241778ba617644cc81c282cf13b41d74163876e0e720adc04501560024325807705f6058a0acc4b50cc1055e2a3854d0a9e19a41818ba482ab0aec39c41398546181432841338a7204ca09ac09d013614ec18b8e1282670c64320869e8263130408a412f8d0a04b62f78686805f00bc5ad412b805e0b4206ec02f02a9031e017856c80f700bc1a2406585be0ca4170405f88fa0daa017c0c700be00bc35886af06820cf419c833100ca2e1c5a480dd098619cc15f82d7009e0ec47ce8b6700f60fa45bf821d0b263c8c7a5827b038e2d1a06ec02f00be17ec5bb806501ba) (ReplayFast.packedGroup 6 0x129c10e840f14150a460cb891303320c34182826d07ba2762132c19901c222fc0cb8913066e158417682f5137e11a43a9421d833621640cc88bf033a208c0cb89130ace06341938fad200e3f6c10489f102aa0464500850b0952030c3a2816f021d08268038629095a0d0208cc6010c321d4c287868281df0674411822b045e25042538a0a81c3028c0ce8197031a066410e80e102320ba440b80ef0a8615342a384a9094612b4257892b125a24744988209045209b413282910e8e08ac11788f1070624ba148c567032e0a9415088f1120218740aa42658ace0cec0cb87f70fd21a4c311865f0c02186424e42298ace156c19d832f0c6e041a104c19703320bf4181890507ba09b2077c19701c204640ce881705d20874051833b031a066419b80ef11e208ac152822904da099449786ad081e082417e890507ba24c42ba82911f2602a405f80c10dae24047d187190caa03cc300819f04f10a46152822b032e066419b833f00a2014c0a580d30226080c379819f0e3603ca104c2a504560c9c1048629053909960ce8197102e06342b5833f0bce172424b8929013a23f4201826505fe2a242504229843a0a940ce81970232205c11582e9031a15ac19f86a7060608243a3832702961fdc31480a90a8a103c34a892f0b6a179a077c19701c204640ce8817043a028c0c68199066e15841148291063e0a6c15482a1120a24c448084a7125e103c1ee826d01de188c31d892d0a521a4c3fa878f05b611a630d868681df065c0cc811907ba09b40ce8817081e0ba42b3833b031a03bc330832b05b624cc33985710c022fbc34187e50fce27b43c7868d06c10f762b3855b065e18e4234832a8523038408c8197014606641ee82ff05fa0c0c47e890504da06fc26384c90ab60cec197869f0bfa0a42264c6991715131e19f832f0431130619b8561025d125e2b5833f0b96179a1eec0e1023208a40ce8197102e028c0c68199066e15ac2b0833f07ba089411788fd125e179c1c185b50b9a172c48e892904da0b2c206852d0d0a1a5416d886a87bb038408c8229033a065c40b82e9043a028c2b3818d0e8e405419387e9203218a41a0891d092e24041ee893102aa180430d82db093b1a0c49943dd81c204640cb8497120208740ce8817031a08a4174901520320c9c3148341123a0e0c49787470fd20cdc2b083dd0d0e187c243892a892f0634070811904520ba480a9019153a0872243c0c302250f7607082e90232028c0cb8199066e0cfc16d89330d0618142d489011e1e034a1c1c56b067e16147d84341881a0c06089829d829602a2114c1970d5a1aac49784a7126108261158383022503862b083370332038409788e481cb156c19785ed08d103860cb819911060c040ce880d043a15ac33a82eb01ca238c15484af053a19cc0708571041208a4112822f112a228447085cb1661082633a8673095e0aa43548199033a20340cb88830ab6063419787470e761f4c3b587b70e42194c31186a30b6a125c7c588e10b92172c46c88a10a5e02141ee80270411038633a82a9095e0a7433986a903320674406855b031a15ac19f832f1f622384117840f0e8e0c9c3e98629200e03843298f8b0c4616d435140e18cea19cc0cc833f0ad63ec4470857311961fa43e9819d101a103c25782a90d52065c44180a3031a169c2cf80e106821a0c2a886030c0a05cc0b7840903f2043c3728f3e868312bc2b3855b033215ac2b0832f0cfe14241a088db0c460d4c35183cd07a20e5c02483e707610a763548199033a20340cb88830146156c0c6856b067e0cbc14e869f04da14c424385711f62238411785dd1635121e0cb8199110614c4354819d101a063424388e1045e103c3a387450fa619fc32a4487832e066444185310d520674406818d0ad60cfc2f385b50d2a1fc43fa87f71f461d1c32a82250cfe22843c785cd0806236214ec6a90332067440680a3032e06342b58623053a15c432987c70fa61fac3a38229044a08bc44a88a111c22cc42e585b50d2209b214ec62301461aa40cc819d101a06342b5833f1f622f84470822f0aea16a43a3888f112a1f4c32881390c0222a42fc87b081cb0bac3548675032e06644418301033a203410e80a30ace0cec0c6856b067e0394339826d053a3ec4330866317c2238431186010bba08bc34887ef0fee3f6c3a3868305421424454861d11b50a760cc8197053a23842d385a901c22254160c19d0ad615840cd82c10b0e0e447c0803a8583067419b833f0336010c01e81ed13c90a760ce819b03a7129c2c0804281cb159c2ad833b065e0394083c69f0bde197a072c1970332220c10e8639116603ec58240a38ab60664197866501461a7c07286390c6e074c14e821d0582046446f88b3020e2c12160c197120a24b40808b04853b065c0cd8561066e1994342819d031a06642b5833f1226208c50788bf10b2280c4ec86a90a1e0bd408384a30a560a6c18286771632195c7d88a0b045e103c3a241d38cca156c197869f0c461a842b083370d0a065c0c6819b098e135c26881d3050a039c354849d02360b0414e891109461e243be8486893b065c0cc8877115e22f407d829b0946121c3bf86f70221074e0cb8199093903960518561066e19943428197033203940e9849d823e0474335888883a719942ad832f0d3e188c350819d0332)) (q (ReplayFast.packedGroup 6 0x41c486810f1f62125c2b884c111f619540738225010e180c1a080a5121e0384484410f832e020c072808f050a021419284af033221dc283818d018603f62a882a9033a03f4409410781ca023c1428085064a12bc0cb8199010621dc283818d01861544154819d1026030407ec32301df1bdc36483008187023c0428325032e020c2ad832f0a42133c2918911121a030448a80c301de03f407d863d0d3d03ee34c80fa81fb065c1b683e7121215cc5e140fb8ace156c24c40ef8ab60cbc06f40c38106065c0478523121a030429089110ab60cbc06180df8c7a1a8a061c57101060c8c0cb8915011e0a140428325095e0aa40cc88770a0e067440980a30b6a13041b080e70f6a0bd4314810f0c0618142d385a9121e23fc48580c301a503062b5833f0b92179a042c0e5032e020c047819901be030404285210a4a2444114826c81cb065c0418199066e158435386a904da246407286868183065c041819910ee023c1428567067612a425184ad121e2444484822904da027419180e101de198433182b70c76186447f890301ce0bbc06082a1060e1e42077c09d0646065c48a80df033a204c19f832f0ae2161c47782a501521b5c31487190f6a075409481b90b6a16ec10c88fa81c3065c0ce8813033221dc2b5856100a201543ef890a813b15ac19f809c81bf065c0ce88130ad60cfc207840d122a242404ec5811f61021604781970332020c43b8507033a204c142818d0ad60cfc3c787870aa21f9c38e8f8d0d921bdc04289151f62129c2c088ef121208ac1528340810b023c0cb8199010621dc283819d10260a14051856706760cdc2b585610bb608bc04286010d0e198c07385710b4e16a448580d3013a243c06188ff05421b541a080510fbe2422061c197033a204c06180510151030e19b856b0ac20cfc10183d103560d4c2c6409d832e066443b8337067e030c304878511fe0144101819f035623bc15281d6810b065c0cc8877066e15841be89190d0e186430d890f11fe0a842434083866e1584041808505961a12042c09d033a0664047811b10160214460840f045e065c041826d0d4e038429382850146063407386730a0a2f9c2d485a70bba224445b8be105820c9415484af0e8a1e3c34087d10ca902760ce8199011e046c40580851182103c1178197010609b435380e10a4e0a1405185670676063419b85610b6a1a543f987f513da04a42b880a10d0a039c282878f095e0c9404e866281430cdc2b082ca813b18043f78fdb0fea06340cc85050d061e3c17784a91146187445d4085832e0664041826d0d4e03840ce808f0236149c14280a30ad60cfc0cd85e71f6216d42b884c10d2a039c3f887f50fee14147d1808503a60c92042c19d0332202c0c682a9095e19543c7868108061d1c45c82250b9a227a041c0e1033a0664047811b1016149c05185670676065c0c6856b067e021446085e7092e1724260889f1172027409680e7044a020c2018ad70d521a642f78ad50cbe2b4419286470c92037a042c199011e046c14280a30ace156c19d832f010a0284077832507ba22bc07d8b1f0d32041a077c19d0332046c405889f081e1ab42938285031a12bc09687431ff603e41a240a1811e046c070855b065e0282042c0e1011e046c2ad832f010a0286351862301420c94096808f050a12bc154819d0332046c405840f045e1ab40708527031a0cdc2b0833f01fa1d143c785750fa2223432886010d0e039c7de82ef1e1e228a050c55b065e1a8c0ce81990236202c207822f0d5a149c142833b031a0cdc2b0833f07ba08a445788bd01f60a6c2518b170bba2c4c32b868716322cbc0734085833a066408d880b081e1ab42938285031a173c45c8085025a03bc19283dd045222bc45e80fb09460282077c4af01dd04b60cc83370ac2141428088c511760466309868681df06740cc880b081e08bc356818d093503860ce8199011e046c4058285032e0c84186817102da0c24182826d113e22bc24b83dd11820c942078356811f065c0cc80e1122603bc505808f061a0c2413684971341023e0cc80e1117e065c489856b067e03bc50585e709821d4c17a850f0b6a066c42c808f141a12bc1548119033a208c051818d025a09b429886950fea1fdc3c78747080608944fd85cd134104b62b5833f0bce067441181971226063424b85c9134227ec112852f08061d12087c20f0ca903be0cd80e110b2023c50684af055204640cc88bf033a208c0cb8913031a08bc207810f01de05340a88f92821f066c42c819d1046065c489817102da0d5a077c0ef081e08bc3a28327029e054c314900703f205ac08740ef845e05d40b9816f064e18a480382c4811f0464070819b10b2066445f819d1046065c48980a30ace0cec0c683370ac2099407782a505360a844a089d9137e129c1ee8a0b04da103c298812d0d0e197c0aa87530c4627c428784ad011d04b60cd8859033222fc0cb8913031a180430e861b14021d4c28584a904e5046607081971226028c0cc83370ac21aa454d812d0ea503be070829104ca03bc0cd8859033222fc0ce8823032e244c05185670676063419b8561067e0c9c7d690150c52401c1048fdb0e3227c410e894102fe280408c86870cc61d4c2b8858103ae282c0cf840f0b5202a44b7805104050876070829104ca03bc0ce88230146) (ReplayFast.packedGroup 6 0xab40e1414d829a0542182c30f06090c463228136861b1afc102895d034d0c2e1418f14860f0de412443058622071a181c2470603040406642f583ca0712179c1e90389062e18d818a85df164c2b742ed89120e241b842eb834e0ba62df871085cb0c7435042bb8d7e1cbc15d42db88ea28ba167c025187d0b2e0128c34858b3ccc7898793034e0d3c2bc860e858313541cf42bd8e261cb415dc2bb034d030612e842b01821db47998f13035216b41a842bb83922e6412342b789aa10b457b876c8553165c3a48988854b07a402042a38576198a150c25b03f10a7614e8c6a845708ac1b8429d80463102148c5110a320eba0aac15518c90a161f3837284f3097459a427386ea0cc2136c2a3076109960118c3684431d44110422f804630d2115c47513dd08a62cb89a8844b313c0118c3084432c541a7421d88e21574237420f94de0e7a104c25d034d080e2cb83b71fd507e613f8f1483a707640e981ef86a21d443a686bf0f4610a40d441d38b4a16840d481d30c21076679b84091fd61e8c35f86110b5a06a20ebc5a50b4206a459f81d38f461c420ddc5950b2e327a0d5c4d30b3a3d620bfc595192905d61f38a3082e719642c84163804e058a0b8c2c709ae3d4a0b7c3cb018d05b612e815682c700946194157858e135c7af4155804630ea0a9c023187d03761f3836f06e60eb406e83b082a3309c2288ca0829f1654641414d888e112461541419eb23fac09cc4c307660eba099c4d70b2a3d62098c597159504be2c98220825b16642eb4129861e0b3a093c593024d04762868fd48233165c514410f83420762083c3810375034e20880d281fb165c0b1406d801201b206bc4bb01ad03ee00c846706b903ce02683a281df0abc08a40e7862e117a072c04d074d03860d082f281bf0af409840d388260d6a061c4ff0aa613f2060c25d0d7a10aa054c7950f261842053c59914f902961f783b081471a243194083832e06640a080831645028632b8588813b195c2c5408f8eba0e7a043c4d31e3502162ca839c8107159c19d819d032e06340cc83370ac2066c051808f0106047c08e88351012021444286ad045e103c043809d0b6a029413680a106061a1434a88890fde1fcc3f5850505d63f6c4f687430d0604a425786010ae2198c44340a5813a16d40438199011e020c08f819d032e04744048085110a103c356818d066e158405280a706c21ed4060878e814f023c041811f023a029404e8087033206740cb8809010a2214207822f0d5a066c41a80a30ace0cec0c683370ac20cfc2b880a70c461a6434288890a0a0bac2d487870f121e3c0698fdb1f461a0c3008663110e0aa42ba8139064e21b443982fd03561ec443a828b03dd029e2b880a5033206740cb8809081e08bc356819b106a159c19d83370ac2198444382a90ae621e405480a7018314142808889023221fa053c0a5033206740cb8809081e08bc356818d0f161b1400e80a6815306640ce81971012066c41a818d0ad6158408886f320321b143c480a90a061404028887b0fbe21fa04ec0870332023c041811f033a065c08e8809010a2214207822f0d5a066c41a80a30ace0cec19b8561013a1a1c444850505d6030413683030186128c2578881110e18d432f40c3832e066c0cc88350ace06343a187450fd60a6c154869310ea221c311832a8183156c19786a30bea1a82052c199032e066c41a84a3095e22041148886813b021c0cc808f0106047c0ce8197023a20240428885081e08bc356819b106a028c0c68601013a222428282eb0d061f9c3c784a9094612bc43f8881110e1874114887304da0a840ab409d8ac20cdc2f78684810f023c041811f0332065c08e855b065e1484292888104da037c0cc808f0106047408f8197066e158404382eb05ca222443986150d0d021e041808f023e04740cb81990a4a09b4291887d0b9e21c417f85b5033620d429088810452221c154819d10120214442840f045e028c0c68f8b0ae621e41b680fb02662eec0e3802716ad02160478083023a047c0cb81990ad60cfc2f380850a4a148c13685c910f902160478083023e04740438085032e06642b5833f1f62130444482eb0a0a1aa42b8819d0336028c0c6878f0aa21e243f3871d0dee1d5c341809d10f20dfc1a380a5110e129c02140a58c02065c0cd8199106a159c2b082a90c06044c410887e813b18040438197033215ac19f8fb1098222242b8819d1012066c41a833b066e02741c1888710da0aa4302822b01e621cc089819f017e09e2043c1970336066441a84ad095e21e404e8886810b020c0cb808f023e04740cc856b067e179c260888905d61aa42da819d1012066c41a80a3031a1514201840d10fa21e406085cd013a09b44388887060608941548b1a8107023c051819d032e06340cc83370ad6158419f8285010621dc40980e5010a0c9415480870a8a103c2018915121a179c06085cd025e16d413688fb01ce0c2c11282f51635021e0478285010a0c9425782a901ca065c0cc808310ee141c0ce8813014606342b5833f010e09b4292878f0aa21fd405285e70b6a1a5419080ee814b023c1428085064a12bc0c681970332020c43b850701ca021c136852501f9021e072808f050a021419284af032e066404188770a0e063406185510dee1b243c787d105520674409856b067e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c163899f0be23aca357c5931ac20b1c39e86891e7209ec2e189451a811ab62fb80b91ba617ec2c985f71d6a0b1c79385f11d611aa61638e088d4f0edc1a6893f02311a9616386da8d4326746ff450d8a1a33f234bc0bf022e23b424680bc8c5b02dc69144998932347c059862c8d2b165c11546939a4a02dc6b346918b9e356a347c5970cb30edc32c468d9ada02ec6ca468b9ace02ec6c34687995a02c468c46298b2e18a2342cd2b01723652341c5970c1f0edc3074681803e350233fc475066919f612180bc8c0f356c6ae84470c0d0e0e1e181f3070519ee00f8c408cf33d9c1a646078b26181a339c005169a037472b466b88920d02334c451133e3dcc413466786e60f4c08c4329817202d40ee83290389198e3238e9c8bd707c42f5464b800a00743254661927e298a32cca830c8d03f657e80fc8717114467e4329800602ac1948659037e00fc01d838b01dd196605580051e22025c1f881868ca7165c2bd45798b2e15e21dfc3b715050dee1bd83bf06990f8e1f883e3018d123e24783f106e519462cb8aa08c9731e41368e8e8a9f096c2a74353876e1d3c3b283530699192612d85930a9d174e6d180b1199d154e29d8098898f370c0588cf4858b317c1f98e308213111c12e82c50e4e1db408443dd89aa0f72084c42b0212091a1eec59b0c910cb608282fb898e092a0fdc5d30579056e001800507ba192c0ad80ab0aa601dc04b82fb030e0cb40fd464f8b360f6478b46498c8e3d745858f168c8f166c2b7464189e60eba07fc25f019a03fc123463f804638920a5c1f302950e7663a83ef073918ee2c98487016e373a31cce610a5b02dc6e3414b8786052c296835086973dc41a546378b2e33ea31ac00504d918b667a80b7199118a61db81b08c4b02dc0598cc88c2f001413686168c3f008c6d8461d803a322a30dc59319fd18660118ce28c2f00746384615804638e2309c44705b61f5209ac77507e608541198955026a00dc1b7461199f202c46e341b1904e06c416f460f858225d43af837514fd16862d08f36860724e41a887510dca1cbc181460d89020a0c3e287168c17008c727460787f627bc7898f868c0b007463b460382d63e6c2164601803a31d22f3c26d0bcd17ae4ea81af0bd309ec12b8f1484db039413645e7803a31fa2f0cd01016237422efc005034203722edc0231cb9175e0118e468b930fcc2e443418eee1d441a045d388920d1208ec907175e04722e7c5930457112411585708b9700143a78f5d02730d4409c842c8b93007462b45bf804638aa115c3750455039e0028775042a08cc1f980e7013d16f600e8c668b77072409345b9804638a22dbc2c71d1916be2c983c303e62f6a2d6c01d1931099e001800507ce03741d685610ad6099c1e845ab9b5202c466b45a98506028a136c24507d209b22aac5970aa9168e69d80bb1a6914be29780bb0b45169e225842c8aab0edc2aa45a59bae02e476245278a4e02e405d8d1e8b4714bc05a8cb28b3f34ec05c8d188b13165c2b4454f88123c5435f854e8a5314a46ab45859a9202d465744bf897e10222c1ccb1016234722c0ccaf0162346a2bfcee10172379a2bec57d016a02c46dc457d99d202e4663457b8b263a4a2bcc5931c9d15d667d80b11b91081e78982068ae3112479e456d9dbe02e46f245458a8a02e40588d128ab3364c05c8d28819306440c980c88a4b156405a85248ad313542b78f171eba0da61b487b28acb32b405a8d3a8abf336405a8e208ab332ac08b80b90a49155626a87d70aa3111c30b454f93ee12ba2a6ccd7016a38722a4c0231c95151e0118ce68a8b332c05a8dea8a87111c1014541804a3552298c597076e28f2297cd69016632e2296ca5900b914a605a8cb08a4f349c05b8d688a4b32e40588d268a2714fc0c3450f848e09fc716450d8162372a285c0250a13353c283c0b71a39141636f87268a030f0c7f541d989ae0b1c2ca86b903b1132622484c883ab1eac0ea89e30f6d13fe1e1834289fb097412d8d0089e3045c05e4207888e081a26dc1f3180113460108c2e899f009468e44c9888e3402263c1250dfa1cb2260c0251ad10c1e228825f060d12fe35f84ae83a711440e944bb89e60ec2257c25b034d12b60128d4e895300946b044a78b2a3752251c021059512862ca856e893b348405b8d62857b096c15e449b8b2639e224cc0b1016e32ca210c2c70841125e14589d4892307744aa44878b2639a20ebc44704ba075a060c44701810e0e2b78f050f2a1d3c3d08f3307060d32238c1e50385036616380d888df0b1c2ca840688d3112412d892688bf096c78a4429858e1654798440f8e5e1f6a206c9571f6d100e2cb840887bb02ac00180051572192a1abc35700750f2e0128d56878b009465c43a7846a01ea1d1c4d70b323d621cec5931d0d0e0e24885b0870300946a8437f816632c21bec5931ab5098e22384491a19074e13181d286f3009465e436d8636061a1b0c0251a65058e14381c682ab058c0aa4357822a12fc01f4353927e03f21a2c74f1eba0d0656e834e864f326c2238c96864b0ec41d685330a2613e2191c003071a010203ac199033a01d20f7c2ab00f5048e0a48122815319dc2ca80a883b319dc33741d783b2075c0f743219ea210aa18fc72f0212092a187c38d12e90ab62cb8c7682df0f140b74151838e) (ReplayFast.packedGroup 6 0x17342c640df871a07a40e1858d007e108c492409d813a10da06ac1ed071a035406f832283eb13641cf40d583da018406a8322813b09dc0938003000a027421d846b0a8a07d458780dc83eb049c13b809d08d60aac0018347060e07d42cb843c83eb000c00285590b3e07d46a44307860e38722a2cef11c462f4c1708e5688d710ec13b812708d61bc42a281750b7511ae21d809d04ee049c2a6846b04861a342a38d928a9b1a142ac8547803e170461f446b84ee1bd421ec2771542187475f443b813a09dc0938d3b0b6a000c11d8d928557090c2d18d93087a352204ec277024e0aac21d846b0a8a008c04e843d0ce5027605f8003000a027406e80e5003a2b2204ec09d1cad15160028ef1179e0372235c02308d6000c002834703ea395c00e85c118d111ae0018023067510f600181df038a093c0da443b824e09dc15585b50006008c11d833b979e07bc72a43079dbe2efc1708e4a855709dc0938e21017e000c0118df1071a11aa06fc0df0b1d09de18385290876149c18380bb017202d4093800304ee33142a2809d0af909de001843b0a4e10f4183823b055502760ef82e1038a06d40d9821f065e15ac19d82771662027414942ab8bf602ec05a8cd319be11b41558cce887b0c1c093855f016a000c578802319d607be11c89c903ba10d40e281b504620c540f7443b860e02d4093843d197610ec517443d887a0c1c05a86370172049c0018005068e15342b6858503ea17a42a34585803a008c60f80e7199d15b6001823b19b5153668a801d004630a40738cea887b16d418380b50176049c001843d19a608ec683443d860e02d431b8aa1087a0c1c05a80030a9a2bb41708546887b0c1c05a8637024e000c2af80230d6a33aa183c127060e16542c985970bf610ec1b9843d0a4e1b2221ec43b0bf628bc7734307860e10f4293c3e708760dca21ec127087a000c752823b1c050ca600e8c7c860f000c09380bb017200141a383070652149c6d385a503ea187a194c307017234740018307017200141a383290ada16b40fa85df0b0a0a0c01186690be236f22c2c0b90006008c2c245df8172008c6db45ad860e02e46d2456d8006049c18380b9000a0d1c6d5802303fe36ea194c127091a28bc35e856c860f16b418385e90d150c1e2d683070bd20ca22d6c6c50b5a0c1c2ef85e988761af22efc00300460d1c00281f51c5517061f98a308b77000c11d45ad887a02ec05c8127000600141a385ad060e16ec14185fb00ca008c0ff80bb052a393472d86bd09b20b1c21c89d88b7702e477a801d0046328c0738e588b5b02ec246869706e63b941f985ac8b0b2ccc1708dbe8a4b0fa4518443d887a1492170cb1d03be0b82292c127060e2a8429241f583be07d2292c5b5000608ec748446d84fe1cf2183c7951e261a82155c38d08d9049e093859305561b5415586f5024d0aae09385930b2a0c1c05a86370bf6001457c80dd1a2d049e1838127055617a42924565816633f2292ce2d086f008c29442ab9c02049e18382ab0aca049c2ef8437016a33fa21bc6b90b75049e29280b5000a049c37b83e7076210dc1b94127816a02ec2fd86d70bee049c2c28cb30d663302093c0bb1e0a1b742ee85f7016a17ec36b86190392049c1ba836f07a61704344802319e1186600181b504ae036430c4565817602e405a856519a633142fd8cdf058e17dc55a8cdc85570c1c33e86af0176000c2fb81dd036a07140e182ab17691abe05a86af076e1c04292c5250afb008c2be47019e3613642fd86d68def32f40118cec8daf33cc0118cc28d5f151c65b467d860e02d46684307860e19f436b86ae8dab3a7400286d48de3001459e80dd1c451abe35783071c0217a60ee8003036a06cc0e281c30bd20aac12783150de11abe3ca8f130cfa0c1c37b8d49003a1abc63446f782a61e5478986ae8cfb0c1c33e86f58b2e3a3a1edc3f3042a17520ffc1dd03eb06d40d9821f038a070c155823103fe0c541ed81f48de7372c05b8e648de32e4401746ef8046149a36bc0050d961b565b980dc8d97164c74e46b198f200746ab46af87d20dbc1ba834d076609120a9c01f02a51a9e0118d868a93045c5508d87003a325c07385488cfb0c1c3ca8f130d4e3a3a30ec117017e19f22e1c0231c610c1e18385c30d5e02ec21d837307ce0fa430e868c8d5f0c1c05d86af0b2a165c2fd8ec28d5f0c1c05d87951e261a9c35886ae860f0c1c2fd85c3087a165421d837307ce1b261f486679b3a0074652443d800a10ec21e8371075e0dd47c7430781720c1c33385950b2e17ec6f44667860e2a8405c8dc8860f17dc18386668d8b1e5478986a71aa9199e2fd843b0be2199c6c88d8d0d87097c06c43078bf610ec2f883070d8316542cb8e98860f0dc41ba86bd060e0a0c39e80db1dd91af61db88ec860f3bbc77582c7060d1ae600186b583ba17a60da85e903891a5e1db86968d670b1c7a546ad804638d22e1c6ad0d6616ee05d8d4f0b2602ec78286dd0bee17ec35a801d004617742c98e6f1c4a31c434483e90b860dbc10283750b76070a35ac0bb1cd91ace35680bb07f63c4c35780bb07f63c4c35386b19ace0ca605d801d190e008c71c843504720ca47da89c88d5f1a9c70646ad8b261774204872f01721ab43578d1d0506267c2f88dd08d5f17ec2c98f050dba102439786af16ba)) (q (ReplayFast.packedGroup 6 0x17dc07e43bf8ca610221bdc01d18910cee07e81f98172347203ec07d0de6044e03c80a300fa03f40cf834704ce044c74e85930886355a089c0790146096c15d834701fa067c133807d0bc63a7203ec0fd00fa028c2af83e7087101f6051866b0e5e1afc372855f07ce112403c8003000a096c08982470352033c0f881f3029207e4181827f076601f460041f98d22028a07ec0fd0de603f41bd80a300f2096c19d84450afe164c1df81f91c950efe2c983be888b03f4222837a85d30ba425744458b2e028c03c84450887110c20444458b2e0efe03c854f01450cee07e8e8f01fa0dec00e83b7014601e41df833b0887096c397850e877f0edc03c80a304b60aec19dc75118f20d341f9883281fb0dec051855f07a60efc07e83f306760aa4051433b8b9e0cea21cc63b045503f622480fd003a312c05b8c86877f028c224807904b6044c18183b307860edc335825b0006001437286bf0e5e033c0d48247029207c413f807d18090dee1bd8d5687370aec204437b81460aa46aa411380f207ec051c0a3022602d405d8cf486970dd421c8546842f0fa457f41138226028c1bd80a305be01e40cf83470452085c133834b0b26185c05985f90be6340c26480ec86f7159473242df86fe353a10bce63016633ea09bc1050249044e1cd80a380f204dc05180b50bf617c468284fd01b1028e08980a3042e0e6432542178226028c10b80231c59085e05186f5042e3a3a12cc2830b8d04de0518136842f028c09b811702260efc00e8c7901ce198a09bc50d016a02e4664411f87d20dca089c529014701e4051821705be0a0c2408113045205c40608425060e045c002846b1d5e17bc755411389020304141859301da3c7409b856f1e2a3c8c22284430dd63d5c355874f04b210bc266811f0216064c089900720321f443c4837b0ca90c1e74c85ef1d29085e051811705be109403c8683042e0a040eb873d08de35742f7830707d2007c622446f9b1a17bc6c8421781460b7c23782170a8a17bc6b0454580f2075c6ae446f81461a0c08b82df1aaa11bc2f785451b32168c6a54545884a167a237c117084a0c1c1f38d9d09ae11ba183c005060d028e16f80790146160c24080c10bc1028e16f85ef0b060a0c240854d0b263cdc38580a30a8915362f7865105be160c240828300f2067c1a385750a9a165455a856f1e6e3d74385842f0cda18ca2bac2670ae90b7e2c0868305be162c74b459f800a11aa2c5c00504da320400e8d5e8b03167c16fc0790bea17b42d282df03ae162a16fc5a50d0617d403c85ab088e097416f858102ae394c1f485ad98de00746a645ab8b4a1a0c2f68e95000a179c6ae45a58bda01e40eb85e08b47111c2c0459f9ba602c4681458b9aba11b47594587804635522c2cd2f0162330a2c0c0790443097406082bb08ea08822bec0e70adb18146aa454d9bda02c468b4127824e33fa2a2cd0501623752050c6570142163c11f8a78887724942c54141800a05021a5ce69016633fa11dcd2d016e35ba10bc4d70d4906c679b870b014502760e381c507d2123c108836f030e00dc079407980f202740c2cc5101bf0074699409d8c6a037a03cc0df087602741a5843b04ee01e40598ce080f30274212843b01be06c413b8217022e000c0028635047615142c98e2518be38bc2ee80791a820f7c1f2816b0bca06142a680651c6e0b1c48a454d8bde17d47198e350a97111c3064545813a109421d80df04ee085c71844c7803a317a03cc3fb0bba1e343d28f371eae01e210bc005042d06c60d8834b8abe0f9c1f482770b9e31ac191c01d1a9506c613b8ce1016236ba03cc36f06e60dd423a80790a8a10ba093c0b11b9d037e06f8277013a10ec06f81b1024e0c8c15485808647027421d80df0d0606c600181ff1a8e049e0018127098e07fc2a58323076e165c0d84323876e165c2128003022e13542aa8b2b017a1d7c3b18f130f4a3d5c1a584410b2e25d41918e328a9702cc05b8cc70aaa17cc67741b18362111c57985ef0a9a02c42a58cf28a9b152c6e044c7800607fc7154277800607fe0d081ee824f1a540938003000a0d1c0ff41278b9e157c72783f30b79037e04e80df024e027422486291a72037e06f843b098e15b42e98277026a00742a6456d813a1a0c6ff44c781be027422486291c3e17242af40df898e037c34785aa8a9b311c0588c1e88172624269840a898f164c04e860f1bfd10ee04e8425037210ec011854d0ada15f40028217098d15f62a6856d0afa157c1f3867a8afb00141f480e501ba157c263456d8a9a109408b800508d6356a2afc44905bd15362a68559803e30d22a6c593000a0fa41b7837306ea11d479b87951eae3c4c21784c30a8f3e441d5454589860ecc1d5421787ce03741b9832f067e156c2b380e5042e125431e85d888d70f9c06e8373064a156c2b38fba8877008c21d809d08d6160a263ccbd016234aa235c2a908d512f669780b71ae111ae22485cf05be362c1f9843d803e30f221dc023013a1a0c6aa4437826636421cdc625098d0cee76080b71bcd0c8e13887c3036a07c42d986750c4217b42c384bc860f0c941b942ab888e03b2093cd390b2e049a13bccdb016236b2093c3b70736135434340df8b9e027604e8277024e037c06a80030675037e04e8277024e000c7108df114620e340f480df0386) (ReplayFast.packedGroup 6 0x3140ad8d40818303040668d32840f111c21582070ed9030606680c5018217bc6ae40c183a20b3423e80c0859b033406282bd8bea357a14dc02703a109de3bb8751088e04e20e8c079019a354a0adc5fd094d044670c89491c2d04361148e80819b009406280cd00f217f473040cd819a0c0a080c4471d1103360628079019a17bc08083211d11040603c8e8a81a326f431840cd8bea0316080815b018a34fc13b8d4d163e000c0f740c584ee0dfc080815b097a161412d80791b0a1124086847706ce03441a780c50ea2074437286bf0e5e033406781a90492091c08882f105fa1bb4113c7350599034612d8367069e034406287510dca1afc39780cd019e06a4124824705360bc411382fd171a1cfa086c37f0202056c2c284bd089210ac3b686df1e663c4c1a78375021909de080815b00f215e20adc10104ee056c03c80251d7909de012810100f20af470d802304ee392215ec07902020dfc6f180b11a1e112412d8301004639240bf85cb05790c063ca89ef1e2a1b7c18040cb8322064c065440180f2354a080c4010202125c22481ab1aa9100624b859501390a361468211038d0e8e2ca85008203009408083a2821b000c12d84af019a072408680408203009424b837f00460404181c02300f2000c71481ff00f237f208ec3c318050406224807904b60c0c2a282bb057a1ddc3a884370dc61004215834f019e033426984cb08f21014080811c8a8b01e4714449786fe160c012807906fe1842203c47d08550dfe1bf8d61004a101a21bc7510eee001409c440786fe01e4746437f880e0dfc0ad8005086e16742cc85a3092d10de203837f09ae10dc2a282de892f0b7c7318e6909e20fbc0108c70880f165424b85a3080d0ed623e83b4880f0b1c26b84070bda357a24bc4d70e2a125c1bf45a3804a0dfa24bc4371ab911ee0128d4088db009c6a0443789ae11fc23d437f86fe0e8e0ad80791cc10dfe03c815b06fe10dc23684d700f2354c1d1849688db11b403c85a18006167e0ff8dfc886f01e40ad837f0b2a01e421b45079d12125e2f68e8a88db050403c8e88886f38a422b8d52826704cc223846d1c8d0eee395812487470a0c1dd437f858e39820adc3a3004a056c1bf43a382b602cc03c8cf882b70e8c012815b0a0d0e8e0ad80b700f2371a0adc15b0746112401284370a1e15a21d1c15b092e009422483a289f31e544f78f1314950e8e6b083a31ab5125e00284f107de128a0adc44900f2056c2c58f5902ff3a342ce8e8082b701e40bf857d09f2112405b80b31eb215bc26b874f1b0a0d4400e83c30766325460d80231c92125c0ad457d9d1a166474344f9884a01e41aa817f089202dc00284f1013a15f46a98481127210ac1d98f5709f20eba0bfc00509e20fbc03c809d1aa600740bf458b89ae135476945818046392229ac0251bc1145626b8ed289f314d427c82910a2a168452e457f88fa0cd42ce879a8afb3b5c2cc8edc8af3009c6c244cd8b361332048c1c3012200fa2bac5390d35159626a87770ece260a2a6cd5b0a9316646b04547803e31c22a2c79b0801149e2cd8e688a1f16746b0450d881e19c2282c59d081110862cd8e9c864312042238321144d040e081842089ef3ba409a8c9e836316640d84221888e0882278c449075a0ec41d984c31ed21002266c4d506c5129e0018bd088df13dc041446b9c6e1664718444584b6091c397866a88871b9433544398a0a091a1dfc50501990eae75185991d390e86747859d1d450d2e397812486773a642cc8e928653007465441378dfa04da092c24b02060492115c765074105b612e839a8283111c0b640fd837a091a073c59d09a61c5206ccd5b0b36355204ec449028101f622480ec80f3036403e8527017601e400284870ade1d3c6a7801d18e20fa41b7834b06e501f603e809d1c5a028e0118d5680fb039c06c85fd014601f408b859f0892157c1f4822b0266164c333409d80fa045c06c859f01fa1b2c03e811701b2167c07380fd000a15bc3a78d57003a31e41f4836f06e60dd4259834d07660eac29984950516027207ec0d90146157c11583e90b260ca46ad40d980f2036407e84250176194430a868a81fb036432880fd0d4e392a07ec0fd01b2028c1df833b04550efe07e86510146173c6c540fd81ce194403e85fd01fa3b8c2ca854881fb039c2fe865100fa028c224855f07e608ac09981bb003a3642073c0fd00f9036606c80bb00f2194473140d98ca201e406c80e70b2a164c77485fd1d81039e32880a304563a3a06cc07d022e039c03c80d90176099e6388113803a353a06cc56d00fa1a0c3584079822601e403e80a304b6067c1a383bf04ce17ec21c84430e56036478e8eae8873044c1df85fb068e01e40cf826700fa028c12d82bb01b210242c98eae877f044c2fd83bf00f201f4051825b08861cbc21c85bf1aa9110e1248247058e358413f8e36877f01e4051825b05760efc03c807d0146096c15d8439022e15f221cc5970ea21d9c50b411380fa090c07ec0a3017e13c203ec07d017602e46e181130bf602e407e80a300f210e425384088873110c68e40fd80f2028c12d80fd02260aec05c85fb0a4e37547c28dce8677008c2bc40fd81fa02ec05c8dc300f2028c07e80b9067610e42fd825b1ba637246ea82830b3a3c52221c25b0e5e091c13f8dae8873))) (q (q (ReplayFast.packedGroup 6 0x64c0c7800f001a2d7c59c8449088a032c5ac86e105161b9c5c284810215016e0128b63003a2b040c6812116be027402d800682430e1c1ad836f06ba146423083e281f7024c5b8827b01f63f2c0908b5f004a2d8c07d800b00b706440ca8023003a2d145609005026a3c240258b6916fa2a8c590859b077213541cf86d100b504860648193031e0e1c56c810b0dd21b9c3b0876f0856110454983b306de0f4c1d2824d16d103ee059809d16b22d7c0128b63070e03ec5c08ad90326063c08586e70e521dbc123842b04ba11043e58b38819300945b140938bfe2d640648093167209742f88b80812717fc5ac82fd01922c0c1808ae3001602d40c88195031e04840d78007139208c400e8ac11e12024c0458bdf101104860908b028603096c59c87bd0243008c5a240c984f617fc5ac80c915c6002c0c8818f048e1cb437e85fb17122c0c1808b21058e048217ec5ff16b209ec12b82fd15c6032621c80c885fb0bf40058b03060300747e08ac085fb17fc5ac8b2104ae06440c7827b048e1cb437e8121058e17ec5c442f1803a2b0216dc44b04be0efc4cf42c5882a173449242a7955e0d52146c0970a26026a120c241015d09ce28884b10a66031a136c3b9073d091616c8313027d08fe62f801d1a8108ee23d8e2884470d741ad84b1044508de71482218042317a0f7c3c906b50746223838a82eb09c40da40e3801e038a0a6c04f0c81044602784ba821b002450d402b804a00aa07fc0ab008a1dd41f980991e2214ec1b6406180920372015c02b01fe1a0c030410987b6255411f823680c318140308109026a15ec04e8e931e12302c1e18383078217ac6ff406180c23a42084c6830b7d03fe086802b83a200ac07f801d018a04440a681090902040c2f78c5d15ae00340f7410998b604240ff414d818a05340ba854b18fd05d60308c7a829b03146404111818a320408885ef09020a0c0b88c828223088463f4109801a316a07fc01d005603fc7458481050605c40ba40ff81fe00ac030809d0212044480241099926323c2a58c9081ff027463a9005009a08ec224825b09e20e74180402b83a2042400e85ed048a027408b802b01fe012463f8bf3088e0f0c3ea835108ea3c4c14283fb18f903fe04e8425000e09b40a683410dca1cbc13980ff18fd09ce0068c1e84db02747e54245803a088404e8117005603ce2f68c7e805740141f4848f051a0dbc0c3802b01e504263008109013a40140068dfc8213018474281090bda3a2211dc00b19f1074601185b9018a131a099c3cf0bb2106c1534103820605c2060c38d0b1d018601280c1026601842128141946228bc1c681e90a6e163c25a8494826704cc240828302e205040bac5ef1d19050606080e11d120c846fe413380c23a2a060c0c100c216e4356801d004604cc71584cd058a28c2099c5ef00461204141801d02e2074451840c18b7203042238061026616fc22386ad09021f5400e83b3048a0332060c5d701820074011852518d9030601180c11ca10446006800b02223352030c5f500c104e62aa8e888267007401184d5085a1db4789834f06ea0dbc4ba859b05890306011801d18da28c41c683f312ea166c72e406180c2030409985550bda3aca099c4d5058e16742b286ff069504962ce8e3681830184092813909aa04cc26a85510ee21ddc37c872f018209b209cc4d50bda175c2a887710eee008c37c872f01823922092c06109aa04942aa81338bda3b6c16381e9038a09ec1968170824b04942f685d6824b05042c0410183da00340da40a194620e3405040618bea0182066c02318bd02463bb87510271018603080910b6a033476980231ca6007427b40cd9d1a109408b82f10249018604881010bda018409980cd088e3a52066c2c7067a03343bb872f049609ec1198c76826704cc2238e5104fe0b6c0b84133858e135c19e80cd0eee1cbc125827f1ca2319c1f9877506de11d41394061858e3b4411d8447067a055c3bb825704be1cbc685824b00c209fc0ef8e40820317b40ba813301c20404163833d019a1ddc397824b04f608cc62a814119210bc602683e9064a047a11dce1102823b42048c09104763ba476c801d0a4a329211dc09104760bc422385ed1d550bc6163833d0eee1cbc125827b038a077c70185ed02823aaa11dc60b0476111c2f685da84770b1c19e87770e5e092c13f8e45019a149463540cd858e135c3014091819a111c048823b0bda3bb211dce8d0bda14941944091819a111c224809d084a0b1c2cc8457047617b47288ed11a2202440088007008a0074193409194620e340f4800b01210a6e124840f0cdd08ee11d8475145e111c14d801d0bda324214dc09d009a001c2f684470892002c686423b8b3218aa0e8cc6f07d23922066c0cd08ea08ec0e88a2f1da508ee0e8823a84db038470d423b88ea3a341b983e902490746163833d063e1dda092c01d1905033635d842a818b013413640c1858e049204ec1d1019a030424c80790536027434980c50bea08ec23e8b50859b11f415bc59b07aa15bc4f7875514820d24794429b8c5a3592103c2050381074604e80cd040e112415b8d54813b03142fe8005040e13c406081d10042027463883ef090d081e06680c105bd056e2cd8568818303142f781d1059a0304066847d1aba081c6ac40c181820a6c1668623019a) (ReplayFast.packedGroup 6 0x1ae240806a813f012c04f4341879221a214cc0051ede005414c829109720a6e1f680a481e3165c163867709b20a6a036c55d096e01b4078433f804610f2132c26518c10ce619c8ec709b23afa19cc4d509ae3b0a097c3fb1e2a1e3413d81c7038a08140e48661025d03463228481050603445134337803a3552197c01d1aa50cb62cb839a86530a040a5432787ba39e2190c0231aa10c7e20685a68633008c6ba43158046127204cc0ab01310bf61028a6685eb165c5884099800a0dcc2a9809885e3137c0524187803e31ca074c317030d018e0078a23070e018c074836e810f167404342758b3a09d2087c491021d0b0e2ce879e834702c40d141ff809e0bf20f7c00f03fd005600a81ee857300340ff428d89720ae2064c0c916e101c600180708463001410a809e815f07cc607403d807a029425b80ae81c7112414b40af815e08f407142278a6a34b20eac2270e7507460118d82835f09740f98f2c8347138422e843e8337002c7e041958a1a2d720c9c4ed0751064602680dc831f15dc0ea417b8aae05ea0a4c04501560a3204cc09906da026a02ec6cd1e2601741a88149082d062e0c58cbf1af611246cb418b831632e42288d768317112c2238cb482f70fac161416b83a208c474f41598aae158c24940e786ee068a03bc37700ed033e1ef8a5480b73f244fa40398cee05aa01bc7630df60eea01ac0cf02920f1c0a2403387c20eb2018c371035e0dba016c19116c6016c0168193032a063c5818023168a0dc41b981c5038e00dc01c87fb0a7e02540c5402d83222d8c02d80c916e22c0c2468b8509161224011801d168a2b041798233038e0bd40e2821116f205ec3518159005a3f040c38031006a00e401980e706dd00c60c9818f108221243138846805b064c0ca802d005200c440188050ae61ffa0c8c0251605032e277843e81932c0c06580c882c316740cd40cb81962d7c1c380cb16be034c5bc805b160605845a2836f038e0f4c102812f16fa04d4178416180462c0a065c0cb1605039e0c88195031e025410681071012058403d40cb819202740738ae30886112406540e78016039c5ac802b1642400417840e7862a2da42fe85f31712039c5c0431580164014178416b82d62462109c21302ee0c640e34313804a1342170cc73050f00746a8420f9d023a0c6e38e890aaa39c20edc28703b500fe0f4803e832f00041ac83a506dd03a629b819681a7003c038ca2f148e21a451884b10a3214dc10780a480c7034c52a403f83860e440078a4701d201c401f841d000e022c03182e0860708340e0416f945a29341c2853702dd09460a3813f05ee09420bac01702e904ce34c813282df00641ad835d082205ba180c5d505ba174217ec04b05590bae1dc895285d30ef404242e1846a02ba16ec31d0d3d0b6e71482d78046354a169c3e714aa116c22c80a509160a1215cc51908320292157cdfd03e63022152ce850bba3a1a139c0251abd07460e88e75089633da118c4c91cf5088e0118d3283cb07840f2807a841f10441c7835a834300244eb81ed01aa27ac0cec38d007d066e2698f168333007c63a40fb8826107c1e7405380a603ea0cbc053044505be02982308257014c139412980a60b82083c05307c503e6029816e80c3014c03040dd80a60372072c0530251038e029836a81af014c083402f80a600ba063c0530255029602980c680f7014c03d408f888e083a03fc59d09a6023a038c2f3054a0abc06b4069809a029202cc59b05a5015e007900480a70ae4029819d0336038a02ac3d50da5014e02b805300aa15ac2b0806907a1015e16d805280ab014c17482da80a72c1407282d701ca0b740728b05033a06640cd807100fe065c55480f900a6015c02a80590ff9015e0ce81990336014c41b80570ff1065e072819d033201fc0cb8aa881cb2c1400e81a10572039456141a183420bac1dc8b6a85d72c14038805301f2065e0cb82ea80a706640cd883b033a066c42680531001065e0ce819703320bf443d805310290bf60ce81970332016402b8808834306740cc81a115490ae615c8b0485d706740cb819911ea21bc02a881085d32c1416b82dd960a03940128b9c85af00745634069809201a215cc02516c908661e883ac80d30024034414b84ba0baa03bc449067101d6224814a80d306740cc807500d201da0d0c07100fd020e12d82e880e311cc0d0807101062d2c0128b00810701c40138023161101c603880830bfa01c404185fb05ad020e2ad83370ac20cbc0414071857201c416e8219158606740cb83f3013108660ce8197067e0cbc10c8acd0096025a16bc55b066e158419782d680e3012c03842dd866e0cfc18084ab05f9020e16e84fb01050c0615c833f065e16d410c819d032e025c03842d785ae11ba17ec0710573007c15c42db8ad615841e642b9803a2c02038cab700462af2034c07100d211cc1a38567033a15ac0cd8007007a00ec0f68079072d090603c80068463118c23280c6806b0ae401a41db83b607120d7c537092906360f0820d038504860908ddd0a2a3b3a090c1211daa13646ef412189aa134c6f1410b8f0e1e0c26e40fb862a0e9a049c4230481016e581809316e2064c13d80fb15c6008c5a2810b00b62e0416d844b16b2032c14586df170a1db45cf410b84f6024c5b880fb15c6008c5a2802516c6)) (q (ReplayFast.packedGroup 6 0x253c1ba85f11a8238d47138e331bde289c396874f0f710ca616387c10da50c9e2ce80f989b203e2189c01d1a61079e32f832b03cd0c3e2cb823485cf008c69c42d783e63f9a02cc02300b10af6001823480b301640e782d7057a17bc1948d5c85af17f46a7427d89aa08d61738f5883a316bc6ad405980b23562038c4d503210166013805900e20b5c01180791aa1042e03c8e7480e301c416b40d786ea035a075c0791ce5032609e80eb1f8501662fd80c900b208bc07ec04b1ef10326117805900963f2c01380c9045e03f413c8e7500a23a0c2e08a3107a608d207ec0c90bfa08bc07e81d1021606f42cd8f0918121704607410b9e12301a07ec3210772042c22483510e961d443b0872f04fa096c07e846884fb39842e08a310a4e1fb2085ccf90b8228c467f83d31ea903262fe80590532199408b80c91ce6398c7478b6d021633ea13ccf091819091e0118bf683a33c245fa40598bf6009c02c824701a60742123c02700b2091c2fd8e74848f091c16b85fb14620f4c1178f090b82016411ac4211e92303202cc27d0532064418783270bde009c121822f00b217d411a8a47088209e202cc34700b20c4a193c30f004e0a640698e80861f009c1ae8299032208bc18785ef0b821094107430f8bde0c3c1938e70861f13541b5859b0e2a0c3c744436b9d563c247b683b9181d0d9e1148e7086bb0a64739827d053206441adc02b1aa90d6623e87d8869f11fc6be4343804e0b5a13ec5fd0685091e14c858683ab0ee47b64059948601620e6c0271cc1072e3918736837b096c25f81bd1e29042e12d844902161c4c39684af035207340e581d482171d3c7ae8351069e10ac085842c83ab091c124827d03a9042e2908503093e101408543438046353a198c0631909035e22080d6865b008c6c0427989aa10b47a88278864b0ecc52d43139d0e034c73c42799cc23a2413c8e8a8603009c74142fd809a3f2a0b9c39502e50376220842701b90bc60598fca8533009c16b80c5045d00ce1e48033053100460088fc6845f007c11742e788820c020eac2e703a90b16141845e856f347403183248523153c664419183220bc20cec25d065906460318dc5052206740c88dc906260adc01285311a510ade5348597050a373a148c1911b92371c68e837b026a165c32c8dce83c708340f1428587aa0adc27c84271e2d089e0f48a67071a28c4162858c8343134c1b1419d9b9617dc6e28dc90342067414241a18342089c1488dd883c30f540f04291804a3482113c1a1066206441138dc9052237546e3856f076e1e5c3b2844f165a0bf46248a691b9d0bf61ea82fd08a503060f480c0866317ec6e5416187aa0582192c0251b8d0c360088f0686033c841af4191832236ba161c00f010e28ac0d5428d87aa0b0a0c8c28d00c60642178c4cf1b8d0b4e2ce82d285bb0ee454142d388fa3cba153c3b91fd50a6e1dc8342852316746ea428d834206446da80251a350a166e685311b8d07b60118d1c834337140cec6511b9105960e181c5040a09ec053882f0361024e0e481c3038a081413d8164811b00340f68a3103422b840ce808d012507862cc80a7061a1022020cf1903c20794007800700f6070415a8040832f0f547a441958a7a1a6a0c9c0271aa506460138dc682f3007c6414133858e3122078c25d01e104ae163824882470f8414d40fb801e3f0207cc689032903d673085b71b8d01b600784b3096201b2079cf3307f1037609180f481af000c1ae4033809a00ca067c04f09ca0ec2030c2c71a0900e603080dd019e00e407d83e703220a1423a836f06ea035c07983a9076600746418c490cf20cd2079c36f06ea11d421284c30a660a9c00e833101e5035e1f380fb0072033c142836f06ea11d468e8bf71ac20cd43b68f1307860d32067c039084a03ec1f380dd01f2033c06b8285064a04ac1c3819681f335440c8819281af0f9c142836f01ae0ea206ec04f01b900e601c80f903221ac208dc1f3181903e607c83e706e60dbc244817905a503e60c880fb07ce03e41d483b306de0dd41a6801d0e9e053c2b740f9851a0f9c38780fb02660d641b9836f091612241ba817905a602941d485ff0be2147c1d98d1d069a1d443978d4f1ac20b1c124825701ea357412f8cb0807300e41b3828d01f20f9c08d836f02f3155c07d83e7083e17542e88373091a0b7208dc29107ce1c3c69080fb1afe04cc0c8843f075217fc2f8848b091205e4032817b1af6029433b851f0a3a2464462811b141d0b4e27382f085230f9c27384df014a12241b9428d87ce0dbc142848b08620a341d4403986ce00e407cc2d306b20f9c1b7828501ae0d7a01cc0fb07ce00e41d683a90092139c26f836f050a12cc246835b083e0c0201cc28507ce0dbc245848901f206441f3870f02f203ec20c83d10bfe17c428e803902f739fc7cc8dc4807339fc63980651cf600e46e240d78522035c29c817a86cf39d41f38a0886b702941e885330751064e00e8c728267001406e40fb87ce04cc1b783a909c613a414284b3014a064c07d849485a32fcc0f98c5082670f9c518806106de0a142598419070e17ec168813309290d6600080dc85230f9c5264235870a253a07bc5970675022e14884b90149010600080410076022c11a80f6860711f431541e183c20c0a1a5c0091f8d0d2622484d51ed5) (ReplayFast.packedGroup 6 0xcc473b85ef1cf603446a8419585720b84025807301a9036e06d80df0322165c03c8799000204b460641418a9e33da01ec4b70aba00f2036c38700020dc41b7853700da125206fc06301be050473141659c7a0ae4707414181be05041ad8e728283037c097413380021a9a097c0011d1d04961ec8efa8213000471640df80c60bd432880db800239d2060c59d0b363bca053c141000317dc00040a58572389a04cc059044500062ff800080c307cc6f740018182026400085c100c204946af4061824a02941408099025e00041768061052a356c6aa859b0bf6029c6b08689021217c46ae80db033a037c65841099ac2042468e4125804602960308e3500c23504141809900c20a540008e310bf611ac71b86890be238cc0538125026602947158217036104ce07d8000814b00040258e37014a209406d8ce0824b38dc6d7810980ca0b1c4ed40a78aea06541b940998132353c0538099800202643ba8475007201842fd85f10212008c6aa8d5d1abe35642878281118d04267158e331a8238bc71a8125062103066a780a780c218fa04cc0991a9e008c0308e25013302646ad80991abe01846a085f1050235646ae85fb1ac2164c317409980c2170c03086ad0be201842fd82830046029c71b408b8ca236ca030c06300c20bb404581e70181022e03080010182299c179865b0131018600080c500c2022a04cc2110525022e00081091d26194473c406180c60184045812f0132353a097c5250001026603085fb011604cc2f8809881f30a4c0c181468133357c6b08d5d0812059435f81c903be0824699408b80c217ec6af8d611ab2166479b87970e161e74049821a80c317ec00080610172026404580f90be204cc7378e5f1cda398c73581651f2e14140e481df0d7e37e47db810799ea0c3416e8c0681f3022c2fd8099026639bc7338e6d1e6e1e5c385879d012617c4735408b844e022a06fc47506e6068c083408b800201847e0800d0b260184000819b0be2022a030c061000203140c84061813217ec03081331aaa353c6af8d61058e1a2426c86c681330314000406180c60182045c08b1c0e3a9c27e812e81170a0c2048f150e5e13f4668899f1c0900de01b826c80c30ae42fd8001011602d409980611c0e39b42a78d0280c304cc08b80df00c2398c73784d91e363c5c1dc83d30132301a030c13300c21aa470480f91bfd018655a854f00c105ee1dc8260826716d42cd833a81bf045c0bd8e7f1cbe0c9c739408b80023c24113808b1cfa381c75380cd8b5e304a045c5fb0d82037c2f8856f019a1b0479b872b156a1aa4328808a81bf045c0bd8e7f1ce6136436d40d59bf633dc2a78e5e819b0d4c73140a78b3238bc71a862f1c6500060538c3500020334053c0a700030ae400040cb801a3e0a000c0630001022e7318e95144e3552044c4fd073500062ff80d5000200e463b801d0002035401c8d5480030004638801d1a9e00060008c7d000200746ad400181be314406f8c350266037c04480010bee3202000c283034e16640d88f151e4611d412e82c7000600041b8837308660f942f8808b019631320d3c5fb190504ce06f80890bee035464e828302660dec64f85991e2a096c0058c24826703542c980010006153c7e58c2481bf037c00f801d1a8200742fb81331abe16640b2879503923ccc0d3825d043717c46ae41338bf600746b040898436022409982648437022410d8225003e0c4a10dc08904360a7400f8322843702242fd821b016a099c18d807905410c7612d812a854316646318c390542308a18dcc6f00463112133c21b011217ec133801f0b3202e405a801d195e346c12d82c71e49099e00f85ac843702241b685fb0266320c2cc8f830bee317c62486b3190104ce04480a7803a1a02044c267011204cc61a40898266029c69e80a70266022403c8d368113029c099836d0bf617dc7c180651c1234640448e06814f04cc6ad813306da17ec053821b0b3210942a78528843701e46bf40a78bee3e0c0328d611abe3474044c5990d120b1c791827b038e081410d80a706360c74044891a82670db42fd801d06fe316462e8c5300f217dc7c1813318b50dfe00e8c7d0bee17ec1b6801d06fe02d41c2859901720e242a78c2c87131664141854f1e460b1c60e438580f232321bfc5f71f06320c64081338b320a0c0998f2286f7319c02c8c5686db03542b6436b8eca07d21aec2c709b20bea198c59d1cfd09662cd859d1d5d035612c855901a9096601180d4810b0edc042419d9ac206c46ad40d58bfe0352096c3b9150903562fd85f701aa067412c86510661024e78286dd0c8a1a24096809308ea2c545a7425984b207bc3288c7284b317c41cc825918ba32a40dd816c84b3167412c8c5b02da329a12cc59d06ba0a0c78a825918fd0d76618816d1885096612e8c50833b067412c432b8b3a39ba12cc01d0ca2018c6b1419d81aa19440ce801d03de35420cec01d04b234fc2f8819d1b3d096600e85f10b3a35740b68d3281ab0354328806318c5035600e865100c6350a046c0d5011908b61dc81f4811b00340468006831f08b40c741e783ce1972036c56300d907d62ce81f4814b17c419585f70b3a09646988df31bee37d414181b101b611d4667837306e210cc05242598bee16746a08e3504b238ca052c3f10712068c052432b8bee)))) (q (q (q (ReplayFast.packedGroup 6 0x302206ac07700863a0467c8e8d081603f473840cf86c6361203bc3cb00ee010c07781910bf20d84067812309ae035409f870519fd04fe097872d063a191c734412f8eca3d741b486d282473a640ad8eae81df0f2c03b8043032203bc139857f095103be74b8e990d820c0a076c0251b41038e3828ef6813711045698f0a80ef01dc2fc83610136033e119895504f60724071409b80ee17e4021836101aa096401281ff1a9d01de021809b06aa0f2c121804b1ef2045c04081b9019e16d410a823312aa058c533818d01ca0a240f285f305c605ac10e807701da11fc4ff89ad05fe082c0e582c881db357c28782968137010c04d80cf0795038e01280df9a9e020c65840d5867633ec2a78e62819f00946aa8d5f1ac20a346ad4077804a362465b8d8f1aea11f403b40ab815600241ab40c9804a364204fc0251ae100ee05580090075026e10a84710466012c0c6809f052603941fa8317025d010e8028029008606f42be809b0bf233e42a78e6080874014014804307560d8404d85f90191010e802802906c2026c2fc804301c617e406a85991e6e033c7ab833d00ae17b40b540d59a0a192473740cf8522370a066cd050a9e39ba04dc04301363a0c80280290afa3a346e38e8b09ae02b61b18d5281370f2c02b90050052010c04d80951d5a02b414b84491d9a0c0c6ed40ad9a2e0c0c666409b9e12015c056836101363a9c0668e7c8137015c02180cf0be6026a067c593052e11f406a81ed08923322056cf09015a3a0c802802900ae299c108869d015a010c0678e8b0afa037c6a940cf83fa0abc03280f51d1625c474386891d1902b602b83cb01da401401480cf0b2602b2076d00500520bcc5338211029a0a4a071c0951cd2153c67f40c999fa153c73240438086032407e8d531d0617e47459005005215f40768cf9089239c206fcf371eae120407680df1a1217cc13140df889229842f98eca813700942a4809a81930f2c02185f901fa401401480c9019f02540128d9b1af2038c65e40c9808603f42c985f9015b17cc04dc56f1eba05ac14b82f91abd02562ca8eae8087010c80280291d0e401401483610086013407e8e9d172a39e41bc809184b6112415d8090805301341f782150051010e7848043012a015c0d385b50afa0abc3cb8409089e1afc0d281c9038a070c102809b07a60a942e2409b809a0eb40678563015a106407740958b6a0322021c5b50192015c0d3804d0b26010c1f0809b012a0f441d784c301be00947ac85ed0315025602684e5027e0ebc04a851f038e051413d82bf004a3c8c6a7409b87c2069c2c9804d0ade10243a786bf01360f441d784c30246082408d81a904b60f1204dc04d09ca060a021c5b5009a0ec41d680cf098613ac2b18159015a106404d82e5028e0b5408a8043037e190c2f682a2828f069c2c980df024715bc7ae8146819307a4179821b14ce084402b804d124a033c04a813f01921394199812302e60a4a067c0cf0431086e2b18393015a03be077804281bf15bc3a780df04133b1475b84ff182d051e7cf842f028e0d3a0a6c2f303d2299c0a682b1072610ea0ffc54f1961060e09f8183012a05420f6c56f13de3d7422483351a09027e4dd809e828f15bc7ae8f59089210bc23f8cc08053026c01481c2827f051c09f82f7060a0b62064c2d90191069e0ef8e01034e07fc6ff859b19a237ec104844903d908262fc820883ff07fc0de421788921402104c1bd013207fe062818483db34cc0768e0683cf135418741df86c200046fe412f825e03e20dec3611bf906c61f4855e834f0d840318dfc834712142d4419d888e14020cdc4d304a628ac7ac419589ae0b1c1da41659bf60274700414d85e60ac453381e905aa164405689248223044404a8140821b07a40864141809e0534279825082672b4c1cf40f9809603e2097c4f50a2e04f2084c0b11ec900f61cc82430079037e2a78cfc8133026473180630212026406f812f062a0274377410980c60422097c09901be397c2cb8dc30f3204b46034109821204bc04e80991cbd04be06f81910f3202640978e5f1c4a301c09a83b90a4e2a12097c09918e2026408941098002036e732809980c600f404c80db01be00f46e4808b01320034003804b067d036e03c8318813300f406f8dc90116067c04c807902c902660068007009615b2045c0630116026401e82e6813300f406f8dc9011604cc04c80a701b609fc6aa40db888a33ea053c00b20020cfa04cc03d0632022e04580df007a37247398e2b1bfe07ec67d800b200215b2045c12f007b018c01e807901160264053879901b605040068109000d050606d803d014e026404586c10281042600f8108828301e43cc856f0eca007c0848073028206f422481ab1c1105066828bf509a609b2084c04b190606545f940db800200f403c80a70f32026460683a10259026601e8079011602640068007014e1e6402580db003e07fa06dc56f0e9e007c1758bf2814f037c0f6808a81330264045403d8642022a018c00b000228bc1c68a310a6e00c42b1803c8117036c053808b028204220cac3b9010d042608482a919c105060059001047d022e05380df0115036e71380a78ca2029a068c12d17f9029e06f8191014e0ae46fd80d10b3a17d473f40d18282002c80082e0814f036c05380df057206446fd81951cfa) (ReplayFast.packedGroup 6 0x640328e61009a39c404080698bde3a22032c34b200a002c03480650056015c67a8c0700ea397a034c02b00ae4014014804d003201fc034408184ba0aec13b407f89360244005861a80d3002c2f7808880cb12b41a5801900ae00ac802800b00d217d40324069809a37140488cc880cb050408889ba80570d8480280291c2a002c0d3401980ca0064034810b005501a6031802b8056019600c809d00ca04d4034808100fe064407b81028103019400c80b7013201fe062806480d3018c032c019013a01fc00c8069016e01940408093024205fc15e409380ca3a04040c0810126167426982bd0031024e01280651aa9020600c806500d2032405b800303221354360823480d3006404e806900ff39c4036801880d3019400c81bd00d208cc4aa827b039201fc0bf8e811cc23a3426980810b6e0d7412581690e5a08c43b2844c8103020c308407f80d206f4032801900fe020407c8339057a398a040c01900fe08cc13d80030952135c0b882c708fe092c39687651eba10b4220835f076607d46aa407f832200940588955039208cc13d80de80d306f40328019000603dc0ac80691d0239842698081058e01fc12d825d19f23a24233835f03060ecc1b540819cc2153c308407f800609247af872d08821d94099406982b2019400c854101ee000c0cd406580320274040806502b20064034804300fe14b426b8d5306c617e474540658032010c0ac8069006601fc0de8065051607140e480250f2a03cc5fb4065848601fc285830300c901a600c809d00d20206738806d813a0e02034c06900660062034c019013a038c00c8043037a0564034800300fe01b47308dc3180e07cc01284d71e0a3d6416f86cf013501b600c8043037a0564034806d17f6303c6048195182610a4040406d8032010c0de815900d201b46e38e8701ea135c0d786db0a0d01b60de80190086056403f806900da006402181bd02b201fc0b68081804a17b46ae407f8b320252036c06d1b9e0c0c756406d83e6009420486bf0352096c2c181951abd01a60de80190162010c0ac8117028a00640348cf90afa153a034c069012a153c09340698b3200940ff406584e63a2a021c215046601a41f783f7027606b407440198086051c00c806d061a04d403280c1032202642fc8ea31d3a3a3c6068ea100fe17cc74f407f84c23cdc3cb83b90e161e7473a809302de3a6a036c01900570f2c7414019828e006409a8065032200ac07b806d1622135c2fc80ce80db035474c402b8032019404c40198032051c032802b0bf201b410a8233051205240408e8d1aa63a04745807f1811020625480251abe0b4c6aa406d8056051c032801901ee02040c884d700da03dc18185f901b902060a3802b0bf2019407b819101020484061408181ee17e4040402b828e019400c8043005608cc13d80ad02fe048407a830d1d023984604824b0f7609b2056c065028e00ac0c8823304f612a40128d4f058e092c396812f1aa900ae0a380650032010c056819100560c3474080ef82f63022015cebd00563612056c019037a019407b8147008602b40c880ef061a041473481731d25041601281611aa903be1818e97050a3ab2056c065028e048c0c8406d8e2a03ba00cc147003202b409a80c5032203dc0368103962239ca036c5f900d9033e6aa83631d2d02b600c814700ca064405680cf01c70e0473840cf846609ec2fc85f3019e038c0bf8e8b1aa63a2424088c701db00fc74240e381c616742a040e3860609ca067ce8d019e0324012850e819f03241ac80ec815b03dc2fc80cf09ae038c0568e8a81c70c0c06ece9702c23ab2067c0f70102162c061c0cf1db9020606484d506b2038a032c2fd00850066021801905fa026200cc159028e010c17e80c3010206e403280190b6a0854119819104f6051426b82c702e20bec4d0852b0612082c392870d020a060200cc043028e055c17e830d02b2064400c8e691cc205847314019858e135c07b801901ba05cc6a98103026e060e3238e8682e70b1c0b98f310bda30420b9c2c7025e1c4c396824b04f607140e483f881bb15047404019858e135c07b817300323a1c74583d71aa5006600c8e79051a39f200cc2c7025e1cb41248257003203741ac8eac81bb0b1c26b83d500aa1dec13a87630df603720b9ce811d26065474b416388fe11f46c7415989523a320abc043037a026480280191bf501fe240807e829b00a480240c181823b8c2cc8ee0828f012c7e58042828b12b473040f98656398a03fc3b900fd03960128d5a80fb071c23880e501f101de2608eba8087010c09a80770bf2031403e83ab1d1e01b413c812d1ce901f60218135018a01f40c8814501aa33ea0a2c04300ee031403e8191026a035419d8e9909ae019c09fc5f31d2901f60218077018a17e409a807d1a0633ec6828cb104b2068203ec077008617e409a813f04b201f4269814501fa0d8c2fc840b1cf9051620580fd1aa101f612c8eb51ac201f407e8e7e827f17e4062833b1aaa3a5c03e80fd1ce501de02180770131035612c8b1080ef0314021c0771d06010c2fc80d4808701dc741804300ee3a3467c8e8101aa134c7458dfd1aa6120479a8f5d0c8e3a1c4aa81c9063e03be2f98e8881ab01dc74680431d02134c67c8dfd1cc2096c06a819101ea0c740ab872d08921bf47388f631e32)) (q (ReplayFast.packedGroup 6 0x8c04c8d5281070ecc3d6408184ae04aa03fce811d0e049463a407d8046358203ac67f0ee901ce0138e8c80df00847464045808a01ba014c0290021006600c801080e3134c0334011802201c461a401180e20044012800118e901c6010801100020cba02ac0b70f310046008807318f1004600880731869004600885f900e6320402a807300ea01c40dd836309a6320a03ac07300aa31da039c021003a354c03a8651066e015602a8c79003a355c02ac055094600e40398c7480ab128c00885f900fa320403a8071002230d42f9848100aa3e2463f407d865e00442f9801d0c0e01d203bc021059d01d6251807518ea01d40318c7280eb0a1c031832e80e700e419740718bfa0042036c5971bfd015663e85991905004602a82cb002101a602e875e80ab0084008c185002231d4197801180aa004463840558022044a027c04f00e5004602a808b007231f40348227000201e463d8c7903f6308400885af17e501a601c8c7d044e31cc1a08c7b05a20f041d9886880ab022c1138063050e01e402a40658732026202fc0390131015601c834b003a2fdc6a881d11ab1012e0008d52805701347314029805217dc00c402980d2006401480011cc201b41cc8019005602e40c8802901f2012c10a823302a20c5c11883d30db2027a025c05f013d00ae0148019000239840368399005203e4025802b12aa07247848092805701b41cc802901f200ac0c8856f0eca39bc02a8e68805700ac014806d003203ec784839901f215bc3a780251ac635ac14d8bf8809700a46fc402b8052006401580011cc100ae534806d073200a4015804b0322017e26c8090809700ac014806d073203e45ca8f050dba078c1ea8705098601f410284531cd900ae014806d073203e47648f09007e30640cb8eb8805300a4036839900320004212802b016a02e40c8804b02fe3a2c67c82c51aa5012e0258215046625540a8827b03920c5c11883d30652020c682404b8952012c396805f063a340a025c76500aa0392015c02b12aa0724119827b005201b41cc806503221b040418f23058e3414186864d182900ae0368399003200ac0c88029000217c40258e8d08523a22025c2591e6e3c142a7872b0ec2012c186807100aa01da038c16d1d65012e27e807080570064036825900520004015808100963f2c03a40779d56303c05782e880eb09642a780cd09fa33fc0f08d0280cb255410a801900963f04032873280db01a4036807500ee08cc13d8e630d82171c6ff407780da01d473180f700323a4c00087970f7e3a0474c8e970346355203ac0190bf6006403a8001028901d600c8001037a09740218033073501c6682812b199101b60158e95003200047448e6b008600642fd803300861e5c3df80190bf63acc7558eb103463572034c5fb0031010e021814c80bf0c741638b5d0a5100ce2c98094805717c400c402983be006601485f5003100a60158019005203142fe80da805700a40158033007a031409a865300be02746a88e7d1cbe0d8c05b807080bf00a40158033007a006406281350ca617f472f82a9020e15ba019c033005600a406281350ca603ac73982271e123a441c18c0a806700a40628135005637fc3298e031bf605940d3830d01a100ae0318029805217f400c4029805601dc00c80290bde25540e4823304f600ac04b8e00805300ac0148abb1d0600642fa80191d3a3a840198e8f08423a3c1ea82ef07f63c143b28f330dba0094294825b095e3c540d481c904f6081c09840338bde3a7c12e80331cea09742c981d3061614a2019c03302361adc1fd402b803200ac014801900be02247348e61090e01a4731815b0a163982034c09d1cbe000c01985f5180e39b40f983fb004a0a5c36682df0136142202fc029037a017c0348e871d02166c04e8e71000609f40de802900be01a47438e810b3602747388005032201fc0764069813a0e04012806901b23c142b787611eba01b2034c069004a0362036c0751aa901a6012854f0b05017e0de8029013a006402f8e871ce200cc15783fb1e6606a412e806880bf00a40368019015a17d402f40ad804a0df202fc0050ade00943aa8f5d1abe101c06b805e80eb000c16084d50649017e241805f09860f4c1d8402980ea399401480751c0225540e4823304f600642f7809782963a7a014c07500523a0c32980971d3a3a3c73a8795076e065c7898531069a303474d83750219025e3298f191d3a3a3c60683d50f91024e3268c0681231c14734407580ea398403a84ac81130d84705408182da3a2203ac07500520064040819101123a046fe8367046609ec78c85ef055e24d474440898322194c740836709aa3c647a38c08810301d400c80810bea25540e4823304f60854238804b00ca025c11e80c7027a02246fe808319f102264aa82150096019404b823d08e2057c03d81e90425020603a80811bfa3a1c74483fb03ae09747998e711e320abc0d440818bde006203fc4030a9e33e40848e71040616bc15d844107fa302203ac01900ea00ae10a802b0d32299c0bb402b842a299c0154075803217d4014865300ea06442a084d509061c14756407580520d8400c866501fa01d4072802507020b346af407581fa39cc0eb830680cb08544dd402b84260542014c02b1cca00ac55d9005001640140148e9d0c9233f2015c02b00ae) (ReplayFast.packedGroup 6 0x166a081ef0009025e00c8d30812b00ec045c19f010300540148d4080bb067c00c8d408077024c002c00503f20172002c00505323502002c005007635cc00080a280770014200402f8f7a077401d4005804e350400a8d4f0006005401481291ab2354400a8029000a030405683b30e5e01740b387bd0102358200ac02f002a08ec045809d002a023e0318e26811700bc05d801500f335240128e4300f2018c71f402f8176000c00c81db011606cc0da824f038200bc10880948117077400c4015812602ec00a40838c9e317a039c47f016500c67188e2d1802136c04b81a904b609746708e3300e638bc018823a80e716bc1e080831c4d00f61db811906ca026a01cce2b0772021c0398e36806300c4715803d19c2034c713844901a900c601880d31c4d00c601c80510786023c71980db014228bc01884750115036e1e183e906de0dd404d408f8786184a01ec03d02de389a01ece2b011e00f4712408f9c560ee40008e2d0bfa38dc269808f0be638ca06cce2d1c66035e22380b6806700cc0ce40d580660a9a01bc033006d0346019812c819f00cc0b640cd8066140202dc03300b5032e0198f48811f00cc04740c9806608aa063c0331f1103160198714818700cc1c140c1806628f205ec033150d02de0198fea816b00cc78a40b3806627ba058c0331e0902be01985b0815700cc2b8403b807602aa056c033081102a6019821680770ad4159803a81470ae400c405383b6014c0e1409f80660aaa04dc0331f9d025e799809180661e5203ec34500e300cc2b7406f8ee6004200bc1db03ba1ef421a826b002d01b60198fd880ab015471440439c5a027471340338066004c021829900b201b2033c05900260a640338dfe80871b0401980230a9a00e40c9403380e201f40488033008600e40a7859500dd02460388091012b0ae4008409180fa01c402680910bf60bc400c800d03ba076c802821f036606d412780ab1f6a0702048c071057200a200bc3570402005c0be407d80e201f400c85ff005101f632986c100e602442488021055901ce2fe809880e301c403e8072811724e4670407d807208ea039c5971c5501c62c98e3080d300646f74067804e00f4009809480bf00047514049802638240bc894f070e39fc024803902f21704754802300ce3642024c01f1906017c0248c1480cf007c0e780390772019c4a7837505ad019e0dd838280ab004c6fe80591d19013e010801d1a89012602a80fe808b134c045403584be027422883511eda1d4426186e50e5e00d2009c04f0bfa004a00bc56302290056011805c802717cc00b801300e2019c024801500fa00cc2ff816b1eb2011404e8856808b39fc26b80450695019e009807d0bfe01c400b8033002a05ac00689ef00d211d4802811f013a354423f8e70808b02dc04e8dc4802b01f4019801300e2090c00b801b004e018c7468cf9003e019c63a84d70c724012009c07100e6012400985ff1d3e3a8c00b84a10e9e00540b58e750152095c02282411d05011674f801719fa039c0808e9a802b17fc00980171ede0f2400a801f028631e428d804480e717fc6068ea3002e01cc0b583a31ce901f60388039068501c62ff80711d1e025c04e807d00263c1c19f407d812e01c42ff8e8f002e33ec2248e990746302a038c5f300fa004c04b809b013a005c2ff807102d606ac783817880fb01c42ff8017013605ac04b807d0b3a134c12a87710ec209b438a8c10813717fc051409780e20c82045c4d71b91021613481ea80e317cc038802700c63a02038c06300e6009c00b817f00e1019e0338e8880e333e474680711d1101ce01385ff00c63a0a034c01f17e61404639404f8686018c1a1809900d2005c006822f01320004027406980460004065805d81363542027c0bd2009005e00b80010685005e049805d1cea013c00b806900f2401402e815280d30c0402ec0af009e008c04e80170159013e04285f30146013c01180af013a027c0c9404f809e01a41d0808b010a1f0c0f88271002e024c05f8c0d1cea0ee4011852900b901a6045808500e6167426987c303e209c400b8097013a01a41234073809e0264039406984da0ee4034408b804e02c2042c0af002e022c13581b703e202d40598e8f010a3a7a059c04f0d82161c26980b2816b013c0578ea31d32150c759408b81460304057808b09a61674059c0230e2a3572045c0af0182022c0598e951cc6111c04e804f0d8207647ac8dc9098602d2060c08b015e013c751804f013a027c03940b582ba011c12287cc8167005c13781f7036d022e0578017011609ac0db81f10166013c05a83a1181a3a3c1dc805c816b02bc0278587048e0ee403e859d09a6023c0118d5c8117025c013808b01323a22045c08b009e111c05880b50356305205ac447009e005c0ea84d309aa375400f900103760a9a058c0991d01025e0138093013239c2027c5fb0bfa013c04b8017017e02c4011801f0a5e401464440b1809e025c01380991d75017602e8794809f17f405880af012e005c05a8dc3009e026205ac09d0452398c8028546816317f404b81cc815f024c190409f8696026204bc343012e027c011801700f202b68028558813f025c1a180c50126061a04bc0970685026e04e8d56812f090c04c409580b237f2049c063068502462cb8e80811702647414089804e))) (q (q (ReplayFast.packedGroup 6 0x6403184a30005006600c801b00c6000c0278541003a01bc00c401d8032006c00282b6803300040318003002f0024008c02700d10026000819f003200240148017003e008c00e8003002230d402681b100ba32c2008c0010052005c0cf8019001200440444029800200a40cf801906420022014c001033e00640498008803b00040cf8019004e002200bc01d0002355a008c001033e00640048347005200b400b80a7002100b622480291aaa01cc00180ab15b602ca014c001068e067c00c800900b20094224801d0356358200ec001033e00640118008802f33ec0128cf6801308ec0478001001238ac00b8c011c5a080c1148029031236ba004c0170012300200bc19f00c2005c1e180b1015a01b404d87a10d7e02bc0d2829f031d005e0288001078616d401880d90be63892001c0010006006416d400f8092005a001c00f002638a4740801d1ce2006c0168001002a3a0c0f38dc7008e000a016c0011812003c7408e83003a39c400d80131c52079c6e38005077a043c03f401d8002003c7408e83068e0edc016820f1d1200742fc8e8b00d6354a00ec001022e3a241a38e831cc200cc00e8047006900b6000800f1d02004c7148e83055233e40ee8174801f0e64007401d806600746e3400f801e00b4009802f1d0a37f400f8c7500ae010c73880c3181100be196802d9d0200bc016403380023a0c7388c0900663a22017c001014500b60168e3b00ae00ba016c0011c8600e411b400f801e00fc714400f8332000400780431d02013c0058e83181200b4738403f80020112007c00f007e013c740403f807e00ba024c0010032003404281dd010208e41ab807b00a60702022c0e1003100e6000804d0086013c02e800d00323394224811d016d00b60548cf8805311246704025804a17f41db85f3010e035c7594025800233f401280751c5900960008e751d1e00940098e0100b23a8c0008cfd002638040c48c0d07722dd401680cb1e5602dc04d8523098a0ffc25287870ef2024422a40258002009402581910092004473a8e8f19fa38b474e80131c0202c402c87611d461b4c11683d9181a027463c40118092012c0088e2b005237fc73980591d320114062813e8023064401280110b120bd474340118072012c0c8804905ea064426a80670b1201540bd80111811019e3828e708073012c0c884d5009200947188e2719c21c147148039180202740414049809606440128049012638c471584d50e0a019a037c01b03cd012e000809500020064025806f19f9012e01280710102332467f84d50e0a012a040c00100eb01bc00c407180023a3c73985f30bf23a5474b809f1aa90096012807100020252038c025032201c40498e2a80e301242c4809300cf0bd4714404b85ea33e2024c001012638b2012c001004a012c0248e2d1c5616246d740498002012c012804900d2019c0378cc90b1233f2033c0011d1e39cc2f985f91d2a058c063404b800200940248069009638ac0378cfa80970004012804900d2017c0258dc505ea39c202fc00119fa01bc716404b8096371c2f9813880970bd42fc85f31ba6374404f8d1c809300040cf8019032238b471584d508f601c40648e28804b06440128027002601246fe8dfb1bfe03445fe40498372016402480551d0203bc738404980e23d74058876100be012c03a804880bf000473a8e8f181a08b402f4025800206440138011004a008c6ab804b803e0bd463b40258002027467d82f519f9004600f804318e900060008025002217fc73040258bfe00940088d4e806f003402782208023019c008401d831233e2008c001002200dc604808118ea00740254011806e028404580010022010c5ff407b841a084403d40378bf6000405c8e811d1a02846fe808b0096090c00e8c75001a00146e380f509b200dc0f78e70817302840008dfd0096007463a800d009d028604580010be2033c744408b80ce012c00085b880cf0094025c04b0572022c025c24300ce012a017c02f02a902460488f3303e60f0c06681a90c1202f2037c26b0f79000e001806e813b000c18640418006010202bc00300ad02060018aea80f3000c783405d80063f2a027c0032009010e0018f08801300240018fc680770ee43a78765051e0d94126402f803e013a014c0131c5500560018f18800f000c00340059f7e000e0178015000a109402180630076000c014859f005e01e2014c02f00760014212819f003238a200ac005084a028a002c005004601740028015004a000471480010b410056040819f002a00a2040c05d000201e600280251c510176051802f00f100f63318e8e80770094002402f8046001601d805d0026001415c8d42800b020401d8005000600bc04e8129007a362204ec0810076004c0028097807a38aa017c03b0026350404080911e2600ec1bb809d000a35542948021051e02fc61a802f17ed020604b8d52807700ec02e8005002a020401d8400810302646b94067805211b202ec05d1a8207bc040405d80ba001405c8013032200546a785f11aaa35740338d3301e2358202ec005002a01746a78d551aae019c1618d6080bb350402e80a0812f00540028098812b07bc00c408b8026350201dc361004e022a002c005007602e42f885fb084a35846ae85290d86347201dc0151a9d001601d8095000a025a050c1ef012d) (ReplayFast.packedGroup 3 0x2c00a800f068e00240c2804f000a01e46ff819117fa0ee403283490049002e00a800f0012002c0068cd108920064000800d002d006603e8002802b00043588001001238040098e2d001a003c00a804f0922010c747803d0132303401d8002802b17cc00080091c0200540018019011a3a6a00cc001001238040098e2d0bf23a8474f800f068e017c05f816b00b6095c3de401580020f2a007c00f0002006473a80630006005403b400f800200640048e01002638b473a801b001e000400480191c0239d40098e2d1cca1ef412b8063000608e40ee80b5004209ec63c81c10422010200cc019001237ec00980a48033)) (q (ReplayFast.packedGroup 1 0xdc0014005801a0ae40068013047e005c0058007000a013c00a800f068e3724038835b0055005e00a800b00f2001400b82f517f5005e068800e801b) (ReplayFast.packedGroup 0 0x1000a000c004801100260ae40028003001e025c15c8013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28934 : (runProg 6 (evenMask 217) (s28934,get4 s28934 0) p28934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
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
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h85 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s28934 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5733,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,(R (R Z7505 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z300,Z5067,Z300,Z300⟩,⟨Z1375,Z5869,Z1375,Z1375⟩,⟨Z2205,(R (R Z7116 u21 21) u85 85),Z2205,Z2205⟩,⟨(R u54 Z3176 54),(R (R Z7652 u21 21) u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z522,Z5242,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6242 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R Z7235 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z749,Z5479,Z749,Z749⟩,⟨Z1845,(R (R Z6481 u21 21) u85 85),Z1845,Z1845⟩,⟨Z2671,(R Z7362 u75 75),Z2671,Z2671⟩,Z3733⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4848,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1200 u85 85),Z5759,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2074 112),(R (R Z7041 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),Z7546,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z353,Z5110,Z353,Z353⟩,⟨(R u32 Z1425 32),Z6044,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z7155,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3261,(R (R Z7671 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5280,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z7297 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3536⟩,⟨⟨Z894,Z5537,Z894,Z894⟩,⟨(R (R Z1897 u5 5) u33 33),Z6540,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2742 54),(R Z7397 u75 75),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4925,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1247 96),Z5809,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z7064 u75 75),Z2136,Z2136⟩,⟨Z3044,Z7597,Z3044,Z3044⟩⟩,⟨⟨Z471,Z5144,Z471,Z471⟩,⟨Z1476,(R (R Z6121 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R Z7186 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,Z7708,Z3331,Z3331⟩⟩,⟨⟨Z667,Z5368,Z667,Z667⟩,⟨(R u96 Z1656 96),Z6392,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5608,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1937,Z6604,Z1937,Z1937⟩,⟨(R Z2808 u51 51),Z7422,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3854⟩⟩,⟨⟨⟨Z276,Z5027,Z276,Z276⟩,⟨Z1325,Z5849,Z1325,Z1325⟩,⟨Z2176,Z7096,Z2176,Z2176⟩,⟨Z3103,(R (R Z7634 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z498,Z5183,Z498,Z498⟩,⟨(R Z1518 u85 85),Z6180,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2328,(R (R Z7215 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3413,Z7799,Z3413,Z3413⟩⟩,⟨⟨Z716,Z5436,Z716,Z716⟩,⟨Z1765,(R (R Z6456 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3665⟩,⟨⟨(R u68 Z1021 68),Z5674,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2007,Z6670,Z2007,Z2007⟩,⟨(R u54 Z2853 54),Z7459,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4751,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1173,Z5742,Z1173,Z1173⟩,⟨(R u48 Z2045 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R (R Z7511 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u3 Z318 3),Z5071,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1397,Z5883,Z1397,Z1397⟩,⟨Z2217,Z7121,Z2217,Z2217⟩,⟨Z3222,(R (R Z7657 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u3 Z532 3),Z5258,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1580 32),(R Z6258 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z7248,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨Z774,Z5487,Z774,Z774⟩,⟨Z1852,(R (R Z6489 u21 21) u85 85),Z1852,Z1852⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7371 u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4888,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u32 Z1215 32),Z5784,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7047,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,(R (R Z7569 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z379 u4 4),Z5122,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1432 32),Z6062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z7171,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7677 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z646,Z5287,Z646,Z646⟩,⟨(R u96 Z1643 96),Z6320,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z7301 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3555⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5563,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6560,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u54 Z2749 54),Z7403,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4936,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5814,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R (R Z7070 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3056,Z7604,Z3056,Z3056⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5148,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1487 u21 21),Z6142,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2306,(R (R Z7190 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3339,Z7729,Z3339,Z3339⟩⟩,⟨⟨Z671,Z5389,Z671,Z671⟩,⟨Z1723,(R (R Z6404 u21 21) u85 85),Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R Z7325 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3632⟩,⟨⟨Z989,Z5624,Z989,Z989⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,⟨Z2821,(R (R Z7426 u21 21) u85 85),Z2821,Z2821⟩,Z3859⟩⟩,⟨⟨⟨Z283,Z5053,Z283,Z283⟩,⟨Z1335,Z5856,Z1335,Z1335⟩,⟨Z2183,Z7100,Z2183,Z2183⟩,⟨Z3109,(R (R Z7639 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z503,Z5188,Z503,Z503⟩,⟨(R u32 Z1522 32),Z6196,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z7220,Z2335,Z2335⟩,⟨Z3425,Z7814,Z3425,Z3425⟩⟩,⟨⟨Z724,Z5450,Z724,Z724⟩,⟨(R u3 Z1783 3),(R (R Z6461 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2484 112),(R Z7346 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3680⟩,⟨⟨(R u68 Z1025 68),Z5698,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2016,Z6700,Z2016,Z2016⟩,⟨Z2891,Z7467,Z2891,Z2891⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,Z5746,Z1191,Z1191⟩,⟨(R u112 Z2058 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7531,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z5091,Z336,Z336⟩,⟨Z1408,Z5926,Z1408,Z1408⟩,⟨Z2236,Z7142,Z2236,Z2236⟩,⟨Z3233,(R (R Z7661 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z590 u4 4),Z5262,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1600 96),(R Z6268 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7269,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3493⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5501,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1860 68),Z6506,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2679 u115 115),(R Z7376 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4901,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u96 Z1229 96),Z5794,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z7054 u75 75),Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7574 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z437 65),Z5132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1446 96),Z6092,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7176 u21 21) u75 75) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7685 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z651,Z5304,Z651,Z651⟩,⟨(R u96 Z1647 96),Z6340,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R Z7307 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5581,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6572,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7412,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3829⟩⟩,⟨⟨⟨Z247,Z4965,Z247,Z247⟩,⟨(R u121 Z1287 121),Z5832,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2156,(R (R Z7083 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3075,Z7609,Z3075,Z3075⟩⟩,⟨⟨(R Z485 u2 2),Z5160,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1502,Z6158,Z1502,Z1502⟩,⟨Z2311,(R (R Z7203 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3380,Z7773,Z3380,Z3380⟩⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6436,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3641⟩,⟨⟨Z1004,Z5643,Z1004,Z1004⟩,⟨(R Z1976 u118 118),Z6632,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7431 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3863⟩⟩,⟨⟨⟨Z292,Z5059,Z292,Z292⟩,⟨Z1353,Z5860,Z1353,Z1353⟩,⟨Z2187,(R (R Z7107 u21 21) u85 85),Z2187,Z2187⟩,⟨(R Z3131 u57 57),(R (R Z7643 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z507,Z5203,Z507,Z507⟩,⟨(R u32 Z1533 32),Z6210,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z7225,Z2340,Z2340⟩,⟨Z3434,Z7819,Z3434,Z3434⟩⟩,⟨⟨Z738,Z5463,Z738,Z738⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6465 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2628,(R Z7352 u75 75),Z2628,Z2628⟩,Z3701⟩,⟨⟨Z1095,Z5712,Z1095,Z1095⟩,⟨Z2021,Z6712,Z2021,Z2021⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7494,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u85 85),Z5751,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2067 112),Z6991,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,Z7537,Z2984,Z2984⟩⟩,⟨⟨(R Z348 u67 67),Z5100,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1412 u75 75),Z5950,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2240 u75 75),Z7146,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3248,(R (R Z7666 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u96 Z1605 96),(R Z6282 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R Z7293 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5505,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,Z6528,Z1871,Z1871⟩,⟨(R u49 Z2692 49),(R Z7392 u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4910,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1241 96),Z5800,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,(R Z7058 u75 75),Z2122,Z2122⟩,⟨Z3032,Z7580,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z450 65),Z5140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),(R Z6108 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7181 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,Z7696,Z3322,Z3322⟩⟩,⟨⟨Z656,Z5309,Z656,Z656⟩,⟨(R u96 Z1651 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z7312 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩,⟨⟨Z936,Z5585,Z936,Z936⟩,⟨Z1931,Z6596,Z1931,Z1931⟩,⟨Z2795,Z7416,Z2795,Z2795⟩,Z3842⟩⟩,⟨⟨⟨Z267,Z5007,Z267,Z267⟩,⟨Z1309,Z5836,Z1309,Z1309⟩,⟨Z2164,Z7091,Z2164,Z2164⟩,⟨Z3086,Z7621,Z3086,Z3086⟩⟩,⟨⟨Z491,Z5167,Z491,Z491⟩,⟨(R Z1514 u85 85),Z6168,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2315,Z7209,Z2315,Z2315⟩,⟨Z3395,Z7793,Z3395,Z3395⟩⟩,⟨⟨Z695,Z5427,Z695,Z695⟩,⟨(R Z1760 u97 97),(R (R Z6449 u21 21) u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2475 112),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3656⟩,⟨⟨Z1016,Z5658,Z1016,Z1016⟩,⟨Z1993,Z6652,Z1993,Z1993⟩,⟨(R (R Z2839 u115 115) u117 117),Z7444,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3869⟩⟩,⟨⟨⟨Z296,Z5063,Z296,Z296⟩,⟨Z1359,Z5865,Z1359,Z1359⟩,⟨Z2193,(R (R Z7111 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3165,(R (R Z7648 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u3 Z517 3),Z5221,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1556 96),Z6230,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R (R Z7229 u21 21) u85 85),Z2344,Z2344⟩,Z3445⟩,⟨⟨Z742,Z5475,Z742,Z742⟩,⟨Z1824,(R (R Z6469 u21 21) u85 85),Z1824,Z1824⟩,⟨Z2648,(R Z7358 u75 75),Z2648,Z2648⟩,Z3708⟩,⟨⟨(R Z1142 u85 85),Z5724,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2025,(R Z6921 u75 75),Z2025,Z2025⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R Z7501 u21 21) u85 85),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u118 118),Z5738,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2039 48),Z6962,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R (R Z7508 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z308,Z5068,Z308,Z308⟩,⟨Z1376,Z5870,Z1376,Z1376⟩,⟨Z2208,(R (R Z7117 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3181,(R (R Z7653 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u3 Z529 3),Z5247,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1576 32),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R (R Z7236 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨Z764,Z5480,Z764,Z764⟩,⟨Z1846,(R (R Z6484 u21 21) u85 85),Z1846,Z1846⟩,⟨Z2672,(R Z7363 u75 75),Z2672,Z2672⟩,Z3735⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4854,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1206 32),Z5760,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z7043,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7548,Z2999,Z2999⟩⟩,⟨⟨(R Z375 u4 4),Z5116,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1426 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z7161,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3262,(R (R Z7672 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5281,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z7298 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3540⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5540,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1899,Z6544,Z1899,Z1899⟩,⟨(R u54 Z2743 54),Z7398,(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4926,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1254,Z5810,Z1254,Z1254⟩,⟨Z2138,(R Z7065 u75 75),Z2138,Z2138⟩,⟨(R Z3050 u115 115),Z7598,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z472,Z5145,Z472,Z472⟩,⟨Z1479,(R (R Z6122 u21 21) u85 85),Z1479,Z1479⟩,⟨Z2295,(R Z7187 u75 75),Z2295,Z2295⟩,⟨Z3333,Z7711,Z3333,Z3333⟩⟩,⟨⟨Z668,Z5373,Z668,Z668⟩,⟨(R u96 Z1657 96),Z6400,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z7322 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5618,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1943 54),Z6606,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2809 u51 51),(R (R Z7423 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3855⟩⟩,⟨⟨⟨Z277,Z5028,Z277,Z277⟩,⟨Z1327,Z5852,Z1327,Z1327⟩,⟨Z2177,Z7097,Z2177,Z2177⟩,⟨Z3104,(R (R Z7635 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z500,Z5184,Z500,Z500⟩,⟨Z1519,(R (R Z6185 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2329,Z7216,Z2329,Z2329⟩,⟨Z3418,Z7802,Z3418,Z3418⟩⟩,⟨⟨Z720,Z5439,Z720,Z720⟩,⟨Z1770,(R (R Z6457 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R Z7343 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3666⟩,⟨⟨Z1022,Z5679,Z1022,Z1022⟩,⟨Z2010,Z6672,Z2010,Z2010⟩,⟨Z2865,Z7460,Z2865,Z2865⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4757,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1174 u21 21),Z5743,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2047 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7513,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z329,Z5072,Z329,Z329⟩,⟨Z1401,(R (R Z5906 u21 21) u85 85),Z1401,Z1401⟩,⟨Z2226,Z7124,Z2226,Z2226⟩,⟨Z3223,(R (R Z7658 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R Z535 u9 9),Z5259,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1581 32),(R Z6260 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z7257,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨(R Z775 u75 75),Z5493,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u68 Z1853 68),(R (R Z6490 u21 21) u85 85),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7373 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4893,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u32 Z1218 32),Z5785,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7050,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z7570 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u68 Z380 68),Z5123,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1440 96),Z6064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z7173 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7682 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z647,Z5293,Z647,Z647⟩,⟨(R u96 Z1644 96),Z6324,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z7303 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3559⟩,⟨⟨Z920,Z5564,Z920,Z920⟩,⟨(R Z1919 u97 97),Z6564,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u54 Z2750 54),Z7405,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4943,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5815,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z7074,Z2146,Z2146⟩,⟨Z3066,Z7605,Z3066,Z3066⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5152,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1489,Z6148,Z1489,Z1489⟩,⟨Z2307,Z7196,Z2307,Z2307⟩,⟨Z3341,Z7738,Z3341,Z3341⟩⟩,⟨⟨Z676,Z5393,Z676,Z676⟩,⟨(R (R Z1733 u33 33) u50 50),Z6414,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7328 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635⟩,⟨⟨Z990,Z5625,Z990,Z990⟩,⟨Z1959,Z6624,Z1959,Z1959⟩,⟨Z2822,(R (R Z7427 u21 21) u85 85),Z2822,Z2822⟩,Z3860⟩⟩,⟨⟨⟨Z287,Z5056,Z287,Z287⟩,⟨Z1341,Z5857,Z1341,Z1341⟩,⟨Z2184,Z7103,Z2184,Z2184⟩,⟨Z3115,(R (R Z7640 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z504,Z5189,Z504,Z504⟩,⟨(R u32 Z1523 32),Z6200,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,Z7221,Z2336,Z2336⟩,⟨Z3427,Z7815,Z3427,Z3427⟩⟩,⟨⟨Z735,Z5453,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6462 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z7347 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3688⟩,⟨⟨(R u68 Z1029 68),Z5704,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2017,Z6704,Z2017,Z2017⟩,⟨(R Z2892 u118 118),Z7468,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,Z5747,Z1192,Z1192⟩,⟨(R u112 Z2061 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2978 121),Z7532,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z340,Z5093,Z340,Z340⟩,⟨(R Z1409 u75 75),Z5930,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2237 u75 75),Z7143,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3234,(R (R Z7663 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z591 u4 4),Z5263,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1601 96),(R Z6270 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7272,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5502,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1863 68),Z6508,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7377 u75 75),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4903,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1232 96),Z5796,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R Z7055 u75 75),Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7575 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z440 65),Z5133,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1450 96),Z6100,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z7177 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7686 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨(R u96 Z1648 96),Z6342,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5582,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1924,Z6576,Z1924,Z1924⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7413,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3830⟩⟩,⟨⟨⟨Z261,Z4982,Z261,Z261⟩,⟨Z1292,Z5833,Z1292,Z1292⟩,⟨Z2158,Z7085,Z2158,Z2158⟩,⟨Z3077,Z7611,Z3077,Z3077⟩⟩,⟨⟨Z486,Z5161,Z486,Z486⟩,⟨Z1508,Z6160,Z1508,Z1508⟩,⟨Z2312,Z7204,Z2312,Z2312⟩,⟨Z3392,Z7775,Z3392,Z3392⟩⟩,⟨⟨Z680,Z5413,Z680,Z680⟩,⟨Z1749,Z6440,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨(R Z1010 u4 4),Z5648,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1977,Z6638,Z1977,Z1977⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7432 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3864⟩⟩,⟨⟨⟨Z293,Z5060,Z293,Z293⟩,⟨Z1354,Z5862,Z1354,Z1354⟩,⟨Z2188,(R (R Z7108 u21 21) u85 85),Z2188,Z2188⟩,⟨(R Z3155 u117 117),(R (R Z7644 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z509,Z5211,Z509,Z509⟩,⟨(R u32 Z1534 32),Z6212,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z7226,Z2341,Z2341⟩,⟨Z3436,Z7829,Z3436,Z3436⟩⟩,⟨⟨Z739,Z5464,Z739,Z739⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6466 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2645,(R Z7353 u75 75),Z2645,Z2645⟩,Z3703⟩,⟨⟨(R u54 Z1114 54),Z5720,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2022,(R (R Z6889 u21 21) u85 85),Z2022,Z2022⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7497,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u85 85),Z5752,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2070 112),Z7008,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z7538,Z2985,Z2985⟩⟩,⟨⟨(R Z349 u67 67),Z5101,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z5951,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u75 75),Z7149,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3258,(R (R Z7667 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z622,Z5267,Z622,Z622⟩,⟨(R u96 Z1606 96),(R Z6284 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z7294 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5506,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1892 u33 33),Z6532,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2693 49),(R Z7393 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z4912,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u96 Z1242 96),Z5803,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u121 Z2125 121),(R Z7059 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3035,Z7588,Z3035,Z3035⟩⟩,⟨⟨(R u65 Z452 65),Z5141,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),Z6116,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z7182 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3324,Z7698,Z3324,Z3324⟩⟩,⟨⟨Z657,Z5312,Z657,Z657⟩,⟨(R u96 Z1653 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7313 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨Z941,Z5586,Z941,Z941⟩,⟨(R u54 Z1932 54),Z6598,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2796,Z7417,Z2796,Z2796⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5011,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1315,Z5837,Z1315,Z1315⟩,⟨Z2167,Z7093,Z2167,Z2167⟩,⟨Z3093,Z7622,Z3093,Z3093⟩⟩,⟨⟨Z492,Z5173,Z492,Z492⟩,⟨Z1515,(R Z6172 u75 75),Z1515,Z1515⟩,⟨Z2318,Z7211,Z2318,Z2318⟩,⟨Z3397,Z7795,Z3397,Z3397⟩⟩,⟨⟨Z697,Z5429,Z697,Z697⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6450 u21 21) u85 85),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3658⟩,⟨⟨Z1017,Z5662,Z1017,Z1017⟩,⟨Z1996,Z6660,Z1996,Z1996⟩,⟨Z2840,Z7449,Z2840,Z2840⟩,Z3872⟩⟩,⟨⟨⟨Z297,Z5064,Z297,Z297⟩,⟨Z1360,Z5866,Z1360,Z1360⟩,⟨Z2202,(R (R Z7112 u21 21) u85 85),Z2202,Z2202⟩,⟨(R u54 Z3166 54),(R (R Z7649 u21 21) u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z518,Z5224,Z518,Z518⟩,⟨(R u96 Z1559 96),Z6232,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R (R Z7230 u21 21) u85 85),Z2345,Z2345⟩,Z3446⟩,⟨⟨Z743,Z5476,Z743,Z743⟩,⟨Z1830,(R (R Z6472 u21 21) u85 85),Z1830,Z1830⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7359 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3710⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5727,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2027,(R (R Z6934 u21 21) u85 85),Z2027,Z2027⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7502 u21 21) u85 85),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4748,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5739,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z6963,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R (R Z7509 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z309,Z5069,Z309,Z309⟩,⟨Z1383,Z5871,Z1383,Z1383⟩,⟨Z2209,Z7118,Z2209,Z2209⟩,⟨(R Z3208 u118 118),(R (R Z7654 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u3 Z530 3),Z5253,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1578 32),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R (R Z7237 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨(R Z772 u75 75),Z5484,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1847,(R (R Z6485 u21 21) u85 85),Z1847,Z1847⟩,⟨Z2673,(R Z7369 u75 75),Z2673,Z2673⟩,Z3756⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4858,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1209 32),Z5764,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z7045,Z2083,Z2083⟩,⟨Z3005,(R (R Z7567 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z377,Z5118,Z377,Z377⟩,⟨(R u32 Z1430 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z7169,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,(R (R Z7674 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5283,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z6304 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R Z7299 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3542⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5541,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1901,Z6548,Z1901,Z1901⟩,⟨(R u54 Z2744 54),(R (R Z7399 u21 21) u85 85),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4932,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1255,Z5811,Z1255,Z1255⟩,⟨Z2141,(R Z7067 u75 75),Z2141,Z2141⟩,⟨Z3054,Z7601,Z3054,Z3054⟩⟩,⟨⟨Z475,Z5146,Z475,Z475⟩,⟨Z1482,(R (R Z6124 u21 21) u85 85),Z1482,Z1482⟩,⟨Z2303,Z7188,Z2303,Z2303⟩,⟨Z3335,Z7712,Z3335,Z3335⟩⟩,⟨⟨Z669,Z5377,Z669,Z669⟩,⟨(R u96 Z1658 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R Z7323 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3619⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5621,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1954,Z6608,Z1954,Z1954⟩,⟨(R Z2810 u51 51),(R (R Z7424 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3856⟩⟩,⟨⟨⟨Z281,Z5047,Z281,Z281⟩,⟨Z1329,Z5853,Z1329,Z1329⟩,⟨Z2180,Z7098,Z2180,Z2180⟩,⟨Z3105,(R (R Z7636 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z501,Z5185,Z501,Z501⟩,⟨(R u32 Z1520 32),(R (R Z6188 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,Z7218,Z2330,Z2330⟩,⟨Z3420,Z7804,Z3420,Z3420⟩⟩,⟨⟨Z721,Z5441,Z721,Z721⟩,⟨(R u3 Z1772 3),(R (R Z6458 u21 21) u85 85),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2482 112),(R Z7344 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3668⟩,⟨⟨(R u68 Z1023 68),Z5692,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2014,Z6696,Z2014,Z2014⟩,⟨(R Z2887 u118 118),Z7462,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1180,Z5744,Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7514,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z5077,Z330,Z330⟩,⟨Z1404,Z5914,Z1404,Z1404⟩,⟨Z2229,Z7136,Z2229,Z2229⟩,⟨Z3228,(R (R Z7659 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z565,Z5260,Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z6264 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7262,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨Z777,Z5498,Z777,Z777⟩,⟨(R u68 Z1854 68),(R (R Z6491 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7374 u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4898,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u32 Z1219 32),Z5788,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7051,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7571 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z386 68),Z5125,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1444 96),Z6074,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7174 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7683 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z648,Z5298,Z648,Z648⟩,⟨(R u96 Z1645 96),Z6328,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z7305 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3560⟩,⟨⟨Z926,Z5566,Z926,Z926⟩,⟨(R (R Z1920 u97 97) u117 117),Z6568,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u54 Z2754 54),Z7407,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4957,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1281,Z5816,Z1281,Z1281⟩,⟨Z2154,Z7079,Z2154,Z2154⟩,⟨Z3067,Z7606,Z3067,Z3067⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5156,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1490 u21 21),Z6154,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2308,Z7198,Z2308,Z2308⟩,⟨Z3372,Z7765,Z3372,Z3372⟩⟩,⟨⟨Z677,Z5395,Z677,Z677⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6422,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z7331 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3637⟩,⟨⟨Z991,Z5628,Z991,Z991⟩,⟨(R Z1971 u118 118),Z6628,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2823,(R (R Z7428 u21 21) u85 85),Z2823,Z2823⟩,Z3861⟩⟩,⟨⟨⟨Z288,Z5057,Z288,Z288⟩,⟨Z1343,Z5858,Z1343,Z1343⟩,⟨Z2185,Z7104,Z2185,Z2185⟩,⟨Z3121,(R (R Z7641 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z505,Z5192,Z505,Z505⟩,⟨(R u32 Z1531 32),Z6202,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z7223,Z2338,Z2338⟩,⟨Z3432,Z7816,Z3432,Z3432⟩⟩,⟨⟨Z736,Z5455,Z736,Z736⟩,⟨Z1796,(R (R Z6463 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z7349 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3697⟩,⟨⟨(R u68 Z1031 68),Z5706,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2018,Z6708,Z2018,Z2018⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7485,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5748,Z1193,Z1193⟩,⟨(R u112 Z2064 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2979 121),Z7535,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z346,Z5097,Z346,Z346⟩,⟨(R Z1410 u75 75),Z5942,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2238 u75 75),Z7144,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3235,(R (R Z7664 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R Z614 u75 75),Z5264,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1603 96),(R Z6272 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z7279,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5503,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1864 68),Z6512,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7379 u75 75),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4904,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1235 96),Z5797,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2116,Z2116⟩,⟨(R u121 Z3028 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z441 65),Z5137,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1451 96),Z6104,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z7178 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7687 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z653,Z5306,Z653,Z653⟩,⟨(R u96 Z1649 96),Z6344,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z7309 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5583,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u54 Z1927 54),Z6580,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2787,Z7414,Z2787,Z2787⟩,Z3831⟩⟩,⟨⟨⟨Z262,Z4996,Z262,Z262⟩,⟨(R u121 Z1299 121),Z5834,(R u121 Z1299 121),(R u121 Z1299 121)⟩,⟨Z2159,Z7086,Z2159,Z2159⟩,⟨Z3078,Z7612,Z3078,Z3078⟩⟩,⟨⟨Z488,Z5163,Z488,Z488⟩,⟨Z1511,Z6162,Z1511,Z1511⟩,⟨Z2313,Z7206,Z2313,Z2313⟩,⟨Z3393,Z7781,Z3393,Z3393⟩⟩,⟨⟨Z690,Z5414,Z690,Z690⟩,⟨Z1751,Z6444,Z1751,Z1751⟩,⟨(R u112 Z2473 112),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3649⟩,⟨⟨(R Z1014 u4 4),Z5649,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1989,Z6644,Z1989,Z1989⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7433 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3866⟩⟩,⟨⟨⟨Z294,Z5061,Z294,Z294⟩,⟨Z1355,Z5863,Z1355,Z1355⟩,⟨Z2189,(R (R Z7109 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3158,(R (R Z7645 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z510,Z5213,Z510,Z510⟩,⟨(R u32 Z1535 32),Z6224,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R (R Z7227 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3437,Z7838,Z3437,Z3437⟩⟩,⟨⟨Z740,Z5473,Z740,Z740⟩,⟨Z1818,(R (R Z6467 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2646,(R Z7354 u75 75),Z2646,Z2646⟩,Z3704⟩,⟨⟨Z1133,Z5721,Z1133,Z1133⟩,⟨Z2023,(R (R Z6905 u21 21) u85 85),Z2023,Z2023⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7498,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4812,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1198 u85 85),Z5757,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),Z7038,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,Z7539,Z2988,Z2988⟩⟩,⟨⟨(R Z351 u67 67),Z5103,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z6032,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z7150,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3259,(R (R Z7669 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z628,Z5272,Z628,Z628⟩,⟨(R u96 Z1607 96),(R Z6288 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5507,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6534,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),(R Z7394 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4916,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5805,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u121 Z2128 121),(R Z7060 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),Z7589,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z455 u75 75),Z5142,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u96 Z1458 96),Z6118,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z7184 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,Z7704,Z3326,Z3326⟩⟩,⟨⟨Z665,Z5323,Z665,Z665⟩,⟨(R u96 Z1654 96),Z6374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R Z7316 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R u3 Z944 3),Z5597,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u54 Z1934 54),Z6600,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2797,Z7420,Z2797,Z2797⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5022,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1316,Z5841,Z1316,Z1316⟩,⟨Z2169,Z7094,Z2169,Z2169⟩,⟨Z3099,Z7627,Z3099,Z3099⟩⟩,⟨⟨Z495,Z5177,Z495,Z495⟩,⟨(R Z1516 u85 85),Z6176,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,Z7213,Z2319,Z2319⟩,⟨Z3399,Z7796,Z3399,Z3399⟩⟩,⟨⟨Z702,Z5430,Z702,Z702⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6452 u21 21) u85 85),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3660⟩,⟨⟨(R u68 Z1018 68),Z5671,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2002,Z6664,Z2002,Z2002⟩,⟨(R u54 Z2841 54),Z7453,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3873⟩⟩,⟨⟨⟨Z298,Z5065,Z298,Z298⟩,⟨Z1371,Z5867,Z1371,Z1371⟩,⟨Z2203,(R (R Z7114 u21 21) u85 85),Z2203,Z2203⟩,⟨(R u54 Z3167 54),(R (R Z7650 u21 21) u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z519,Z5230,Z519,Z519⟩,⟨(R u32 Z1573 32),(R Z6236 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,(R (R Z7231 u21 21) u85 85),Z2346,Z2346⟩,Z3447⟩,⟨⟨Z747,Z5477,Z747,Z747⟩,⟨(R Z1843 u4 4),(R (R Z6477 u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7360 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3719⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5730,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2028,(R (R Z6947 u21 21) u85 85),Z2028,Z2028⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7503 u21 21) u85 85),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4750,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1167,Z5741,Z1167,Z1167⟩,⟨(R u48 Z2044 48),(R (R Z6971 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R (R Z7510 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z310,Z5070,Z310,Z310⟩,⟨Z1388,Z5872,Z1388,Z1388⟩,⟨Z2212,Z7120,Z2212,Z2212⟩,⟨(R Z3210 u118 118),(R (R Z7656 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z531,Z5257,Z531,Z531⟩,⟨(R u32 Z1579 32),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z7242,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨(R Z773 u75 75),Z5486,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u68 Z1848 68),(R (R Z6488 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,(R Z7370 u75 75),Z2674,Z2674⟩,Z3758⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4875,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1212 32),Z5779,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z7046,Z2084,Z2084⟩,⟨Z3006,(R (R Z7568 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R Z378 u4 4),Z5120,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1431 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z7170,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7676 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z645,Z5284,Z645,Z645⟩,⟨(R u32 Z1642 32),Z6312,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R Z7300 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3553⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5557,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1906,Z6556,Z1906,Z1906⟩,⟨(R u54 Z2748 54),Z7400,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4934,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5813,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z7068,Z2144,Z2144⟩,⟨Z3055,Z7602,Z3055,Z3055⟩⟩,⟨⟨Z478,Z5147,Z478,Z478⟩,⟨Z1485,Z6130,Z1485,Z1485⟩,⟨Z2305,Z7189,Z2305,Z2305⟩,⟨Z3337,Z7717,Z3337,Z3337⟩⟩,⟨⟨Z670,Z5386,Z670,Z670⟩,⟨Z1712,(R (R Z6402 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z7324 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5623,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1955,Z6616,Z1955,Z1955⟩,⟨(R Z2813 u51 51),(R (R Z7425 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3858⟩⟩,⟨⟨⟨Z282,Z5050,Z282,Z282⟩,⟨Z1333,Z5855,Z1333,Z1333⟩,⟨Z2182,Z7099,Z2182,Z2182⟩,⟨Z3108,(R (R Z7637 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z502,Z5186,Z502,Z502⟩,⟨(R u32 Z1521 32),Z6192,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,Z7219,Z2332,Z2332⟩,⟨Z3424,Z7807,Z3424,Z3424⟩⟩,⟨⟨Z723,Z5442,Z723,Z723⟩,⟨(R u3 Z1774 3),(R (R Z6460 u21 21) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2483 112),(R Z7345 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3670⟩,⟨⟨Z1024,Z5697,Z1024,Z1024⟩,⟨Z2015,Z6698,Z2015,Z2015⟩,⟨(R Z2890 u118 118),Z7464,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4767,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1181,Z5745,Z1181,Z1181⟩,⟨(R u48 Z2050 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7523,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z335,Z5083,Z335,Z335⟩,⟨(R Z1407 u75 75),Z5922,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2232,Z7139,Z2232,Z2232⟩,⟨Z3232,(R (R Z7660 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨Z588,Z5261,Z588,Z588⟩,⟨(R u96 Z1599 96),(R Z6266 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7264,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5499,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1856,(R (R Z6492 u21 21) u85 85),Z1856,Z1856⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7375 u75 75),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4900,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u32 Z1221 32),Z5792,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7053 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7572 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z5127,Z403,Z403⟩,⟨(R u96 Z1445 96),Z6076,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7175 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7684 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z650,Z5303,Z650,Z650⟩,⟨(R u96 Z1646 96),Z6336,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z7306 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3561⟩,⟨⟨(R Z930 u81 81),Z5579,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6571,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7411 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4962,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,Z5819,Z1283,Z1283⟩,⟨Z2155,Z7082,Z2155,Z2155⟩,⟨Z3068,Z7608,Z3068,Z3068⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5158,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1498,Z6156,Z1498,Z1498⟩,⟨Z2310,Z7202,Z2310,Z2310⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z678,Z5408,Z678,Z678⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6428,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3639⟩,⟨⟨Z993,Z5634,Z993,Z993⟩,⟨(R Z1974 u118 118),Z6630,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2833,(R (R Z7430 u21 21) u85 85),Z2833,Z2833⟩,Z3862⟩⟩,⟨⟨⟨Z289,Z5058,Z289,Z289⟩,⟨Z1350,Z5859,Z1350,Z1350⟩,⟨Z2186,Z7106,Z2186,Z2186⟩,⟨(R Z3130 u57 57),(R (R Z7642 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z506,Z5197,Z506,Z506⟩,⟨(R u32 Z1532 32),Z6208,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z7224,Z2339,Z2339⟩,⟨Z3433,Z7817,Z3433,Z3433⟩⟩,⟨⟨Z737,Z5459,Z737,Z737⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6464 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7351 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3699⟩,⟨⟨Z1037,Z5707,Z1037,Z1037⟩,⟨Z2019,Z6710,Z2019,Z2019⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7489 u21 21) u85 85),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4779,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u85 85),Z5749,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z6985,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2982 121),Z7536,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z347 u67 67),Z5098,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1411 u75 75),Z5946,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2239 u75 75),Z7145,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3236,(R (R Z7665 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z618,Z5265,Z618,Z618⟩,⟨(R u96 Z1604 96),(R Z6278 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z7289,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3509⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5504,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1865,Z6524,Z1865,Z1865⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7380 u75 75),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3767⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4906,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1236 96),Z5798,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u121 Z2121 121),(R Z7057 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3031,(R (R Z7577 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z449 65),Z5139,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1452 96),(R Z6106 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z7180 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,Z7690,Z3318,Z3318⟩⟩,⟨⟨Z654,Z5307,Z654,Z654⟩,⟨(R u96 Z1650 96),Z6348,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z7310 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3594⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5584,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u54 Z1930 54),Z6592,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2789,Z7415,Z2789,Z2789⟩,Z3832⟩⟩,⟨⟨⟨Z263,Z5001,Z263,Z263⟩,⟨Z1307,Z5835,Z1307,Z1307⟩,⟨Z2162,Z7087,Z2162,Z2162⟩,⟨Z3080,Z7614,Z3080,Z3080⟩⟩,⟨⟨Z489,Z5164,Z489,Z489⟩,⟨(R Z1513 u85 85),Z6166,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2314,Z7207,Z2314,Z2314⟩,⟨Z3394,Z7792,Z3394,Z3394⟩⟩,⟨⟨Z694,Z5417,Z694,Z694⟩,⟨Z1753,Z6446,Z1753,Z1753⟩,⟨(R u112 Z2474 112),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3654⟩,⟨⟨(R Z1015 u4 4),Z5652,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,⟨(R Z2838 u115 115),Z7438,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨Z295,Z5062,Z295,Z295⟩,⟨Z1356,Z5864,Z1356,Z1356⟩,⟨Z2191,(R (R Z7110 u21 21) u85 85),Z2191,Z2191⟩,⟨(R u54 Z3163 54),(R (R Z7646 u21 21) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z511,Z5217,Z511,Z511⟩,⟨(R u96 Z1548 96),Z6228,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2343,(R (R Z7228 u21 21) u85 85),Z2343,Z2343⟩,⟨Z3439,Z7851,Z3439,Z3439⟩⟩,⟨⟨Z741,Z5474,Z741,Z741⟩,⟨Z1821,(R (R Z6468 u21 21) u85 85),Z1821,Z1821⟩,⟨Z2647,(R Z7355 u75 75),Z2647,Z2647⟩,Z3706⟩,⟨⟨Z1138,Z5723,Z1138,Z1138⟩,⟨Z2024,(R (R (R Z6920 u21 21) u75 75) u85 85),Z2024,Z2024⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7499,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4831,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1199,Z5758,Z1199,Z1199⟩,⟨(R u112 Z2073 112),Z7039,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩,⟨⟨(R Z352 u67 67),Z5104,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z6036,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z7151,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3260,(R (R Z7670 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z634,Z5278,Z634,Z634⟩,⟨(R u32 Z1628 32),(R Z6290 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R Z7296 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3515⟩,⟨⟨Z883,Z5508,Z883,Z883⟩,⟨(R (R Z1896 u5 5) u33 33),Z6536,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2736 54),(R Z7396 u75 75),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3774⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4920,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u96 Z1245 96),Z5807,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2131 u97 97),(R Z7061 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u121 Z3041 121),Z7590,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z459,Z5143,Z459,Z459⟩,⟨Z1466,Z6120,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z7185 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,Z7705,Z3328,Z3328⟩⟩,⟨⟨Z666,Z5362,Z666,Z666⟩,⟨(R u96 Z1655 96),Z6380,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R Z7319 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨Z967,Z5603,Z967,Z967⟩,⟨(R u54 Z1936 54),Z6602,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2807,Z7421,Z2807,Z2807⟩,Z3852⟩⟩,⟨⟨⟨Z275,Z5025,Z275,Z275⟩,⟨Z1317,Z5846,Z1317,Z1317⟩,⟨Z2172,(R (R Z7095 u21 21) u85 85),Z2172,Z2172⟩,⟨Z3101,(R (R Z7633 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z497,Z5178,Z497,Z497⟩,⟨(R Z1517 u85 85),Z6178,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2326,Z7214,Z2326,Z2326⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩,⟨⟨Z703,Z5434,Z703,Z703⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6453 u21 21) u85 85),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3661⟩,⟨⟨Z1019,Z5673,Z1019,Z1019⟩,⟨Z2004,Z6668,Z2004,Z2004⟩,⟨(R u54 Z2852 54),Z7454,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3874⟩⟩,⟨⟨⟨Z299,Z5066,Z299,Z299⟩,⟨Z1374,Z5868,Z1374,Z1374⟩,⟨Z2204,(R (R Z7115 u21 21) u85 85),Z2204,Z2204⟩,⟨(R u54 Z3175 54),(R (R Z7651 u21 21) u85 85),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u3 Z520 3),Z5236,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1574 32),(R Z6240 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,(R (R Z7234 u21 21) u85 85),Z2347,Z2347⟩,Z3449⟩,⟨⟨Z748,Z5478,Z748,Z748⟩,⟨(R Z1844 u4 4),(R (R Z6480 u21 21) u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7361 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3724⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5732,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),Z6950,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2939 113) 121),(R (R Z7504 u21 21) u85 85),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28934 ok28934)
