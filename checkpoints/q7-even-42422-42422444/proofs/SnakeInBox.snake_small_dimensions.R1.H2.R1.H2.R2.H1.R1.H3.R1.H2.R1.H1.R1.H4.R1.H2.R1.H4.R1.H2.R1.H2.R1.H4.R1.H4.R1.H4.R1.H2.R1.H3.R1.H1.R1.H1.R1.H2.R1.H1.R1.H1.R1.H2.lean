import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759151089598488) (lf 115454224138266) (lf 57349)) (node (lf 89462576903014139050622984) (lf 7600959357463881646096) (lf 9224480033421971603530) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 9371765740242601426990) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204713140443) (lf 1107962482066227212) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1155085) (lf 900827139132686376) (lf 130849265991716) (lf 1155085)) (node (lf 16174686353) (lf 7527172385566955733016) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 9298122900026426048596) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260687) (lf 891790796242862094) (lf 3260687) (lf 3260687))) (node (node (lf 5570224147) (lf 1080962877555081268) (lf 108856349327398) (lf 5570224147)) (node (lf 12416524441) (lf 7379472335485979164702) (lf 12416524441) (lf 12416524441)) (node (lf 663585) (lf 111055640870945) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 81367216193556) (lf 3326259) (lf 3326259))) (node (node (lf 50029859676187) (lf 981902379597906006) (lf 1108016358136594482) (lf 50029859676187)) (node (lf 1056817) (lf 7822320299542938452008) (lf 1056817) (lf 1056817)) (node (lf 132507192107185) (lf 909801896485879816) (lf 132507192107185) (lf 132507192107185)) (node (lf 3482023) (lf 891795194289356822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 783715955829489692) (lf 108856349179930) (lf 4630585349)) (node (lf 3288703013) (lf 9371648634557661675544) (lf 3288703013) (lf 3288703013)) (node (lf 12322920481182758518798) (lf 7379517383576880857140) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139105067245757) (lf 1107962482066489356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 112710479126669) (lf 810742501865848876) (lf 6979878948) (lf 112710479126669)) (node (lf 33538661720085) (lf 6862900449926877265948) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 76970377617420) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326231) (lf 945833992576860174) (lf 3326231) (lf 3326231))) (node (node (lf 83418980732527781374738436) (lf 1080963977066709046) (lf 1126010965704917030) (lf 83418980732527781374738436)) (node (lf 16778772667) (lf 6863008537417445982238) (lf 16778772667) (lf 16778772667)) (node (lf 565285) (lf 130849266532385) (lf 565285) (lf 565285)) (node (lf 3293509) (lf 1071938082556919828) (lf 3293509) (lf 3293509))) (node (node (lf 51129237069845) (lf 6346364587667236257808) (lf 1126010965704917060) (lf 51129237069845)) (node (lf 46734143692805) (lf 9372026945722454507560) (lf 46734143692805) (lf 46734143692805)) (node (lf 68727329169461) (lf 74771354501128) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342715) (lf 1098960780235423766) (lf 3342715) (lf 3342715)))) (node (node (node (lf 4765048839) (lf 878296495940796446) (lf 135247849619482) (lf 4765048839)) (node (lf 3154436111) (lf 7822176175558769311768) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 9371873829932193398836) (lf 5436448841) (lf 5436448841)) (node (lf 17114816751) (lf 675618012786769934) (lf 17114816751) (lf 17114816751))) (node (node (lf 81605370723237347941498886) (lf 1144008874291871788) (lf 1071967769371164708) (lf 81605370723237347941498886)) (node (lf 34638307680279) (lf 9371720694350722990108) (lf 34638307680279) (lf 34638307680279)) (node (lf 67626072694811) (lf 945837291111456788) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359007) (lf 9002956941965119864846) (lf 3359007) (lf 3359007))) (node (node (lf 47830836387863) (lf 918844288233209928) (lf 111055641018418) (lf 47830836387863)) (node (lf 12685058221) (lf 9298122870339612098590) (lf 12685058221) (lf 12685058221)) (node (lf 68726792233005) (lf 666607513386516488) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1071938082557165588) (lf 3457357) (lf 3457357))) (node (node (lf 104464276177038) (lf 6862900443329807499280) (lf 1108019656671526980) (lf 104464276177038)) (node (lf 1035941177416278210) (lf 7379517379178834346028) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1684415537855774774) (lf 1125974681821151240) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 878285499884830736) (lf 1071939182068793366) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 900812294652559497) (lf 981874339568369694) (lf 130849266532378) (lf 900812294652559497)) (node (lf 7583703087) (lf 7600842268271616311320) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 9371900852629469298742) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 1098956382188814350) (lf 3285391) (lf 3285391))) (node (node (lf 82209907429036952849072140) (lf 1144009973803499566) (lf 1126029657402867748) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 9298086840443081441308) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 3355738145) (lf 8389369933) (lf 8389369933)) (node (lf 3162411) (lf 675621311321653268) (lf 3162411) (lf 3162411))) (node (node (lf 100615985488019) (lf 981896882039767116) (lf 111057654333490) (lf 100615985488019)) (node (lf 12819325111) (lf 9371729708147047514152) (lf 12819325111) (lf 12819325111)) (node (lf 1648386740299874350) (lf 7305586267904576503816) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3318163) (lf 9224470996535902896148) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 9371720687753653223440) (lf 9224444002425929318470) (lf 30239724216359)) (node (lf 1646728) (lf 8043699245025388494892) (lf 1646728) (lf 1646728)) (node (lf 113643749955258445950812216) (lf 675616914483101708) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 981874338628845584) (lf 1071939182069088278) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 155655) (lf 918823944382414872) (lf 135247849357338) (lf 155655)) (node (lf 12349472937) (lf 9298059812248247402512) (lf 9003083080138081812562) (lf 12349472937)) (node (lf 100344827939109294114897932) (lf 9371846805035894243374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144052860663513306) (lf 909804095509151756) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 42334217707533) (lf 954855490918711336) (lf 4563812388) (lf 42334217707533)) (node (lf 1378131176279400466) (lf 9371846792941266337816) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 65426780905495) (lf 9372081028500401651824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408145) (lf 1071934784022036494) (lf 3408145) (lf 3408145))) (node (node (lf 10134659219) (lf 1144021519816441908) (lf 130849266237478) (lf 10134659219)) (node (lf 4094124059) (lf 7895981169550786134046) (lf 4094124059) (lf 4094124059)) (node (lf 1892515) (lf 115454224400417) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 945837291111481364) (lf 3424567) (lf 3424567))) (node (node (lf 32437673615371) (lf 1135024766928781398) (lf 945864778902454340) (lf 32437673615371)) (node (lf 1564849) (lf 7822338313941447966760) (lf 1564849) (lf 1564849)) (node (lf 16175169712) (lf 1071931485487136776) (lf 16175169712) (lf 16175169712)) (node (lf 3252619) (lf 1071939182068531222) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 129749620244506) (lf 2483200005)) (node (lf 4094009357) (lf 6641539518842936737816) (lf 4094009357) (lf 4094009357)) (node (lf 16040714443) (lf 9371765743541136310324) (lf 16040714443) (lf 16040714443)) (node (lf 139104597409980) (lf 1125976880844701708) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 918820095555379338) (lf 900814494413422636) (lf 135247849619492) (lf 918820095555379338)) (node (lf 93091568025198314593337380) (lf 7822131141761518780444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901719) (lf 78067741761550) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 1107963581578117134) (lf 3473689) (lf 3473689))) (node (node (lf 117108257235091) (lf 900822190994817082) (lf 1108000964973576230) (lf 117108257235091)) (node (lf 4094124061) (lf 9371765731446508404766) (lf 4094124061) (lf 4094124061)) (node (lf 7047028777) (lf 630578721601978376) (lf 7047028777) (lf 7047028777)) (node (lf 3293511) (lf 891794094777843732) (lf 3293511) (lf 3293511))) (node (node (lf 103914386137229) (lf 6862873421732043227152) (lf 1098993765584617540) (lf 103914386137229)) (node (lf 5167947781) (lf 7379481350381815316524) (lf 5167947781) (lf 5167947781)) (node (lf 139104933028021) (lf 74773770420232) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441021) (lf 891795194289471510) (lf 3441021) (lf 3441021)))) (node (node (node (lf 22541666230281) (lf 878300893987373086) (lf 108858631045146) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 6420241640352802766872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416017) (lf 9371783759039157452854) (lf 5436416017) (lf 5436416017)) (node (lf 140204310388927) (lf 675618016410648590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 113809185431691) (lf 837765199141748782) (lf 115455700910116) (lf 113809185431691)) (node (lf 65424633159703) (lf 9371729701549977747484) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569931) (lf 82467935756310) (lf 14698569931) (lf 14698569931)) (node (lf 3490079) (lf 1071934784022577166) (lf 3490079) (lf 3490079))) (node (node (lf 30238650327047) (lf 963880284506996808) (lf 134148203774002) (lf 30238650327047)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 139104127393965) (lf 666607516205088776) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195219) (lf 7748524305053594992660) (lf 3195219) (lf 3195219))) (node (node (lf 270353) (lf 6420223621556246741008) (lf 8781560015069509140550) (lf 270353)) (node (lf 44535120453701) (lf 9371765739143089799212) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204444672215) (lf 9224281838754483224584) (lf 140204444672215) (lf 140204444672215)) (node (lf 756694357259911184) (lf 7453376400973216923670) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 106507) (lf 1134996726899245086) (lf 1099009158747635738) (lf 106507)) (node (lf 3288670225) (lf 9371729699350954491928) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 7822338331533634011208) (lf 64327135158293) (lf 64327135158293)) (node (lf 3350935) (lf 78068681310222) (lf 3350935) (lf 3350935))) (node (node (lf 97316511015049) (lf 878304193998700596) (lf 1108019656671526948) (lf 97316511015049)) (node (lf 3825639465) (lf 9372080982320913285148) (lf 3825639465) (lf 3825639465)) (node (lf 1794255) (lf 111055640756257) (lf 1794255) (lf 1794255)) (node (lf 3309867) (lf 7748308132271480815636) (lf 3309867) (lf 3309867))) (node (node (lf 963870386419851410) (lf 981897979403911246) (lf 115455700910130) (lf 963870386419851410)) (node (lf 12819292335) (lf 7822230227550390878248) (lf 12819292335) (lf 12819292335)) (node (lf 140203907735727) (lf 9002686722688942260232) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473761) (lf 82467935698966) (lf 3473761) (lf 3473761))) (node (node (lf 1324087980348211239) (lf 7527055287578597376016) (lf 8781596046065551425610) (lf 1324087980348211239)) (node (lf 1486237360290627659) (lf 9150539918246993887276) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905708437688) (lf 76969169600524) (lf 136905708437688) (lf 136905708437688)) (node (lf 734173610880778264) (lf 9076861016248450646038) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 1335435) (lf 981874339165716504) (lf 111055640772634) (lf 1335435)) (node (lf 3154485259) (lf 5829873772398985314328) (lf 1071986461069115496) (lf 3154485259)) (node (lf 129756131049612) (lf 9371873826633658515502) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144052310303523002) (lf 76972793675788) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 81000833945388945089052676) (lf 981877088682983464) (lf 6979731492) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 9371900836136794882072) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650899) (lf 74775448289288) (lf 16577650899) (lf 16577650899)) (node (lf 3522833) (lf 891790796242960398) (lf 3522833) (lf 3522833))) (node (node (lf 1220629) (lf 918834390481076278) (lf 945864778902454310) (lf 1220629)) (node (lf 8254873651) (lf 7527055295275178770462) (lf 8254873651) (lf 8254873651)) (node (lf 893033) (lf 130850541649988) (lf 893033) (lf 893033)) (node (lf 3350935) (lf 1098959680723779604) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707979) (lf 1144034165206794330) (lf 1098987168514752580) (lf 50031738707979)) (node (lf 104466222612656) (lf 7822347321140702724136) (lf 104466222612656) (lf 104466222612656)) (node (lf 16846348531) (lf 74770146443272) (lf 16846348531) (lf 16846348531)) (node (lf 3449251) (lf 82466727837718) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 963859940924637212) (lf 137447141163034) (lf 1543577607)) (node (lf 103365905588364) (lf 7895918115857467949080) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893165199) (lf 7527172400960118521908) (lf 13893165199) (lf 13893165199)) (node (lf 14093889002893577470062) (lf 666610813532012558) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 1171471) (lf 927836092177694764) (lf 108858631045156) (lf 1171471)) (node (lf 134153036562613) (lf 9297870667660967264284) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385241) (lf 78073983172622) (lf 5973385241) (lf 5973385241)) (node (lf 3277083) (lf 9076689875064563744782) (lf 3277083) (lf 3277083))) (node (node (lf 117110136316053) (lf 963872585778118714) (lf 137447141605414) (lf 117110136316053)) (node (lf 8389107765) (lf 9297996769550045495326) (lf 8389107765) (lf 8389107765)) (node (lf 66527500509225) (lf 639585916427550728) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 1062930883168059412) (lf 3490121) (lf 3490121))) (node (node (lf 103364630315148) (lf 7822104113566684741648) (lf 130849266532420) (lf 103364630315148)) (node (lf 47834058006599) (lf 6715425585324827770924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117027414004367540) (lf 1125974681821003784) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3359103) (lf 1062931982679687190) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 900809546275553310) (lf 1098989367538040858) (lf 79791760605864921497911300)) (node (lf 130854635831471) (lf 7527046284777389129752) (lf 130854635831471) (lf 130854635831471)) (node (lf 1522263958689046546) (lf 9371846809433940754486) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1056893) (lf 78067741704206) (lf 1056893) (lf 1056893))) (node (node (lf 113811198828687) (lf 927837191689322542) (lf 1126015363751493668) (lf 113811198828687)) (node (lf 135802505322647) (lf 7822230220953321111580) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453652033738) (lf 1107967980363235350) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211559) (lf 8781713106670514438158) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279848181778) (lf 1135017068199903304) (lf 945864778902454322) (lf 84023517546408279848181778)) (node (lf 4228341791) (lf 7822194198753371848744) (lf 4228341791) (lf 4228341791)) (node (lf 138554371571884) (lf 9002677715489687502856) (lf 138554371571884) (lf 138554371571884)) (node (lf 3342675) (lf 909808495569223700) (lf 3342675) (lf 3342675))) (node (node (lf 29139809902597) (lf 7600815242275805528080) (lf 9076743949046417866822) (lf 29139809902597)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775308983) (lf 1107960283043528712) (lf 136905775308983) (lf 136905775308983)) (node (lf 819744752043212816) (lf 909809595080851478) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 5033287691) (lf 783718705078321192) (lf 1126035154961088538) (lf 5033287691)) (node (lf 11879702697) (lf 7822230218754297856024) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 9371900862525073948744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3514795) (lf 945833992576598030) (lf 3514795) (lf 3514795))) (node (node (lf 96766755176584) (lf 918841538447507508) (lf 108856349179942) (lf 96766755176584)) (node (lf 8120639513) (lf 6715371534432717832222) (lf 8120639513) (lf 8120639513)) (node (lf 2089175) (lf 4563714081) (lf 2089175) (lf 2089175)) (node (lf 3440941) (lf 81366276587540) (lf 3440941) (lf 3440941))) (node (node (lf 84628054252200188107210760) (lf 1144027565989544014) (lf 1108000964973576242) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 7527091329569755938856) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788341934) (lf 74769341038600) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3211631) (lf 82470351618070) (lf 3211631) (lf 3211631))) (node (node (lf 1384489) (lf 7379508356586416799760) (lf 1098989367538286666) (lf 1384489)) (node (lf 981897982156300482) (lf 9298276000423524368428) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056315) (lf 76969169682444) (lf 2056315) (lf 2056315)) (node (lf 774708756306296856) (lf 9224443976037650251798) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 106663500726410) (lf 734173611149213724) (lf 134148203528218) (lf 106663500726410)) (node (lf 163830319906826) (lf 6862891440528599253016) (lf 1108019656671527016) (lf 163830319906826)) (node (lf 61028197556295) (lf 9298122879135705120814) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792889672658288700) (lf 909804095509397516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95118293049483) (lf 1134999476013858856) (lf 137447141163044) (lf 95118293049483)) (node (lf 64325524299827) (lf 6198817663272125448220) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164759) (lf 666609712879534092) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211543) (lf 1071934784022134798) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 963870386754863158) (lf 945866977925742630) (lf 46732801155093)) (node (lf 12752224443) (lf 6862999530218191224862) (lf 12752224443) (lf 12752224443)) (node (lf 892997) (lf 111057654333473) (lf 892997) (lf 892997)) (node (lf 3473729) (lf 81368424169492) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897410068490) (lf 1144052854756982908) (lf 111057654333508) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 8043735271623384268840) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727597867093) (lf 74773770321928) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 945838390623125526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 1144003926019784732) (lf 6979878938) (lf 2617368583)) (node (lf 1433647) (lf 6641584554839210524696) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 9371846808334429126708) (lf 5436465229) (lf 5436465229)) (node (lf 14093889002893308969022) (lf 9002677718788222386190) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 25840603750407) (lf 981879287706239020) (lf 1107994367903711268) (lf 25840603750407)) (node (lf 31339772796967) (lf 6420241642551826022428) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1071934784021995534) (lf 51133398278219) (lf 51133398278219)) (node (lf 3391773) (lf 9076707889463073259534) (lf 3391773) (lf 3391773))) (node (node (lf 954862087250813074) (lf 1116994973108994106) (lf 1108016358136594470) (lf 954862087250813074)) (node (lf 12685107381) (lf 9371873817837565493278) (lf 12685107381) (lf 12685107381)) (node (lf 68727060930637) (lf 639585920856735752) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260747) (lf 891794094777991188) (lf 3260747) (lf 3260747))) (node (node (lf 10551816850933027127310) (lf 6198817656675055681552) (lf 1108015258624950340) (lf 10551816850933027127310)) (node (lf 1468216364308684806) (lf 7822230229749414133804) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 69827109511223) (lf 74773770567688) (lf 69827109511223) (lf 69827109511223)) (node (lf 3473791) (lf 891795194289618966) (lf 3473791) (lf 3473791)))) (node (node (node (lf 92369178460297) (lf 954852741804097566) (lf 1098993765584617498) (lf 92369178460297)) (node (lf 1450033) (lf 6715398552731947221016) (lf 1450033) (lf 1450033)) (node (lf 8929206034056162730178) (lf 9298086854736732602422) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3195139) (lf 891790796242763790) (lf 3195139) (lf 3195139))) (node (node (lf 927837191354318991) (lf 981891932828155950) (lf 135247849914404) (lf 927837191354318991)) (node (lf 135252279746710) (lf 9297978754052024352796) (lf 135252279746710) (lf 135252279746710)) (node (lf 6241869853) (lf 108856349040666) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 9224480000436622770190) (lf 3326247) (lf 3326247))) (node (node (lf 100615582834835) (lf 954875282128011340) (lf 1098987168514752562) (lf 100615582834835)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 62129856700463) (lf 675614713312362504) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424599) (lf 9002956945263654748180) (lf 3424599) (lf 3424599))) (node (node (lf 3557138469) (lf 6715389541134645952528) (lf 1098987168515031110) (lf 3557138469)) (node (lf 1646790) (lf 9371846803936382615596) (lf 1646790) (lf 1646790)) (node (lf 9150697582724241866934) (lf 8781289767206029213708) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 918823943845543952) (lf 9224281846451064619030) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 9597722763) (lf 878301994170105896) (lf 111055640772644) (lf 9597722763)) (node (lf 11879686289) (lf 7527091320773662916632) (lf 11879686289) (lf 11879686289)) (node (lf 134154714497172) (lf 9298122896727891165262) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195149) (lf 1107963581577854990) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 963869287243235380) (lf 129749620244518) (lf 3422724115)) (node (lf 16711622839) (lf 9297915704756752678942) (lf 16711622839) (lf 16711622839)) (node (lf 2089119) (lf 6979633185) (lf 2089119) (lf 2089119)) (node (lf 3195187) (lf 909808493555564564) (lf 3195187) (lf 3195187))) (node (node (lf 101165338640532) (lf 981901280086278228) (lf 134148204068914) (lf 101165338640532)) (node (lf 466993) (lf 9371765736944066543656) (lf 466993) (lf 466993)) (node (lf 62129856946281) (lf 74769341120520) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342703) (lf 1125982378402201622) (lf 3342703) (lf 3342703))) (node (node (lf 57727112241189) (lf 7527091316375616405520) (lf 9076870052035007725642) (lf 57727112241189)) (node (lf 1679437) (lf 9371756733043346669614) (lf 1679437) (lf 1679437)) (node (lf 69827243499579) (lf 76972793561100) (lf 69827243499579) (lf 69827243499579)) (node (lf 810737553325326360) (lf 3355738138) (lf 810737553325326360) (lf 810737553325326360)))))) (node (node (node (node (node (lf 90117) (lf 878304192119652376) (lf 6979616794) (lf 90117)) (node (lf 89464347826477860678582280) (lf 7822320286348798918672) (lf 1071972167417921618) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 7527172397661583638574) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204713140411) (lf 1125976880844144652) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 24740152582155) (lf 918826693899681832) (lf 134148203528228) (lf 24740152582155)) (node (lf 32439284441139) (lf 7600959361861928157208) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 9372026969911710318676) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293455) (lf 909805195020779534) (lf 3293455) (lf 3293455))) (node (node (lf 3422773267) (lf 1116991674574110772) (lf 111055641018406) (lf 3422773267)) (node (lf 16711622825) (lf 7527046288075924013086) (lf 16711622825) (lf 16711622825)) (node (lf 12987084339227268874272) (lf 115454224252961) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3391797) (lf 81368424153108) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 1080981569252753494) (lf 1108019656671526962) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 7896107275837910876200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16175186156) (lf 945830694041714696) (lf 16175186156) (lf 16175186156)) (node (lf 3506545) (lf 909809593067274262) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 810737553593761820) (lf 111055640870938) (lf 1409392645)) (node (lf 4094009381) (lf 6198817661073102192664) (lf 4094009381) (lf 4094009381)) (node (lf 13893198023) (lf 7527091336166825705524) (lf 13893198023) (lf 13893198023)) (node (lf 139104664527037) (lf 1125976880844406796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 112711552868493) (lf 819749701120606252) (lf 129749620391972) (lf 112711552868493)) (node (lf 64325524299813) (lf 7379409283991684235292) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108003719927611542) (lf 76974471544844) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375385) (lf 78072305451022) (lf 3375385) (lf 3375385))) (node (node (lf 83418980840616371454885892) (lf 1116992774085738550) (lf 115455700910118) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 16577847527) (lf 5460866824533992112136) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 1098959680723795988) (lf 3342661) (lf 3342661))) (node (node (lf 33537050976269) (lf 6420151563962208682000) (lf 115455700910148) (lf 33537050976269)) (node (lf 4899512325) (lf 9372080988917983051816) (lf 4899512325) (lf 4899512325)) (node (lf 7852433461) (lf 891787497708077064) (lf 7852433461) (lf 7852433461)) (node (lf 3375485) (lf 1107967979624382486) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 783715955963707422) (lf 137447141310490) (lf 1122313)) (node (lf 7449468967) (lf 7895963151853741735960) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 9371900851529957670964) (lf 7583965261) (lf 7583965261)) (node (lf 140204578824383) (lf 675618013994729486) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 81605370723245044522893318) (lf 1144021519279570988) (lf 1098989367538040868) (lf 81605370723245044522893318)) (node (lf 30239992635415) (lf 6641611578635998052380) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072629275) (lf 1098959680723755028) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408159) (lf 9076743918260092289038) (lf 3408159) (lf 3408159))) (node (node (lf 47832447000599) (lf 954873083104755784) (lf 115454224400434) (lf 47832447000599)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 139104396091597) (lf 666607514057605128) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490125) (lf 1098959680724041748) (lf 3490125) (lf 3490125))) (node (node (lf 270367) (lf 7526983229984559317008) (lf 1126035154961088580) (lf 270367)) (node (lf 1035945575462789314) (lf 7527091331768779194412) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905775538391) (lf 891787499989942280) (lf 136905775538391) (lf 136905775538391)) (node (lf 734172510832263184) (lf 1098960780235669526) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1138699) (lf 981891931754414110) (lf 134148204068890) (lf 1138699)) (node (lf 3288703017) (lf 7822203197156533583896) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 9372026953419035902006) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293443) (lf 1107963581577773070) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849072136) (lf 819754099167117364) (lf 1099009158747635748) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 7896161312436369653788) (lf 3825655849) (lf 3825655849)) (node (lf 6241755165) (lf 8657453092) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 675621312529612820) (lf 3195179) (lf 3195179))) (node (node (lf 819742003801809042) (lf 1144026466477916236) (lf 1071967769371164722) (lf 819742003801809042)) (node (lf 12819325103) (lf 6715425583125804515368) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735783) (lf 7453160220494521352200) (lf 140203907735783) (lf 140203907735783)) (node (lf 3375457) (lf 82465788215318) (lf 3375457) (lf 3375457))) (node (node (lf 25841275035655) (lf 6641611572038928285712) (lf 9224471024023693590598) (lf 25841275035655)) (node (lf 1663051) (lf 8855355984270085161004) (lf 1663051) (lf 1663051)) (node (lf 113643749955258445145505848) (lf 675616916899020812) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1144003925214478352) (lf 1098960780235964438) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 155659) (lf 927831143637172248) (lf 137447141048346) (lf 155659)) (node (lf 11812544648) (lf 9371846788543219826704) (lf 9076870056433054236754) (lf 11812544648)) (node (lf 130305886871693) (lf 7822338317239982850094) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144052860663513274) (lf 76972793577484) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 42334217674757) (lf 954870334661230632) (lf 108856349179940) (lf 42334217674757)) (node (lf 1378133375302656018) (lf 8855364980474223640600) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 12618104419557713788950) (lf 74769206878216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3440913) (lf 1098956382188912654) (lf 3440913) (lf 3440913))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 134148203773990) (lf 14161191059)) (node (lf 4228341811) (lf 6641611579735509680158) (lf 4228341811) (lf 4228341811)) (node (lf 1990851) (lf 6979878945) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 81370840072212) (lf 3506487) (lf 3506487))) (node (node (lf 50029859659787) (lf 1144031964036055126) (lf 108858631045188) (lf 50029859659787)) (node (lf 1548473) (lf 7896125290236420390952) (lf 1548473) (lf 1548473)) (node (lf 16577896691) (lf 1098953083654012936) (lf 16577896691) (lf 16577896691)) (node (lf 3277175) (lf 1098960780235407382) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630683653) (lf 918823944650850332) (lf 130849266090010) (lf 4630683653)) (node (lf 7315234829) (lf 6862900447727854010392) (lf 7315234829) (lf 7315234829)) (node (lf 13893197967) (lf 7527109350565335220276) (lf 13893197967) (lf 13893197967)) (node (lf 2089087) (lf 8781713105571002810380) (lf 2089087) (lf 2089087))) (node (node (lf 918828891648401546) (lf 900827139401121836) (lf 137447141310500) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 78073982910478) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 1125977980356034574) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 900827140340645946) (lf 1126015363751493670) (lf 99516339626131)) (node (lf 8389107771) (lf 7379535385880762466334) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 5534662808028219293704) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 909808493555761172) (lf 3342663) (lf 3342663))) (node (node (lf 10537304204) (lf 7379382255796850196496) (lf 1108000964973576260) (lf 10537304204)) (node (lf 5704818693) (lf 7527055302971760164908) (lf 5704818693) (lf 5704818693)) (node (lf 136905641074869) (lf 1071931485487251464) (lf 136905641074869) (lf 136905641074869)) (node (lf 3473789) (lf 909809593067388950) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40133852274697) (lf 819744752982736926) (lf 1107994367903711258) (lf 40133852274697)) (node (lf 131403519221903) (lf 6641602569237720039448) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 7527172402059630149686) (lf 7583965201) (lf 7583965201)) (node (lf 17114783935) (lf 8781325797102559870990) (lf 17114783935) (lf 17114783935))) (node (node (lf 96217938927759) (lf 900815593925050414) (lf 1071972167417741348) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 6862999529118679597084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16846119123) (lf 891795194289332246) (lf 16846119123) (lf 16846119123)) (node (lf 3522847) (lf 1098956382189453326) (lf 3522847) (lf 3522847))) (node (node (lf 47830836371463) (lf 981894680869027912) (lf 135247849619506) (lf 47830836371463)) (node (lf 16980091037) (lf 6715389554328785485864) (lf 16980091037) (lf 16980091037)) (node (lf 138554573168844) (lf 7305577260705321746440) (lf 138554573168844) (lf 138554573168844)) (node (lf 3227987) (lf 891794097059708948) (lf 3227987) (lf 3227987))) (node (node (lf 29140078370853) (lf 6641584550441164013584) (lf 9076707920249398837318) (lf 29140078370853)) (node (lf 57729259987013) (lf 7527109346167288709164) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204444672183) (lf 945830695518486536) (lf 140204444672183) (lf 140204444672183)) (node (lf 774708755769425936) (lf 891795196571336726) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 5033271307) (lf 1144003926154002462) (lf 1108016358136594458) (lf 5033271307)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045637) (lf 9371864833728054919240) (lf 64327672045637) (lf 64327672045637)) (node (lf 3416479) (lf 78069889269774) (lf 3416479) (lf 3416479))) (node (node (lf 97316510998665) (lf 900818892459933748) (lf 1126034055449444388) (lf 97316510998665)) (node (lf 3825639449) (lf 6346436652957855711262) (lf 3825639449) (lf 3825639449)) (node (lf 2089179) (lf 6979616801) (lf 2089179) (lf 2089179)) (node (lf 3326251) (lf 675621314945531924) (lf 3326251) (lf 3326251))) (node (node (lf 1253401) (lf 1080977171206242382) (lf 1062964968028782642) (lf 1253401)) (node (lf 12819292319) (lf 7896017203845363302440) (lf 12819292319) (lf 12819292319)) (node (lf 132507191861423) (lf 9076473698983914684424) (lf 132507191861423) (lf 132507191861423)) (node (lf 3490145) (lf 891795194289274902) (lf 3490145) (lf 3490145))) (node (node (lf 1324083581899038726) (lf 7822203192758487072784) (lf 9002956974950468698186) (lf 1324083581899038726)) (node (lf 1486230763086635018) (lf 9298113870836938735660) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136905708437688) (lf 76970377560076) (lf 136905708437688) (lf 136905708437688)) (node (lf 878288798956634136) (lf 9224434968838395494422) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1597579) (lf 1080953530968047640) (lf 115454224154650) (lf 1597579)) (node (lf 3959791627) (lf 6198808653873847435288) (lf 1099009158747635816) (lf 3959791627)) (node (lf 15839371404) (lf 7896161322331974303790) (lf 15839371404) (lf 15839371404)) (node (lf 2072701) (lf 1107962482066341900) (lf 2072701) (lf 2072701))) (node (node (lf 86321394720907) (lf 981891932425502760) (lf 130849266090020) (lf 86321394720907)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134423) (lf 909801896485855240) (lf 14430134423) (lf 14430134423)) (node (lf 3178773) (lf 909805195020877838) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122323) (lf 927841589735833654) (lf 108858631045158) (lf 46732801122323)) (node (lf 67623924949019) (lf 9297942726354516951070) (lf 67623924949019) (lf 67623924949019)) (node (lf 958569) (lf 134148203773985) (lf 958569) (lf 958569)) (node (lf 3375425) (lf 1107966880112738324) (lf 3375425) (lf 3375425))) (node (node (lf 85231410240267290920763402) (lf 1117024659922944112) (lf 1107994367903711300) (lf 85231410240267290920763402)) (node (lf 1630403) (lf 9298086847040151207976) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 74771354402824) (lf 16577880275) (lf 16577880275)) (node (lf 3473785) (lf 82467935797270) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2617319431) (lf 981874339434151964) (lf 108856349327386) (lf 2617319431)) (node (lf 129754989985965) (lf 8855148807692109463576) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405532684431) (lf 7600959377255090946100) (lf 131405532684431) (lf 131405532684431)) (node (lf 115457138711704186634747966) (lf 666610814739972110) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 25840603766799) (lf 954857689941966892) (lf 1062958370958917668) (lf 25840603766799)) (node (lf 134152768102548) (lf 9371657643955939688476) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973286937) (lf 891790796242821134) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 7748542316153569624078) (lf 3293467) (lf 3293467))) (node (node (lf 117110136348821) (lf 981886984287633466) (lf 1071986461069115430) (lf 117110136348821)) (node (lf 4094009373) (lf 9371783745845017919518) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 639585917232857096) (lf 1941613) (lf 1941613)) (node (lf 3539273) (lf 1071938082557018132) (lf 3539273) (lf 3539273))) (node (node (lf 1302559) (lf 5829873768000938803216) (lf 134148204068932) (lf 1302559)) (node (lf 43435608825863) (lf 6862999537914772619308) (lf 43435608825863) (lf 43435608825863)) (node (lf 1135041812513849524) (lf 891787497708224520) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3383707) (lf 1071939182068645910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 900827138461597726) (lf 1107996566926999578) (lf 92919001391241)) (node (lf 130853696299150) (lf 7822194189957278826520) (lf 130853696299150) (lf 130853696299150)) (node (lf 1522266157712302098) (lf 7822338321638029361206) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1056889) (lf 78067875921934) (lf 1056889) (lf 1056889))) (node (node (lf 783713206245908618) (lf 954858789453594670) (lf 129749620686884) (lf 783713206245908618)) (node (lf 104465954168982) (lf 8043591149838238384156) (lf 104465954168982) (lf 104465954168982)) (node (lf 6241869909) (lf 2416189466) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 9003083042754686468110) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546404981246148614) (lf 1144024267454660680) (lf 108858631045170) (lf 84023517546404981246148614)) (node (lf 8523341883) (lf 7895981175048344272936) (lf 8523341883) (lf 8523341883)) (node (lf 1957999) (lf 9076464691784659927048) (lf 1957999) (lf 1957999)) (node (lf 3391829) (lf 8781559987581718446100) (lf 3391829) (lf 3391829))) (node (node (lf 3557105701) (lf 7822176171160722800656) (lf 9224317901636362715206) (lf 3557105701)) (node (lf 99135164195684672269221896) (lf 7600959372857044434988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140204310192311) (lf 1125974681821446152) (lf 140204310192311) (lf 140204310192311)) (node (lf 837759150552727568) (lf 8781559988681230073878) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 221195) (lf 810740302842593320) (lf 3355754532) (lf 221195)) (node (lf 11879702673) (lf 7896017195049270280216) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319253) (lf 9371909869724328706120) (lf 134704470319253) (lf 134704470319253)) (node (lf 3547567) (lf 78072305188878) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 927840490224205876) (lf 111055640870950) (lf 1204243)) (node (lf 12416639157) (lf 6862945487022662680606) (lf 12416639157) (lf 12416639157)) (node (lf 1761439) (lf 8657600550) (lf 1761439) (lf 1761439)) (node (lf 3457325) (lf 81367216111636) (lf 3457325) (lf 3457325))) (node (node (lf 84628054252200188107194376) (lf 963886879429279828) (lf 1126015363751493682) (lf 84628054252200188107194376)) (node (lf 516145) (lf 7822239234749645635624) (lf 516145) (lf 516145)) (node (lf 1080995317645164718) (lf 74770146344968) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3244399) (lf 1071939182068449302) (lf 3244399) (lf 3244399))) (node (node (lf 26940786663461) (lf 7527082309176361648144) (lf 1107996566927245386) (lf 26940786663461)) (node (lf 927853687049044106) (lf 7379508373079091216430) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69827377979483) (lf 76970377641996) (lf 69827377979483) (lf 69827377979483)) (node (lf 878296495538143256) (lf 9076897045045469675542) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 872488965) (lf 878288799225069596) (lf 135247849373722) (lf 872488965)) (node (lf 163831125213194) (lf 7526974227183351070744) (lf 1126035154961088616) (lf 163831125213194)) (node (lf 43435743043599) (lf 9371909855430677545006) (lf 43435743043599) (lf 43435743043599)) (node (lf 114852675792889672121417788) (lf 945832893065232396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 112710479093899) (lf 1144006675268616232) (lf 108856349327396) (lf 112710479093899)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 675616912134291468) (lf 16577650887) (lf 16577650887)) (node (lf 3227927) (lf 1107963581577969678) (lf 3227927) (lf 3227927))) (node (node (lf 46731190509573) (lf 963877534855512118) (lf 111057654333478) (lf 46731190509573)) (node (lf 137451705696443) (lf 7527082316872943042590) (lf 137451705696443) (lf 137451705696443)) (node (lf 892965) (lf 115455700910113) (lf 892965) (lf 892965)) (node (lf 3506497) (lf 909808493555662868) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1071967769371164740) (lf 1286173)) (node (lf 5167980613) (lf 9371900844932887904296) (lf 5167980613) (lf 5167980613)) (node (lf 68727597867061) (lf 1071931485487153160) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244411) (lf 82470351716374) (lf 3244411) (lf 3244411)))) (node (node (node (lf 4764852231) (lf 756694358199435294) (lf 129749620391962) (lf 4764852231)) (node (lf 3288719399) (lf 6715371531134182948888) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 7822338320538517733428) (lf 5436465225) (lf 5436465225)) (node (lf 140204578889967) (lf 675618011176157198) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 43433863667727) (lf 981891932693938220) (lf 1126008766681628708) (lf 43433863667727)) (node (lf 31339772796951) (lf 6641602571436743295004) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278171) (lf 81372517810196) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440925) (lf 9224281842053018107918) (lf 3440925) (lf 3440925))) (node (node (lf 954862087519248530) (lf 1135009371618508858) (lf 1126030756914511910) (lf 954862087519248530)) (node (lf 12685107373) (lf 7896161313535881281566) (lf 12685107373) (lf 12685107373)) (node (lf 68727060930605) (lf 8781289765007005958152) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 909808493555908628) (lf 3293515) (lf 3293515))) (node (node (lf 10551816850933027094542) (lf 6346391609265000529936) (lf 1099009158747635780) (lf 10551816850933027094542)) (node (lf 1468220762355195910) (lf 9150395803058917769260) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66528440148023) (lf 1062924286098440200) (lf 66528440148023) (lf 66528440148023)) (node (lf 3506559) (lf 909809593067536406) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109961364504713) (lf 954870333990141982) (lf 1108000964973576218) (lf 109961364504713)) (node (lf 3288719405) (lf 6862972505321892069400) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 9371873831031705026614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3219847) (lf 909805195020681230) (lf 3219847) (lf 3219847))) (node (node (lf 927837191354310794) (lf 1080959579020197934) (lf 137447141605412) (lf 927837191354310794)) (node (lf 1107989974287310998) (lf 9371765730346996776988) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241820749) (lf 111055640731674) (lf 6241820749) (lf 6241820749)) (node (lf 3424553) (lf 675621309711040532) (lf 3424553) (lf 3424553))) (node (node (lf 100615985504407) (lf 963882481382768716) (lf 1107994367903711282) (lf 100615985504407)) (node (lf 4228243487) (lf 7527055300772736909352) (lf 4228243487) (lf 4228243487)) (node (lf 69826438094895) (lf 675614713446580232) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490135) (lf 1071938082557460500) (lf 3490135) (lf 3490135))) (node (node (lf 3020201989) (lf 7379472327789397770256) (lf 1107994367903989830) (lf 3020201989)) (node (lf 13490503816) (lf 7600977387255553949740) (lf 13490503816) (lf 13490503816)) (node (lf 9372058511608756486326) (lf 666609713080860684) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 918841536031588368) (lf 945838392099880982) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 13624254603) (lf 837761900606865448) (lf 115454224154660) (lf 13624254603)) (node (lf 16174686381) (lf 7600878297068635340824) (lf 16174686381) (lf 16174686381)) (node (lf 134154714497172) (lf 9371909873022863589454) (lf 134154714497172) (lf 134154714497172)) (node (lf 3260685) (lf 1125977980355772430) (lf 3260685) (lf 3260685))) (node (node (lf 5570207763) (lf 963877534721294388) (lf 130849266090022) (lf 5570207763)) (node (lf 12416622761) (lf 6420241643651337650206) (lf 12416622761) (lf 12416622761)) (node (lf 1056861) (lf 130849265991713) (lf 1056861) (lf 1056861)) (node (lf 3227955) (lf 945837291111399444) (lf 3227955) (lf 3227955))) (node (node (lf 101165338640520) (lf 1080980469741125716) (lf 135247849914418) (lf 101165338640520)) (node (lf 466977) (lf 9371783751342576058408) (lf 466977) (lf 466977)) (node (lf 111225898279995991998988336) (lf 74770146426888) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375473) (lf 82465922514966) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241161) (lf 7822239221555506102288) (lf 9224444004624952574026) (lf 57727112241161)) (node (lf 44535388921925) (lf 7379517380278345973806) (lf 44535388921925) (lf 44535388921925)) (node (lf 1702429936701104186) (lf 1062926485121433612) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 878300893584719896) (lf 4563697690) (lf 878300893584719896) (lf 878300893584719896)))))) (node (node (node (node (node (lf 155653) (lf 900809545872900120) (lf 130849265975322) (lf 155653)) (node (lf 89464347826477860678565896) (lf 7896107262643771342864) (lf 1098993765584797778) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 7600959373956556062766) (lf 44535388872717) (lf 44535388872717)) (node (lf 139105067032763) (lf 76969169698828) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 24740957921293) (lf 918841537642201128) (lf 135247849373732) (lf 24740957921293)) (node (lf 30240126951443) (lf 7822320290746845429784) (lf 30240126951443) (lf 30240126951443)) (node (lf 47834326425623) (lf 9372081013107238862932) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 945833992576614414) (lf 3326223) (lf 3326223))) (node (node (lf 5570256915) (lf 1135006073083625524) (lf 115454224400422) (lf 5570256915)) (node (lf 16711622809) (lf 7600833264370896437278) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 135247849472033) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 891794094777729044) (lf 3424565) (lf 3424565))) (node (node (lf 32437673615379) (lf 1117010366271782998) (lf 1126035154961088562) (lf 32437673615379)) (node (lf 1564861) (lf 9371846801737359360040) (lf 1564861) (lf 1564861)) (node (lf 132507124990128) (lf 74773770305544) (lf 132507124990128) (lf 132507124990128)) (node (lf 3539313) (lf 945838390623109142) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 115454224252954) (lf 2483134469)) (node (lf 3020201997) (lf 6346391613663047041048) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717255) (lf 7822239241346715402292) (lf 131405532717255) (lf 131405532717255)) (node (lf 139105000128700) (lf 7453376395475658784780) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 112711552966797) (lf 837764099630121004) (lf 130849266237476) (lf 112711552966797)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 675618011645919246) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 1071934784022282254) (lf 3408153) (lf 3408153))) (node (node (lf 86321931657363) (lf 1135007172595253302) (lf 1071972167417741350) (lf 86321931657363)) (node (lf 4094124085) (lf 7822239229252087496734) (lf 4094124085) (lf 4094124085)) (node (lf 16040911047) (lf 630578717038575624) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 1107966880112754708) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736280084) (lf 6641512492847125954576) (lf 1062964968028782660) (lf 85837127663781805736280084)) (node (lf 5704884293) (lf 6641611587432091074604) (lf 5704884293) (lf 5704884293)) (node (lf 139104933028083) (lf 909801896485994504) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391869) (lf 1125982378402299926) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133315338245) (lf 878297595452440606) (lf 909835981346619418) (lf 40133315338245)) (node (lf 7449468943) (lf 9297915701458217795608) (lf 7449468943) (lf 7449468943)) (node (lf 5436448785) (lf 9371927873127721943092) (lf 5436448785) (lf 5436448785)) (node (lf 17114816703) (lf 7305586271203111387150) (lf 17114816703) (lf 17114816703))) (node (node (lf 87420906365067) (lf 810743601377476654) (lf 1107996566926999588) (lf 87420906365067)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 1107966880851607572) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3440927) (lf 9224317870850037137422) (lf 3440927) (lf 3440927))) (node (node (lf 30238650327059) (lf 954873085252239432) (lf 6979878962) (lf 30238650327059)) (node (lf 16980091061) (lf 9298239963929923944478) (lf 16980091061) (lf 16980091061)) (node (lf 139104396091565) (lf 666607514191822856) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440975) (lf 1107966880113000468) (lf 3440975) (lf 3440975))) (node (node (lf 270365) (lf 7822131135164449013776) (lf 7748542346939895201862) (lf 270365)) (node (lf 1035945575865442498) (lf 7822239236948668891180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905775538359) (lf 7748542312855034740744) (lf 136905775538359) (lf 136905775538359)) (node (lf 734173610343907344) (lf 1107967979624628246) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1006739467) (lf 1080953531370700830) (lf 137447141605402) (lf 1006739467)) (node (lf 3288702993) (lf 7895990173451506008088) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 9371864826031473524794) (lf 64327135158341) (lf 64327135158341)) (node (lf 3318163) (lf 1125977980355690510) (lf 3318163) (lf 3318163))) (node (node (lf 82209907429036952849055752) (lf 878301994975412276) (lf 1108016358136594468) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 8043735265026314502172) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 4563697697) (lf 8389369885) (lf 8389369885)) (node (lf 3244331) (lf 7305586274501646270484) (lf 3244331) (lf 3244331))) (node (node (lf 963857191877664914) (lf 954876381639639118) (lf 1107996566926999602) (lf 963857191877664914)) (node (lf 12819325087) (lf 7379508369780556333096) (lf 12819325087) (lf 12819325087)) (node (lf 132507192058063) (lf 7748308125674411048968) (lf 132507192058063) (lf 132507192058063)) (node (lf 3408225) (lf 82465922433046) (lf 3408225) (lf 3408225))) (node (node (lf 30239321546759) (lf 6715398548333900709904) (lf 9224480031222948347974) (lf 30239321546759)) (node (lf 50033081294923) (lf 9371864818334892130348) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905775554745) (lf 9076473701182937939980) (lf 136905775554745) (lf 136905775554745)) (node (lf 734172511369134104) (lf 1107967979624923158) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1161938600137375748) (lf 954852741401444376) (lf 3355754522) (lf 1161938600137375748)) (node (lf 12349415560) (lf 7822347307946563190800) (lf 9224471030620763357266) (lf 12349415560)) (node (lf 15839371466) (lf 9371864819434403758126) (lf 15839371466) (lf 15839371466)) (node (lf 1144052860663316666) (lf 1071933684510408716) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 42334217805837) (lf 963862690173468712) (lf 111055640870948) (lf 42334217805837)) (node (lf 1378133375436873746) (lf 9298086838244058185752) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 12618104419557713690646) (lf 74775448027144) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3457297) (lf 1125977980355788814) (lf 3457297) (lf 3457297))) (node (node (lf 14161207443) (lf 900819991971561526) (lf 135247849619494) (lf 14161207443)) (node (lf 4228341787) (lf 6862972508620426952734) (lf 4228341787) (lf 4228341787)) (node (lf 1990819) (lf 8657895492) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 1062930883167944724) (lf 3522871) (lf 3522871))) (node (node (lf 50031738740763) (lf 1135026963804553306) (lf 1062958370958917700) (lf 50031738740763)) (node (lf 1548465) (lf 8043699242826365239336) (lf 1548465) (lf 1548465)) (node (lf 16846332147) (lf 1107960283042971656) (lf 16846332147) (lf 16846332147)) (node (lf 3309943) (lf 1107967979624366102) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4630814725) (lf 927831143905607708) (lf 134148203626522) (lf 4630814725)) (node (lf 33538124849165) (lf 7600770210677578252312) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 7822257255745224917044) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827243729007) (lf 5534689832924518449166) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 918828892453707914) (lf 918828892922937388) (lf 909835981346619428) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 8855148809891132719132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 78068681285646) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 7748524301755060109326) (lf 3522841) (lf 3522841))) (node (node (lf 99516339658901) (lf 927843788759089210) (lf 130849266532390) (lf 99516339658901)) (node (lf 4094074925) (lf 7527109338470707314718) (lf 4094074925) (lf 4094074925)) (node (lf 66528037642281) (lf 639585915622244360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 945837291111596052) (lf 3424585) (lf 3424585))) (node (node (lf 12617752724) (lf 7526956208386795044880) (lf 1126015363751493700) (lf 12617752724)) (node (lf 11953868503918762827780) (lf 7822203208151649861676) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1135043461982863572) (lf 1098953083654127624) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3506557) (lf 945838390623223830) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926016521) (lf 837759151492251678) (lf 1126008766681628698) (lf 40134926016521)) (node (lf 131404458745999) (lf 6715389545532692463640) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 7822320307239519846454) (lf 1728595) (lf 1728595)) (node (lf 1148555360443678910) (lf 9076473702282449567758) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 113811198713999) (lf 900827139535339566) (lf 1098993765584617508) (lf 113811198713999)) (node (lf 93696104730989123407855638) (lf 7527082315773431414812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119115) (lf 909809593067249686) (lf 16846119115) (lf 16846119115)) (node (lf 3178789) (lf 1107963581578412046) (lf 3178789) (lf 3178789))) (node (node (lf 47832447049751) (lf 1080973872671359048) (lf 137447141310514) (lf 47832447049751)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 138554573168812) (lf 7748299118475156291592) (lf 138554573168812) (lf 138554573168812)) (node (lf 3277139) (lf 9002902902068126203924) (lf 3277139) (lf 3277139))) (node (node (lf 24741763391493) (lf 7379454313390888255504) (lf 9224281872839343685702) (lf 24741763391493)) (node (lf 40136939708425) (lf 7822257251347178405932) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905775440087) (lf 1071931485487693832) (lf 136905775440087) (lf 136905775440087)) (node (lf 783715955024183312) (lf 9076689879462610255894) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1812062219) (lf 774711505823563816) (lf 1126030756914511898) (lf 1812062219)) (node (lf 7583703057) (lf 7379508360984463310872) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 9371873840927309676616) (lf 64327135043605) (lf 64327135043605)) (node (lf 3449251) (lf 891790796242845710) (lf 3449251) (lf 3449251))) (node (node (lf 96766755192972) (lf 900827139937992756) (lf 1126035154961088548) (lf 96766755192972)) (node (lf 8120639541) (lf 6420223629252828135454) (lf 8120639541) (lf 8120639541)) (node (lf 1794207) (lf 135247849357345) (lf 1794207) (lf 1794207)) (node (lf 3375405) (lf 8781325800401094754324) (lf 3375405) (lf 3375405))) (node (node (lf 84626873552489231146975240) (lf 1117005968225271886) (lf 1071972167417741362) (lf 84626873552489231146975240)) (node (lf 17114325175) (lf 9371756729744811786280) (lf 17114325175) (lf 17114325175)) (node (lf 140203773255855) (lf 9224047651573859532808) (lf 140203773255855) (lf 140203773255855)) (node (lf 3514795) (lf 909809593067192342) (lf 3514795) (lf 3514795))) (node (node (lf 1324087979945549830) (lf 9371729694952907980816) (lf 9076743951245441122378) (lf 1324087979945549830)) (node (lf 1486237360156401674) (lf 9371900847131911159852) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16712122552) (lf 1125976880844062732) (lf 16712122552) (lf 16712122552)) (node (lf 756694357796782104) (lf 9003083047152732979222) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 1335443) (lf 1134996726496591896) (lf 6979633178) (lf 1335443)) (node (lf 3959808011) (lf 6346382606463792283672) (lf 1108016358136594536) (lf 3959808011)) (node (lf 1695823) (lf 9298113871936450363438) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672658419804) (lf 1125976880844259340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95117487743115) (lf 1080956280485314600) (lf 134148203626532) (lf 95117487743115)) (node (lf 33538661834789) (lf 9372026936926361485336) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 74773770280968) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277077) (lf 945833992576712718) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 927848737836482614) (lf 1071965570347876390) (lf 29139004497941)) (node (lf 8254873627) (lf 9371729702649489375262) (lf 8254873627) (lf 8254873627)) (node (lf 860229) (lf 135247849619489) (lf 860229) (lf 860229)) (node (lf 3408193) (lf 1125981278890655764) (lf 3408193) (lf 3408193))) (node (node (lf 85232590831888008332066826) (lf 1144046257687216240) (lf 1126008766681628740) (lf 85232590831888008332066826)) (node (lf 1663171) (lf 9371873823335123632168) (lf 1663171) (lf 1663171)) (node (lf 16846315731) (lf 891787497707978760) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 891795194289373206) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 111055641018394) (lf 4764803079)) (node (lf 129754184654988) (lf 9297870665461944008728) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714383) (lf 7822320306140008218676) (lf 16040714383) (lf 16040714383)) (node (lf 14093889002893577470014) (lf 666610817155891214) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 43432789811215) (lf 954870334929666092) (lf 1071965570347876388) (lf 43432789811215)) (node (lf 134153036538004) (lf 6641584557038233780252) (lf 134153036538004) (lf 134153036538004)) (node (lf 8120901657) (lf 909805195020738574) (lf 8120901657) (lf 8120901657)) (node (lf 3326235) (lf 909805197034340366) (lf 3326235) (lf 3326235))) (node (node (lf 810733705035423890) (lf 981891933633462330) (lf 1108015258624950310) (lf 810733705035423890)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 7584194637) (lf 639585918440816648) (lf 7584194637) (lf 7584194637)) (node (lf 3195211) (lf 1107966880112853012) (lf 3195211) (lf 3195211))) (node (node (lf 17044242358287) (lf 7895909104260166680592) (lf 135247849914436) (lf 17044242358287)) (node (lf 47833655336967) (lf 7527082324569524437036) (lf 47833655336967) (lf 47833655336967)) (node (lf 2023543) (lf 909801896486141960) (lf 2023543) (lf 2023543)) (node (lf 3408255) (lf 1098960780235522070) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110511187435657) (lf 918823944785068062) (lf 1126010965704917018) (lf 110511187435657)) (node (lf 1071961176731410574) (lf 9371720692151699734552) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846519826) (lf 9371864823832450269238) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1056881) (lf 78068681228302) (lf 1056881) (lf 1056881))) (node (node (lf 927828394321764490) (lf 963865988708352046) (lf 130849266532388) (lf 927828394321764490)) (node (lf 135252682408119) (lf 9371756723147742019612) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869901) (lf 4563673114) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 9076870019049658892302) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279848181766) (lf 1144024269602144328) (lf 1062958370958917682) (lf 84023517546408279848181766)) (node (lf 4228309039) (lf 9371720700947792756776) (lf 4228309039) (lf 4228309039)) (node (lf 69826572574799) (lf 9224038644374604775432) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424597) (lf 9076707892761608142868) (lf 3424597) (lf 3424597))) (node (node (lf 2751766533) (lf 9371702673355143708688) (lf 1062958370959196230) (lf 2751766533)) (node (lf 99135754527527676485877768) (lf 7822320301741961707564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9372063017957968363734) (lf 639588115316588556) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 900809545336029200) (lf 9002920917566147346454) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 5033385995) (lf 878300894658461736) (lf 4563714084) (lf 5033385995)) (node (lf 16174686383) (lf 9371756720948718764056) (lf 16174686383) (lf 16174686383)) (node (lf 16376307922) (lf 8043735291414593568844) (lf 16376307922) (lf 16376307922)) (node (lf 3211529) (lf 1071934784022020110) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 954862087988478004) (lf 115454224252966) (lf 1543675923)) (node (lf 12416639145) (lf 7822176178857304195102) (lf 12416639145) (lf 12416639145)) (node (lf 2089167) (lf 108856349081633) (lf 2089167) (lf 2089167)) (node (lf 3506477) (lf 81368424071188) (lf 3506477) (lf 3506477))) (node (node (lf 84122774184073) (lf 963886881576763476) (lf 129749620686898) (lf 84122774184073)) (node (lf 516129) (lf 7896026211044618059816) (lf 516129) (lf 516129)) (node (lf 1144045712428351662) (lf 74771354304520) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3285391) (lf 1098960780235325462) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 9371756716550672252944) (lf 9076861044835752968266) (lf 31338833174565)) (node (lf 981896882577490058) (lf 7527082325669036064814) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69827377979451) (lf 891789696731217932) (lf 69827377979451) (lf 69827377979451)) (node (lf 783715955561054232) (lf 9224480004834669281302) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 1409359877) (lf 756694358065217564) (lf 137447141064730) (lf 1409359877)) (node (lf 163831125229578) (lf 7600761203478323494936) (lf 9224480053213180903534) (lf 163831125229578)) (node (lf 61028197556239) (lf 9372026949020989390894) (lf 61028197556239) (lf 61028197556239)) (node (lf 114852675792886373586534460) (lf 76972793823244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 112711552835723) (lf 1144021519011135528) (lf 111055641018404) (lf 112711552835723)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 76968028749836) (lf 14430036119) (lf 14430036119)) (node (lf 3277079) (lf 891790796243107854) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 981884785264377910) (lf 1071967769371164710) (lf 46732801187861)) (node (lf 137451705696443) (lf 7896017198347805163550) (lf 137451705696443) (lf 137451705696443)) (node (lf 958533) (lf 115457378811986) (lf 958533) (lf 958533)) (node (lf 3522881) (lf 945837291111497748) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 5829855753602429288464) (lf 1098989367538040900) (lf 15944730714125)) (node (lf 42336097181701) (lf 9298122875837170237480) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528305913909) (lf 1098953083654029320) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277179) (lf 1062931982679588886) (lf 3277179) (lf 3277179)))) (node (node (node (lf 2617434119) (lf 878294296917508126) (lf 130849266237466) (lf 2617434119)) (node (lf 3288719375) (lf 7379454317788934766616) (lf 3288719375) (lf 3288719375)) (node (lf 7583965263) (lf 8043699249423435006004) (lf 7583965263) (lf 7583965263)) (node (lf 17114816759) (lf 675618011847245838) (lf 17114816759) (lf 17114816759))) (node (node (lf 81604190059559036492267526) (lf 1080958479508570156) (lf 945866977925742628) (lf 81604190059559036492267526)) (node (lf 65424767508519) (lf 7527046286976412385308) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694859) (lf 81368424128532) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473693) (lf 945833994053369870) (lf 3473693) (lf 3473693))) (node (node (lf 1237015) (lf 1144016570873266234) (lf 1108019656671526950) (lf 1237015)) (node (lf 12685107357) (lf 8855392005370522796062) (lf 12685107357) (lf 12685107357)) (node (lf 62129722466349) (lf 9224011622776840503304) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342667) (lf 945837291111743508) (lf 3342667) (lf 3342667))) (node (node (lf 10671546511) (lf 6420178585559972954128) (lf 1108016358136594500) (lf 10671546511)) (node (lf 1468220762757849094) (lf 9297969755648862617644) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 69826975031351) (lf 1071931485487398920) (lf 69826975031351) (lf 69826975031351)) (node (lf 3539327) (lf 945838390623371286) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109962438246537) (lf 963859941058854942) (lf 1126015363751493658) (lf 109962438246537)) (node (lf 3288719401) (lf 7379481339386699038744) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 7896161326730020814902) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3227907) (lf 945833992576516110) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1071986461069115428) (lf 1187857)) (node (lf 135252682399894) (lf 7822338307344378200092) (lf 135252682399894) (lf 135252682399894)) (node (lf 8389369941) (lf 2550431777) (lf 8389369941) (lf 8389369941)) (node (lf 3457321) (lf 675621310382129172) (lf 3457321) (lf 3457321))) (node (node (lf 118208171548823) (lf 963882483530252364) (lf 1126008766681628722) (lf 118208171548823)) (node (lf 8523341871) (lf 7822203205952626606120) (lf 8523341871) (lf 8523341871)) (node (lf 1648386740367253550) (lf 675614714251886600) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391835) (lf 1098959680724336660) (lf 3391835) (lf 3391835))) (node (node (lf 3557072901) (lf 7527046280379342618640) (lf 9003083073541012045894) (lf 3557072901)) (node (lf 13490503816) (lf 7822338316140471222316) (lf 13490503816) (lf 13490503816)) (node (lf 2039929) (lf 666609715228344332) (lf 2039929) (lf 2039929)) (node (lf 927831143100301328) (lf 9076743922658138800150) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13624270987) (lf 878304193193394216) (lf 6979633188) (lf 13624270987)) (node (lf 11879653521) (lf 7896026202248525037592) (lf 11879653521) (lf 11879653521)) (node (lf 16376307860) (lf 9372081009808703979598) (lf 16376307860) (lf 16376307860)) (node (lf 3211535) (lf 78068681326606) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 981883685752750132) (lf 134148203626534) (lf 1812127763)) (node (lf 12416622745) (lf 6641602572536254922782) (lf 12416622745) (lf 12416622745)) (node (lf 761889) (lf 135247849373729) (lf 761889) (lf 761889)) (node (lf 3277107) (lf 1098959680723697684) (lf 3277107) (lf 3277107))) (node (node (lf 101165338624136) (lf 1144030864524427348) (lf 137447141605426) (lf 101165338624136)) (node (lf 1056825) (lf 7527172394363048755240) (lf 1056825) (lf 1056825)) (node (lf 111225898279995991730552880) (lf 74771354386440) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3441009) (lf 82466727821334) (lf 3441009) (lf 3441009))) (node (node (lf 57727112224777) (lf 9371765723749927010320) (lf 9076897073632771997770) (lf 57727112224777)) (node (lf 51132458688581) (lf 7527091332868290822190) (lf 51132458688581) (lf 51132458688581)) (node (lf 1702428837122097210) (lf 1071933684510392332) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 819744752580083736) (lf 108856349065242) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 134148203511834) (lf 90119)) (node (lf 101166882300040) (lf 8855337954478412857360) (lf 1108000964973756498) (lf 101166882300040)) (node (lf 100344827939109294114947084) (lf 7822320302841473335342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204578660539) (lf 76970377658380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 42333143965709) (lf 927833893154439208) (lf 137447141064740) (lf 42333143965709)) (node (lf 11289668611578937106450) (lf 7896107267041817853976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426781003799) (lf 9372081014206750490710) (lf 65426781003799) (lf 65426781003799)) (node (lf 3375377) (lf 78072305205262) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 1144013272338382900) (lf 6979878950) (lf 5570453523)) (node (lf 1531963) (lf 7822194193255813709854) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 108860308766788) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 909808493555646484) (lf 3359031) (lf 3359031))) (node (node (lf 50029859659795) (lf 1135024764781297750) (lf 909835981346619460) (lf 50029859659795)) (node (lf 1564857) (lf 7600977385056530694184) (lf 1564857) (lf 1564857)) (node (lf 16175186096) (lf 1062924286098178056) (lf 16175186096) (lf 16175186096)) (node (lf 3211639) (lf 82470351699990) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 6979731482) (lf 4630618117)) (node (lf 7315234853) (lf 6420178589958019465240) (lf 7315234853) (lf 7315234853)) (node (lf 113813078204559) (lf 7896026217641687826484) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105000063164) (lf 8781596011980690964492) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 774704907479523466) (lf 878304193461829676) (lf 134148203773988) (lf 774704907479523466)) (node (lf 93089501971846011145191444) (lf 7600770212876601507868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 78067540377614) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 1098956382189158414) (lf 3424537) (lf 3424537))) (node (node (lf 99516071190675) (lf 1144014371850010678) (lf 1098993765584617510) (lf 99516071190675)) (node (lf 4094124077) (lf 8043600158137004769310) (lf 4094124077) (lf 4094124077)) (node (lf 16577781959) (lf 630578719186059272) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 81368424267796) (lf 3227975) (lf 3227975))) (node (node (lf 85837127663781805736230924) (lf 6715299469142098378768) (lf 1071972167417741380) (lf 85837127663781805736230924)) (node (lf 46734412128261) (lf 6715398563727063498796) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104933028053) (lf 945830694041829384) (lf 139104933028053) (lf 139104933028053)) (node (lf 3416479) (lf 82467935895574) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134925950981) (lf 810737553727979550) (lf 945864778902454298) (lf 40134925950981)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 8043618185729653817398) (lf 7583965257) (lf 7583965257)) (node (lf 17114783983) (lf 7453160223793056235534) (lf 17114783983) (lf 17114783983))) (node (node (lf 96216999387275) (lf 819750800632234030) (lf 1126010965704917028) (lf 96216999387275)) (node (lf 65424633258007) (lf 9297942725255005323292) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696388745191309338) (lf 82465788272662) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3473695) (lf 1062927584633618446) (lf 3473695) (lf 3473695))) (node (node (lf 47830836371475) (lf 963880282359513160) (lf 130849266237490) (lf 47830836371475)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 132507057627309) (lf 666607514997129224) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457359) (lf 1125981278890917908) (lf 3457359) (lf 3457359))) (node (node (lf 270361) (lf 8855148803294062952464) (lf 909835983359918150) (lf 270361)) (node (lf 1646665) (lf 7896026213243641315372) (lf 1646665) (lf 1646665)) (node (lf 140204444672231) (lf 909801898499457032) (lf 140204444672231) (lf 140204444672231)) (node (lf 878288798419763216) (lf 1125982378402545686) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 1812045835) (lf 1116982328389730334) (lf 1126029657402867738) (lf 1812045835)) (node (lf 7583703085) (lf 8855220865286147522584) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 8043735281518988918842) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 78067876003854) (lf 3326211) (lf 3326211))) (node (node (lf 79724190736521) (lf 837768497676632116) (lf 1126030756914511908) (lf 79724190736521)) (node (lf 8120639543) (lf 9371900838335818137628) (lf 8120639543) (lf 8120639543)) (node (lf 1794263) (lf 8657600548) (lf 1794263) (lf 1794263)) (node (lf 3260715) (lf 7453160227091591118868) (lf 3260715) (lf 3260715))) (node (node (lf 963870386017198226) (lf 963883580894396494) (lf 1126010965704917042) (lf 963870386017198226)) (node (lf 17114325179) (lf 7527082322370501181480) (lf 17114325179) (lf 17114325179)) (node (lf 132507192058031) (lf 675614717875765256) (lf 132507192058031) (lf 132507192058031)) (node (lf 3440993) (lf 82466727739414) (lf 3440993) (lf 3440993))) (node (node (lf 30239724199943) (lf 7379481334988652527632) (lf 945866979402203210) (lf 30239724199943)) (node (lf 50032947060747) (lf 9371873825534146887724) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712122612) (lf 76968230076428) (lf 16712122612) (lf 16712122612)) (node (lf 878287699444989976) (lf 1125982378402840598) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1204363) (lf 963859940656201752) (lf 4563714074) (lf 1204363)) (node (lf 3959808045) (lf 9371900831738748370960) (lf 9224480037820018114642) (lf 3959808045)) (node (lf 13758972044) (lf 9298086850338686091310) (lf 13758972044) (lf 13758972044)) (node (lf 1135045111048782010) (lf 76970377756684) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 80999653353768227677749252) (lf 963877533915988008) (lf 115454224252964) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 9371873814539030609944) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 74769341095944) (lf 14430134471) (lf 14430134471)) (node (lf 3490065) (lf 78069889384462) (lf 3490065) (lf 3490065))) (node (node (lf 115458788458643) (lf 900827140072210486) (lf 137447141310502) (lf 115458788458643)) (node (lf 3959840795) (lf 7379481342685233922078) (lf 3959840795) (lf 3959840795)) (node (lf 133056343589026) (lf 130849266237473) (lf 133056343589026) (lf 133056343589026)) (node (lf 3391803) (lf 1071938082556903444) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 1144034163059310682) (lf 1071965570347876420) (lf 50031738707987)) (node (lf 1515697) (lf 9371864816135868874792) (lf 1515697) (lf 1515697)) (node (lf 16443662547) (lf 1125974681820889096) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 1125982378402283542) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1006706695) (lf 954852741669879836) (lf 135247849472026) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 7822131139562495524888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 8043618184630142189620) (lf 16040714439) (lf 16040714439)) (node (lf 69827243663423) (lf 666610812592488462) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 918828892453732493) (lf 918841537910636588) (lf 945864778902454308) (lf 918828892453732493)) (node (lf 103366442524820) (lf 9150296715071022415900) (lf 103366442524820) (lf 103366442524820)) (node (lf 8120901717) (lf 78069889245198) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 8781541969884674048014) (lf 3244315) (lf 3244315))) (node (node (lf 117108525703317) (lf 954865386523361338) (lf 134148204068902) (lf 117108525703317)) (node (lf 4094074909) (lf 9150422816960100646942) (lf 4094074909) (lf 4094074909)) (node (lf 62129453998121) (lf 639585916293333000) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 81370840186900) (lf 3457353) (lf 3457353))) (node (node (lf 12617752716) (lf 7600743184681767469072) (lf 129749620686916) (lf 12617752716)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 1135043461982863540) (lf 1107960283043086344) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3539325) (lf 82470351814678) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40134926082057) (lf 878304192522305566) (lf 111057654333466) (lf 40134926082057)) (node (lf 104465417232526) (lf 7379472332187444281368) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 7896107283534492270646) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056895) (lf 9224047654872394416142) (lf 1056895) (lf 1056895))) (node (node (lf 96217938911371) (lf 918829992434565166) (lf 1108000964973576228) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 7600869292068403839004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1107967979624341526) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309861) (lf 1125977980356329486) (lf 3309861) (lf 3309861))) (node (node (lf 84022336846697872777953286) (lf 1117002669690388552) (lf 909835981346619442) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 7527046293573482151976) (lf 4228341815) (lf 4228341815)) (node (lf 131957301805228) (lf 666607518621007880) (lf 131957301805228) (lf 131957301805228)) (node (lf 3293523) (lf 7748542319452104507412) (lf 3293523) (lf 3293523))) (node (node (lf 3020234789) (lf 7527028265980833103888) (lf 945864780378947654) (lf 3020234789)) (node (lf 57729259986953) (lf 8043618180232095678508) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775440055) (lf 1098953083654569992) (lf 136905775440055) (lf 136905775440055)) (node (lf 810737552788455440) (lf 7748542320551616135190) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 122891) (lf 878296496611885096) (lf 1126034055449444378) (lf 122891)) (node (lf 11879702701) (lf 7527082313574408159256) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 7896161336625625464904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3482023) (lf 909805195020763150) (lf 3482023) (lf 3482023))) (node (node (lf 96766755192968) (lf 918833290969448500) (lf 4563812390) (lf 96766755192968)) (node (lf 3825541145) (lf 6641584558137745408030) (lf 3825541145) (lf 3825541145)) (node (lf 1761487) (lf 137447141048353) (lf 1761487) (lf 1761487)) (node (lf 3391789) (lf 9076473705580984451092) (lf 3391789) (lf 3391789))) (node (node (lf 84628054252200188107210772) (lf 1135020366734786638) (lf 1098993765584617522) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 7379517376979811090472) (lf 12819226783) (lf 12819226783)) (node (lf 1144046262788341966) (lf 74769206820872) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3539297) (lf 945838390623027222) (lf 3539297) (lf 3539297))) (node (node (lf 1324087980348203014) (lf 6715425569931664982032) (lf 1071967769371410506) (lf 1324087980348203014)) (node (lf 1486237360290619402) (lf 9371909854331165917228) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16712106168) (lf 76968364376076) (lf 16712106168) (lf 16712106168)) (node (lf 878294296514854936) (lf 9076870023447705403414) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1597587) (lf 1144003925751349272) (lf 130849265991706) (lf 1597587)) (node (lf 1342104577880981514) (lf 6420169582758764707864) (lf 1126030756914511976) (lf 1342104577880981514)) (node (lf 44535523106831) (lf 9371900848231422787630) (lf 44535523106831) (lf 44535523106831)) (node (lf 114852675792889672658419772) (lf 891789696731480076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 112709673787531) (lf 1116985077504344104) (lf 135247849472036) (lf 112709673787531)) (node (lf 33538661834773) (lf 9372080980121890029592) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 639588115115261964) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 78072305303566) (lf 3293461) (lf 3293461))) (node (node (lf 46731190542357) (lf 954863187500105782) (lf 1107994367903711270) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 6715425577628246376478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 860197) (lf 909835981346619425) (lf 860197) (lf 860197)) (node (lf 3440961) (lf 81367216209940) (lf 3440961) (lf 3440961))) (node (node (lf 85232590957988797898440714) (lf 1144050655733727352) (lf 945866977925742660) (lf 85232590957988797898440714)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 945830694041731080) (lf 2007157) (lf 2007157)) (node (lf 3187075) (lf 909809593067290646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 115454224400410) (lf 1543626759)) (node (lf 129754989961356) (lf 6346436649659320827928) (lf 129754989961356) (lf 129754989961356)) (node (lf 1071970524325265550) (lf 7896107282434980642868) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14093889002893577404478) (lf 8781316789903305113614) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 43433863553039) (lf 963864889196724268) (lf 1098987168514752548) (lf 43433863553039)) (node (lf 1499191) (lf 9371702679952213475356) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 78072305164302) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 8781559984283183562766) (lf 3375389) (lf 3375389))) (node (node (lf 954848893111279762) (lf 1080966176089964602) (lf 1099009158747635750) (lf 954848893111279762)) (node (lf 8389107741) (lf 7600977379558972555294) (lf 8389107741) (lf 8389107741)) (node (lf 7584194605) (lf 7748272096877392019464) (lf 7584194605) (lf 7584194605)) (node (lf 3244363) (lf 1125981278890770452) (lf 3244363) (lf 3244363))) (node (node (lf 10551816850933027127318) (lf 9371648630159615164432) (lf 137447141605444) (lf 10551816850933027127318)) (node (lf 47834057990151) (lf 7600869300864496861228) (lf 47834057990151) (lf 47834057990151)) (node (lf 69827109511255) (lf 945830694041976840) (lf 69827109511255) (lf 69827109511255)) (node (lf 3441023) (lf 1107967979624480790) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110512261177481) (lf 927831144039825438) (lf 1071972167417741338) (lf 110512261177481)) (node (lf 130854635823246) (lf 6641611576436974796824) (lf 130854635823246) (lf 130854635823246)) (node (lf 133605361377491) (lf 7822347328837284118582) (lf 133605361377491) (lf 133605361377491)) (node (lf 3162371) (lf 78069889187854) (lf 3162371) (lf 3162371))) (node (node (lf 927837190414786698) (lf 981880387217866798) (lf 134148204068900) (lf 927837190414786698)) (node (lf 1107989974287310998) (lf 7822239228152575868956) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369947) (lf 8657600538) (lf 8389369947) (lf 8389369947)) (node (lf 3309863) (lf 9224443971639603740686) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 927853684363739212) (lf 1071965570347876402) (lf 84023517546408279781031942)) (node (lf 4228309023) (lf 6715398561528040243240) (lf 4228309023) (lf 4228309023)) (node (lf 69826572574767) (lf 675614712641273864) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359063) (lf 945837292588253204) (lf 3359063) (lf 3359063))) (node (node (lf 29140078338053) (lf 6420241635954756255760) (lf 1071965570348154950) (lf 29140078338053)) (node (lf 99135754527527676485861384) (lf 7896107278036934131756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9372063017957968363702) (lf 639588117464072204) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 900827137522073616) (lf 9076707893861119770646) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 614411) (lf 819747502097350696) (lf 108856349081636) (lf 614411)) (node (lf 11879686313) (lf 7379517368183718068248) (lf 11879686313) (lf 11879686313)) (node (lf 14295908500) (lf 7896161339924160348238) (lf 14295908500) (lf 14295908500)) (node (lf 3178765) (lf 1098956382188896270) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 954870335466537012) (lf 6979731494) (lf 1812111379)) (node (lf 12416639129) (lf 7895963155152276619294) (lf 12416639129) (lf 12416639129)) (node (lf 1695903) (lf 111055640772641) (lf 1695903) (lf 1695903)) (node (lf 3359023) (lf 891794094777647124) (lf 3359023) (lf 3359023))) (node (node (lf 101715094462601) (lf 981901277938794580) (lf 130849266532402) (lf 101715094462601)) (node (lf 499745) (lf 9297978760649094119464) (lf 499745) (lf 499745)) (node (lf 1974385) (lf 74773770223624) (lf 1974385) (lf 1974385)) (node (lf 3309935) (lf 1107967979624284182) (lf 3309935) (lf 3309935))) (node (node (lf 22542605918217) (lf 7379517363785671557136) (lf 9003083075740035301450) (lf 22542605918217)) (node (lf 981897982089117834) (lf 7822230230848925761582) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727731871803) (lf 909804095509135372) (lf 68727731871803) (lf 68727731871803)) (node (lf 878297595049787416) (lf 2550431770) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 2483101701) (lf 774708756574732316) (lf 4563812378) (lf 2483101701)) (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 9372080992216517935150) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105067245805) (lf 1098955282677530636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 115454224400420) (lf 95118293082253)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 76968364351500) (lf 16577650839) (lf 16577650839)) (node (lf 3293463) (lf 909805195021025294) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122309) (lf 981891933365026870) (lf 1107996566926999590) (lf 46732801122309)) (node (lf 16778756283) (lf 8043591150937750011934) (lf 16778756283) (lf 16778756283)) (node (lf 958501) (lf 1098993765584617505) (lf 958501) (lf 958501)) (node (lf 3547567) (lf 81370840088596) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 6198790635077291409424) (lf 1107996566926999620) (lf 33537051025429)) (node (lf 5704851525) (lf 9371909852132142661672) (lf 5704851525) (lf 5704851525)) (node (lf 8389566517) (lf 1125974681820905480) (lf 8389566517) (lf 8389566517)) (node (lf 3309947) (lf 1071939182068547606) (lf 3309947) (lf 3309947)))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 134148203773978) (lf 4764917767)) (node (lf 4228243495) (lf 7527028270378879615000) (lf 4228243495) (lf 4228243495)) (node (lf 5436465169) (lf 9371864822732938641460) (lf 5436465169) (lf 5436465169)) (node (lf 140204578889919) (lf 675618011981463566) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 81605370651179753903570950) (lf 1116987276527599660) (lf 111057654333476) (lf 81605370651179753903570950)) (node (lf 34638307680295) (lf 7822194192156302082076) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 891794094777704468) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 8781596013080202592270) (lf 3490077) (lf 3490077))) (node (node (lf 30238650343447) (lf 918844286085726280) (lf 108856349327410) (lf 30238650343447)) (node (lf 16980091067) (lf 9298113863140357341214) (lf 16980091067) (lf 16980091067)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005)) (node (lf 3391821) (lf 81370840334356) (lf 3391821) (lf 3391821))) (node (node (lf 12819095703) (lf 6641539514444890226704) (lf 1126030756914511940) (lf 12819095703)) (node (lf 963883583378350274) (lf 9371756731943835041836) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1684412239320891446) (lf 1107960283043233800) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 734170311808974864) (lf 82470351962134) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 109962438312073) (lf 963877533244899358) (lf 129749620686874) (lf 109962438312073)) (node (lf 3288719377) (lf 7527055291976643887128) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056095482002) (lf 9298113876334496874550) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3260675) (lf 1071934784021938190) (lf 3260675) (lf 3260675))) (node (node (lf 82208726765350394861289480) (lf 1135002774548742190) (lf 1108015258624950308) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 8043699236229295472668) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 8657354788) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 675621310516346900) (lf 3522857) (lf 3522857))) (node (node (lf 118209782161559) (lf 981896879892283468) (lf 945866977925742642) (lf 118209782161559)) (node (lf 8523341855) (lf 9297942731852075089960) (lf 8523341855) (lf 8523341855)) (node (lf 1648379043718479918) (lf 675614715459846152) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539291) (lf 1107966880113295380) (lf 3539291) (lf 3539291))) (node (node (lf 10773132750418941878276) (lf 7822194185559232315408) (lf 9076870049835984470086) (lf 10773132750418941878276)) (node (lf 13490503816) (lf 7896125292435443646508) (lf 13490503816) (lf 13490503816)) (node (lf 66528440393833) (lf 675616912335618060) (lf 66528440393833) (lf 66528440393833)) (node (lf 963859940119330832) (lf 9224317875248083648534) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 111060205011083) (lf 900812295390167080) (lf 129749620146212) (lf 111060205011083)) (node (lf 16174686377) (lf 9371765728147973521432) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 78069889286158) (lf 3244303) (lf 3244303))) (node (node (lf 3422740499) (lf 981891933230809140) (lf 135247849472038) (lf 3422740499)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 729121) (lf 108856349179937) (lf 729121) (lf 729121)) (node (lf 3309875) (lf 81366410887188) (lf 3309875) (lf 3309875))) (node (node (lf 32437673631771) (lf 981902377450422358) (lf 1126029657402867762) (lf 32437673631771)) (node (lf 401441) (lf 7600959370658021179432) (lf 401441) (lf 401441)) (node (lf 111225898279994892218925104) (lf 891787497707962376) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 82467935780886) (lf 3457393) (lf 3457393))) (node (node (lf 57727649128457) (lf 7527172381168909221904) (lf 9224471026222716846154) (lf 57727649128457)) (node (lf 59928551710789) (lf 7822239238048180518958) (lf 59928551710789) (lf 59928551710789)) (node (lf 1702429936633724986) (lf 1098955282677268492) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 878301993096364056) (lf 111055640756250) (lf 878301993096364056) (lf 878301993096364056)))))))
set_option maxRecDepth 524288 in
private def p32384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0626092228cbb197400645df8bbe16fa3c5c7750f151e763ba879ca6ff0ef49b7d2330dc549f6020927d24411e269b787268ee71e243b9537da4aa0fba9bdc62d0bfd49c60339270a6f301d49bbc4c307dd4dd60f78663801a198c36b530986264c229aec04126b94dce39393718c5a4dbe3c487730ac14db6112821aa50b01dc942536b8bfe4a7422a46eb8dd617fc38887a0a6d30ef4392c00d0e4a1e6432c52ed8f324bb29b3c2c50da14d962848018a6c718b42b053618e6a15843b8c7990ee14d7e20a83eea6bb4a0c0f7535b88fe0ef2924c0772491100e201822b25374a6c10d525381fa06d401b867f81860034929867ea6b3071408b82ef02e54d5e13c80eca6ab157c1f592470eed4d4e14080eea67f0d2c313457d8caa15f230dc3370c354ca626b865103860cac2fb818d06a24cfc30d503187321104204475f8a064ca40dd46cb831a17dc141903087a712b41cc83d2898b06dc262875f0d954d46255814102dd4d3e14e82a51e514a2e006928b03254d362c78397021611cc22e468d8a061a340b75327822e137c993534b8f061a3e3b6868ea69309b422580e0a68f049c00c534589ca4cb430e87ad0d7f1db435f53438b16143a9a0c393084e0fda918c393021a163c918533f8f5e06e4339c6730d954a7e94f857e95830c5410d49b7958226dc04689e09583021c0448ac08d7307140b986b903494cf62f8831ca6770bb40e284b5022a05ba36ec7810db94c9e0e39326a67309a49985337870605c438b86a78f221a9a99ac16100314cce38b8382a60b4c141c15331838e05cc072868b8d4e1e44345470d8ce61c32383c7b30e0d1e563ca86ab8eda1aaa997c07d00314cb619b81a6a657042c22d53298d821d8a346c6a70f221d9a337c66f0d191d7e339875e8ef71dec360c7b30d814c9e0b986b9034d4c962e093238df21e1e3cc87868e0b1c1415553218daa4964144531f82ea04240b3531d897a4c4a98dc4c1262504ce09985ac8d2319cc34852cb838a4b2a35cc6b90f4e1a923bfc66f0efd1cbe3c0872e8dbf19cc36f409d813a006298cc52104094c5e136844b0afd1e963d387a48e431d8439047058e0a1e443d446ad8ce61ab298ac07107d54c4e1889265820e4992988c4550e9b00343a687750cbd4c3e291856ea61b14941e2530b843a1b943a54c678622319a623c4c3188d4c2616186d0a60f0e0c2f193058cda1c5a1e2c39307894c0e1c592c0a5c30c9c970476b8a061dac23847038a061c0c31a53018a0618e4381c7b10ec519ae335870305594bfe19e81aca5fb0cf497dc36107214be61b482d2a5ef0e3c1c3824ea5eb0e2c1c38318a5e702dc05a8a26a5e3163428752ef86720c62976c72507754bae51680b314c11c5638a83828af315e42af52d9a5b20e0a94bc2e1252d4ba61618f24a5cf16442ea4b7986220a323c7c6730edd19b6336878e96af2de41ae8b568ddf1e9c37742a7869e0a9a972c0a5035d1dae3b287538f4e1d4a338c6710ed6140a971c33525c54b8626d853d25c14b8e270854125c308bc20486f50e871db43a152df8de61e043d552dd841e064a96dc2e10b7a0e0c31c92d98e261ec63d987b08d331e6434c52d3a1a212fc86342a7864a0b84141838325a60a9a96bc7a70e054b56156838325a71c0c3d38714a5a30664967c74b0d5f1e2435752cd8a1e163423a5297865e4a5a965c1a7055a1aec964c7910e094b1e2c8850ea58b0d04158529785060d3c94b82a6a587066495f821aa5830d8418c5273a4e61a6295fc6b1257b1dd4373524987d6492410d52bb8836462233ec67d0f321cd295cc7370e954ade359879f8ec21e7a95ac0c325674aac39352b18a4a143a951c33725454abe06192ad8da64aae3c4867ea553148c287465b8e4a196c39a83eaa54f18ec29185daa54b149486a46398c9e18e2951c65109ca0e0c0d3871525431e9c35c529f87061dfc3c087188cc3001400181990d62198439c83eea53b1d2c3cdc7890f351d5e3d98756a53749249265299a49e1b8a94bc7030e0a19ac33687150d760e0c27d81a6a52b1b5434ec7750d3949f693e83b88e531d84394529387de4a46924821ca51f01bc120821ca51b03dc0119271001a4a2e92986aea4e303dc93852898e560874334c6690dd54a1e3748665801a198e3328662a50b0fbc9249236a47b48f41dc46d98cd21b62941c6d9077a19a439552818f3219f2368c6d103dd49fe24b8168a4fb1ca43b086d6a4f7115493cd275077949de24183bd244649d639292738f321d2239bc7890e6d1e5e162828c8d271e5c3495271833a065a937c2c509064992936c28b24c6114a3a7c7610e9d49ae3ba874ca4d301040f6526784860862932c455051a498e3a787610dfd498601c824703dd497e0f686d18da2196c37c828ca4bb48a437c46cd8f2e1b32095c12b0031496e14e828a8cef1e5c33b52598eea1bf292bc3ed24ab003439b92538f121972928c0e700f2035a927d22903d5493603b83eca497491c1f752498dd2491e3b0873aa48b01d41f75243883249061f7923f877a48f69198734a47701e400c5239a456087291bc073043948d6374821ca4671e6439246e58f121b92918c49708bd48be1219225245b07bc915c6e324531e64368522788320ef2912c07304860872911c10508a9488602081eea43f111c135852f0af9) (ReplayFast.packedGroup 6 0x18442c68628a93b15bc2ba949b84ea1622a4cc4e70789525e17b82d2a7af12f49eb549586b21c72a49d153079a4512a48c4bd08a9523e27484ef08bd5236241932ca917133c9ec54898e2e0802a43c41d07dd1716a1285c50a1d19f620e83ef0cfa030aa42c4f709f215d2a41c27706760e42a40c4c30bfd5176293945ca8ff1d44228547d80de199aa3dc157077a1a86350872aa8f3148c31d85d4a8ef1484a3ac5151e1551ce26783f4a8e30b0c07f946f8cc607b2a36c347035951ae2b780cd0ae151a603e83f4a8cf0c0c2f7546582b605e2a31c2670af551861a485490c4d517e14080f0a8bb12841e24ab594722da408b8ab486431644954431f86e215ba15ac31f070a0c82159c2b507160acaa2dc03b0771516625b841507ed1c0e1af8702a8af0d7c31b545586be1c72a29c7b10c6d514611c92bca89f0b0c01e86d0a89b0c5410e544b81fe0b0c1445449892e117a942c4c3062a4a12a23c06f0181511691983b8a88706cc11c80daa7a34f44061533180964cc298ac41b007648f498a529180ee4a44a18544183f207aa949c077252549b6083926ca78f01dc9e383eaa87f06d4061543d884e50aa375c6eb043950ee0fc93fea873091c01c81eaa86f225444d855710e150d6470855511b550ce3d2871aa497492c374543180ee0faa1f4c41507d150be051840ea85b1dfc3dc542b80f6102c1f9542980d20862a13c03528391a2639f8688a84b0be42f6542383921d943b1866f0d4e038c1bc8172a84306ac0d783430271507e19e81aea83b1c941dc53bf82064efaa0dc36928330bdc16a541788320faa916c00924594efe18793bea807041ca0154158f4a1c52a09d2870435504605b80e2a81f0b1c07f828ca81b0b24720540b86321842a04c5250781501e747824d0721501616281e8a8070b14144540188ca3c8a37ec2890dfa08623c5c78b0da94ffe01e81eca797040424382c927954ff624193b6a7f712fc9fcc30f24c94fde96c8636a78f4f1c39e453f861e4af229bc0211af114d603b85370a6a14fc2af82190cd21de29fad2590cbd4fce9f98021003a3c0a9f9cd7d0056350a9f8c2f90bd54fbe10d93ed8dfa0a2a16ec91905b30b741c382d8a7d7040c1878796a7d300ac78053e7896e0fe4926538984724e229f2c4b708fe4f629f1c3d70e5e1d929f0c233107d4f7e00a850ea7bb00a478c53dba20a090475053d98b2a117a32dc4190cb6489a9ebc3ef27ab4ae422953d38c561702996c4bf26594f4634186e8a79f1d34228453780ee14da9e6c51121414f2e01e8156a7930b2401e81ee8a6f0fac9aa873d0a6e4f1e3348218a78b091410c53c38e924f0634c8156a77f0b1495e53bd882a06cc06d53bb848200e40f753b9a45a08629dbc04107754ed60ba805ea76700b400f8d92a7630a7414453af846623029d6c2d505ee05929d5c5bf0a6207b29d4c241043148fe01d841b247e0faa9d3c69d0cbd4e960178664a747199437f8288a7430d2c0d8539f8c8215ba9cec03f07754d662889358a73735640108f7ea733120c2438f80a72f041c84453898c5615d29afcce50e394d6628d851921414d461f7934588fe10541e2532d87de4ae496d5327897e4b6c95c924ca5f3098499952eb820e01dc97552f3a7120eea976d2ed0cb14b2e01d92caa5d712fc18783ef051a1c0439e52e18aea12dc9af52db897e488a965c41b07794a8e02a80eea52f0d6496d44c583861312818c26725c11e9e0e293448f330cbc965479185ea4be23c0c1c5252d1dd625893268edf4bcc975476d838a4a8a3b4c4b126b10f4e22083d28ecf071c9a8476189b640c230dc6510c351d6e0e2932c8bc7194c2f141a5838a06920d3c1c5034d18d632786348c6f193c31b46318c9e18c2319c64f0c65037e0e480de8bc3194c2f046178ca2185a072c1c901c903860e480e08aff19542bf4173838e05ca0b7c1c702dd05b60e3816c82e3071c0b846198ca2186230ec6510c39185632886148af719542bd47318eda1d6a388c76d0e611b263b686c88ccf1c4433347018e221c0235ac7110d691a8638886a08d671d84359469f8ec21a7a34bc7610d2d1d1e3c087468e831e043a046f38f021bca3acc7910eb11d563c887548e5b1e4439647098f221c223aec7a70eb91cfe3d3873e8e1f1e9c38746b18eea1ac234ac7750d2919d63cc86748a071dbc28147658ed2140a3b1c7670a051c6e3b285028e331d8c28143838e360e0a32bc7190705003632b800c8ccf199c00646598cb200320dbc1c3036d06e60e181b881c7072407141bb838606ea9a4c1c926914c5e32a9316a6570e5c99543f3872a0fca22dc39708b511661cb8458a43f195490f43c387260f0a1dfc393077d0f061c983c088bb0e5c22e445f872e117a1f8c39507e10fde1ca83f687eb0e541fa52e5868e4b9238bc3830e2e1b6e3c886da8f1f0a3437e821a8e3b0e0c281878f0e391c4e38983828e3f0e0c38f871ca57b0a3410e86fda57a1bf29cac52508660f129c9c07901ce02aa9c8c4b708a54e3e07380d2a71b0fbc95c8454a4df145428b92538a22428a12bc10724dd094e129838904ad1ece03692528def1ecc37b538b820e1142920c5950a1d1e7e01d92408e7717fc3cf873a8cbf197c0065389a4661be29c3c4c108a54e1626084548d0b1c443425383a55e07ba341c7610d05)) (q (ReplayFast.packedGroup 6 0x4ef29e0d3c10519572e20d87b2ab93055c0c6828cab8f3f6c0848f56ab8b0c4410e557d80e655f2ae1c1091f9d564e0399592ab83570408581091f09570676e810d1e1148f6785810b2191347678381091f051c9601f872527390fae91e83ea9a37346c68e8762ab7f00b40138df6ab7b3c1c08590bcab7756cc6f955b1804e56c2adcc22b0435566e0da959aab6f3eb40848f2ca6b710549ad55b58c761842ad9c02500463c0aad8c02b1bb556be0338666a4eb4e7493a914eab2753a41879592ab5b03b402c5595878e5652ad5c0650cc94976a25925d287556a68a1810b2b41569e7fd80291de956960cc86b30dfd4ad601d92b507715576007955d07ed568e24482c728f5568684480291e4d567e20f82470f65567601f8f7aa7d300b49f4559b8912055aaccc02d00563bfa788c02d00563c42acbc03f083e09140da9384ab2b037402e55938dd2086a05fc06d0076555c0da80beab231ba464a558fa556030aac6c0410cc9562e01d806d0cc95626821830f229950ee161943aa7834f0437c5587a52a4f2aac2c31325a1560e0738058aaff00ecabf55819e1604247c340bfa56602faabfc06d0ccd55f6187821aaaf704247785563aac63c4277ec1091df95166395875128b155e61948774aaef07e493455759f5e0424797557382123ccaab8c3cb1b0955be24183baaadb42440fd9072aad73f840848f5aaacf559c7c4556988ce350aab3c1091e1d559601a83cd0771558e0848f8a83131d2493286990312055a992c2c72649558638087a08d2b199c34a875108a549e601f9278aa4b12fc03a9524aabf05e402c555d801e039c27680d4aab709cc1c85559803e00a46a44d7580e635d2aabc485007e0ef293cc48524f2453a9cec485273955560d680a6aaa709ec14080aaaaa3139c1fb554f82025536242803f24f553a601f94e8a8ab0ce41584c2f8386515258fd26308a12b4e19f831895972b2c5698a9f03062c7a569c18d15a52b2e5658c2f03022c62aa5c33f03595526081828aaa8f0c3c145554589de0fdaaa1c36d0ae9396631d8608962f309c58b814114d52c7672d8e5f08323962539d543163a04fc5394e419c820c3c71d5543829a050c514554188fa116aa9fc27301dd54f607c828aa4db12fc187926caa7712fc1f6514f8202453aa9cc42529a20fdaa9bc243288151669119459077954d618a92248f1707e43c5544b853a512a3c5c03d059207b43c585deaa670f2c9db5531877a516422a54bd899e52f41fb5257897e01d492b552f80e60c3c9fa925aaa5b0adc2ed552b851a17fc15b862b0bb554a618984c124d9549e13a824ea8ff040401f8485299e51faa92c74d08a551563279454a983041ca6052978c9e4a5aa80c4b12a014cde0e39336a53f072494f5307838e4c1aa72c1c929c952c603894b0a70b01bc9c25471807a51c2a3dc03f28f51c0e0e18702a77f01cc9df5031888640c2a88c34f2a2154261719508aa070724a81537780e64dda1fec1c907f9523603a948ca5a30414968523f80e248fa3d3c3370f4d546e136951aaa1f0984a87529b80ee4a6aa8bc109003152ee07d94baaa0b16a4a8b54ef896a5412a59c44b29dd083627294b2841708341c7820aa95312d4a545449821a5122a32c2f728c94a9e2c892a6a8f31644a3c5523808207aa30dc4e50c351d6e272875aaa430c142f7551f860a05e2a8ec389071e0b4aa8dc44b01c24d2ca77551989120eeaa8bc3450c495456137824eaa27071c1758714aa230c941708656aa1f15642be550d84e2542e1b4824eaa130d7425581430b7a541e0f08171059e1c1c351550585e2178aa81c32704ca1c7aa80c11729ff05cc23887530d494cde25a82f1266d53f6272861ca53f09b4225929ea9f7162c9548586a9f301d425f94d295a705fc56954f7858a242aa7ac523268553ce2c9849508bd53c621683f6a9df09b42bd54ed8c5a1702a75c07b08160fd2a74c0ff0cc9539617794e4a78f107412293c6a60f0bc425a9306a9cf165c2f754e5809209a4a5b8172825304a40bc537784864efa39dc0750626130c9bb862d0e75538ea6680410e560ee2a70c4b707ed537e9d48f1108ce429a9d4c46508d23c0a64ac06f27512a8e0e281c9038626cc02a8aa2811f07140e48069011d323ea6f8c9503f2323aa6fc1f703fa33e2a6ec2450abd536e012802d081133b6682829d19d9536602f80eea9af09e407854d580da040c33354d3820e4c42a68c4e72619533e0398666a99b0104333532d80ea4cb2a65c341055d53260028001036a053a9e8c34904de08c29c2d3d104394b469c284c125a1531e2c6861f0c1d100e0348402a98b15942c346958cbe1a5492c812303060a2aa61c73d07dd530637d874b0516114c1478461027552fe1f083bea97b13bc9ec54bb88ce114a94ec453253a17f2987c63b261d4d9e005800726cd52e624282c324c91ade0d281b70d821adaa5bc6a7266552d61af81b8a9670cdc30c4237a7ea0a3211ac235071a08daa58c03b08364da2a57c26d089615f2a56c2f1096a05c4345c68b01c552ae059835b03750ff622284db0ec50fee1fd83fd0ec552a617885e0a70f04149c354a780fa109c1f954a5885a0fca8a7c48508a13a4e74994a5083a107c8a754a5a2c6106c8ab54a38b363ed2749ce991d22106474954a184e60334076549f8c1a) (ReplayFast.packedGroup 6 0x59e2932d3f50f2d448e28a91228e4348bc86541e78a42079c95c43e98a2a571a0f3d66b07d2079c290967120a214549bb92a483cf4994b3583e903cd0f0e09e810e83cf14840f390510a3a55ec1e186ff27d50f0e233874f07864e1c390557b858a59420f3c02b01e640240f390c52cba57d4a3e8e7883cf0c3c0398467005603cc25f96512a4a52ec0f3930aa4cb1484932556785ea0b52a70c073061e08da932d66b07d24994b0f53fb8a2a5602932c5252ace00f4161957b090e41449fd922f01e6003c86095e5061e109ca709264a7f7121c9fd557bac6a4022ab3d57b2c5a4ddcab3567b80423632b0fd66b07d2587c161967b090e59f498d851d2ca21c84161803d01e6003ca9c95f5245e579673a830f2bc959f6b3583e92cf6587c24382c301e6003c28e90072cda402c788931d200a54e47ff567bac3e0b0c0079009245e594487295392189587eabd962d061e4fac16286fb2ca21b9468e92252c3d59e623b85b2acef017c02d827d041159d63a4938aace71484b38c51521b159be122944ca187145486d4721a18e59b486143c388ce00ac00787210e9e0f0ab36c017002a4bc2b35c5212cd3145483e5667807201b4930c66324c14b3e9679270accb145489656638c3e16cab30c2c524c151f601c947c842b0854146565f8e024faab2ec4670056003c3a88723078752ec9c584b708fe0fd41e183f9078e0eb288dc5152235596e28a9014acb30c4c9c39263a4c61e5ab28c4bf061e4bac9a29264ac9b147486bc51521ad589628a8e72abef145485f55e38a2a14748f855e180ea01b47595563836a0662a9dc52121790fa61f493d58a424ae628a90c888f7148480043e98a4e0fa421195e087d3416495c83a90a2a147429083e908f543ae25f93d52a750fa629396432ac6430c875907d05860fa2ab1c5272c86005c00a94f520fa0b0c91790c107d2439a95cc5150a42416423d80f300e60c3c11b907ca41b14648694237807a0b0c11b51ff8a4e57da8f5c2450439416629090518a2a400a827c401044a4a6a788c03d05863c4280cc077062208da7f3c515209d3d862ad85fe9e230c44af14efd8a2a419223dc47b005a00acae0847b0a4e005c00a850f0b163bf4084851d1e213bf67b0847b002a149c00b850f0b223bf27b0c47b0056005429380170a1e162cb264efd8056009c001851901e60eac28e85151fce0c4c2609387253a1d2c32887a70d5e065a77cc4bd06224a4a23dc52108f53b063ab848c9c730a6c233952888f740642938017002a03ccb2b945d082a11ec28785910b163be477e8e392bea595428e8ec09c7303cc71c4efd8a3a483277cc51d20b138e671c851d23d538e69bc873d0cd25892633c243250911ee293965728ba10540849019002e005428785910b1611ecafa8c671cc2130428e8e3929761d44a6a8e769c7303ccb2a8e389cc314748754c67abea03cc837851d2caa398223dc10908f613446338ef909823bf423394bb2a521d2c14f873726f2430a77ec51d2ac53be677c92b90a3a47fa77cc51d1ec1319e8378c672ca24142633c1091df23bf425e8465056a319a837c51d20dd414628e9050acaf14547c3565580720c44037960aaca70444087564d8a3a3bf2b12c70100ee0c44333828d03ce087282fc51520bd4066b2285152c9a406483d8527021216d400b80150a1e162cb298467226254a414f9624aca7147479150198a4e005c00a93430a3a4062b28c4bd29761d2c39b964f80ee0fbab26c5151f35592e03b904eac9312fc8905647853e54a2b22c5272c87005c00a92c6ac83146482f563f81ce35aaa26c073289958f618a928eac770b1cb0a563985860b1c894562f80da00dc0da962f0cbd578600795e09dfb3bf47ba559180de5642af8c06d006e06d4af8865eac6f13d42ea5635a1ca4214917962cac673cd40848fb6aae755cc7d956319fca04247af562f8d3a055ab16cf1302123e32b15c3111b1d58a6372821f2af9589e72481091c692c7e2438b1f281d5896842858b2105588e31c9621837619ce33987bc87d312f418883e8ac3f003ca9c956687d303cc14692650dfe11fc92383e9078943a62c690e8aaf755ec7b1561d89860fb22d8c4770b61586e188901cac330b240f6561786da0b4ab0acf770586406a309c613051e16ca917c03d061e0b0c9175375807a0b0c9ba561380e6489401e9286ac230a7c85b560f89424e52b06c1f9007257faac8c0392b21582e943928ea9ab00e4a6a560985864e8a2bcd5e7048e15e4369550385c6540ab03c2410f6558160da830f2709580e1138218ac0332ec1c155ff8cc650e2afec49b08620f12ad2d5a5051957ee1c48232abf312fc3a8873d25b611fc1e2841524894ae625f9245257252eaafbc49b085e0f12ac8c6652b2157d600795e8abe71334af555f18d620662af7c74f0f1957b61879224abd7108c1fb55e9884e5782af3c2c324c1579612086d0abc7090c36855e1a9320fdaaefcfa702123c9aaeec1fb03d53cae8af810b1e5554ee03a953aabb7423c0868f7caaff3ebc0869168a98701d420d957f298557667d581091e55575e17c85ee8af31dcc2bc55d5a2d2042c79755b7ab6e04340858ee08f3f106c3cf55d3a00204347b155d1a13e04347bf55cf87f24e4aae3d5c7021a042c77555cd9ea204247e85059a0b204347ba53bd8472))) (q (q (ReplayFast.packedGroup 6 0x5b2c0e481c30352270c04d80991376555497f8385071a2704107824f137906a60e481c303525ae44e041a981320fe40558063010207240e189bb2d8e0bdc15b820f137a54344dc96cd02ea04b409781a9137e2714b4e81cb138e334c6548cc720620e9c66156cd838607244dd820f137a54344dc81ad06865b0c4df4099ad8e0d1cb6481af013207240e187c70f8a06b4b65c12500315b1e0e381c903862674b6396c9868e027c0d756c78392070c0e3899d144a5ae4515820f144e0da4b62c273049d5b0e0e58cd3061e3382b60c33d06314d5e04f9356ad7f02840d74d1381ce344a68fc05905ea5ada689c36b266a0702684c0a10821330e07e8037274d330625f8194997b32f46848cc108da347a65eccc3197a11a46894cc388ca119c66156bd83964b4ab50c3432d415aee1b59566ab5700e4ad556b7868e0e4413b96b6ad730cf496056b784f201629d3d3a728fd5ad603d9516ad670d6c0dc52fb85e64bea9f6c30f27da55f2b58c1050cc95abe12181eaad5b0c3c37486ff2afa4eae0ec828a8f0f1e1c91492330082120c16293ab27f95aae9f5807327e9591e2349646962f06bc09a4a7394e62c5ab54c13102f1558e03680fd2ac55a9e72e8eb309863b12a00d4012c93592425f84c1234159268d684c3232d50068219037097a40d2969d12b2016400425e8ffea2574b4c26184c12179404e89d901709864472808d0112256404c2619118a023500426084bd20215006b24901ca6c71cd4893c77126c53c7678e9105221611a478c4f1da24e500478e512788da119c89356a581a613dc06b56a3864a5a8a386c70d0f795a8e1748712ad4304b40d6569f850203b2b4ec36904ea0e429cfc525085e4e7aa13c3cf284d5a6e2d68345055d0fb6035840107d95a661b582d4ad2f13d41fb5695860a17b2b49c4f10c215a4647588f3076223e2b47c241048a449229dc8db113e14ec46f568d898257c2032c06524c15a2e0d980c2ad1301ec6f355298a2a54a215dc1010575598e29390d8aa631cac3a89530aa5f040ca97474d82061d32b2cc1052cb143ae08290ea8f3f01c43cf565180f657aaa80c4df2a014a7e32a929e8e07193c3815609872a49023d3c6510f4d56ce01395b2aa1f10f4a8755e981ce0172af2c2411ce94c361ca807d2619157632a864f0ab955ee34780e0aa531a54a9446bd848201bc9ba46958d2a041c35e53fb872648ea34ad3fb0d2a00b401394d30a2a41f4161922f254a4354b2890bf2a9b01eca9c54d38a2a37e2a27c5151b094fee34a802d25bd4f4e12092bca79f0c3c9e0c241289d4d9619d8318a65f187c30446958d2a59aa991c0110a1d4c369b284baa263145489852758a2a3a1a889c51522251a5608394e08b7f066c34a4191884a4c320c5c30f251d062601f8485020e0b0c2df81890322062c9e045bf858600fc24281070cbe534c2df8236a02b12fc9004c8d872600623a6c0750a7d1c8e01e96088d2b0a3c09d469389de176a33bc0211b1d12ee03e95e889030e5499743c98c3e15421d6c2c52775003628a800d2a510a5e28a916085271484b2b400d801a58b20cfc0391c89048630f854c81231634abd400dabca067c2338521001a1454858802b01e659ac0209525217d0036290851520fa0c3c03985150a325a24290819f08ce00ac079800f0082533486986950cca00349e787510e460a4c14b86e90cee1a4c24094bb246e553425b84bb047608fc1fa94eb07f237e41d6819d01220f1c1e683c90242037438e816b00b632321cfc52125bd067e290819f27f508562c69662833f08540cf95f4842b14540cf90150e9a03cc161839f05761b5c37f821524412c7e3c393d28e9b49d40cfc0f30d7a067a15dc74d007e121415d93ce8b7f1a740c68156831300fc24281892445067e0cf95e501e6146428e851526462c7c23091db090e47648ea91530b1a0b1c30f85be963f57940cf85152646454c07991db061e2c7a991c017002a0c8488991d7245e454a2dfc5b30b5a0a3c2ee8289264616fa2afc24303d614bc2af554d838a5532ad7c1f124d155360e38120aa531484801547f8386071c0a7419f8a2a14840cf90028bf7193c32885faa62712f420c954c873f1ca43a7939d073e453a93ad5e50a2a41223adc27f0b09067e0cf852121851af635e874d87560e8c93a46bd80e651fc15dc39f0e49067e079968905761af428a95750a3a14642908467033d1af618a8073098203cc226813d090a00fc087938102221d2c3a886af0dca1e6ca6795af032e48dc0d085fd005a096c199875b0d7a1bcc28c822e857703cc29082bb27f6119ca94829f0e990aee15d96888e9b14640cf46138c26197a160c74d29750aee0398313098203cc226813d090a00fc08792232626534c088874b05760b0401386af0dca1e6c0cb9237034217f412d876cab5f009cad756898a42579496fc51521614a762308613a4b21e7414586130bf92b060138df4834301cc560419f80e613049c383150e964a7435786e524e2065ca26821b0342067c12d861d25be08ba8e6c4c12399579622695e4ad0f1b5ca1c56858c3e152ab41c51d0a424252b40c51d205959fe25f9244acfb187ca63967989d6182ab2ec62d0dd558d628a8f70ac5b14542909090ac3f08e4a2655f58a2a409aaf2c52103ce560628a9090aac355842ff557b8c3e) (ReplayFast.packedGroup 6 0x9cc12a419386da0bdc3c1871107aa0ec4555815f0ba60b6a0aac52f0a0213fc1bf837b0aaa15f43c187850e221b7c98c83d681d714041bf83750aaa15f4067d42d0c6d025e04b84f7012e025404781c50392070c4d9881b1546206402980eb1532033c2978531155a053e55785870aca1712067c1c5011e070c0e489b301d633e4a858a9d048232da05ec07b0031025e04a82f7011e07140e481c3012e053c02980cf15322aac02a8aa302c202f4a0482531a4233e41218a9c817b025c05e81c50386023c04a81c9029e033c5538aab02be03ac1d9815482c314c455785d10bd905560e181c51556071c15b950b153a05846538ca500e603f40aa869b0d5e064c1878cac82c3106c1208cf700f6554205ec095019e02f20a7c9b309e626d204bc47f012e025404781c5038604945518aa7076202f66598095011e070c0e281611032206c15b80bd006e332c0ac801919b233fc03d874d1a2d02f604a81c9038607140b0806f056e02f4340869d0d62053c0ba8cbf19b233fc07b830f0325053e0e381c31996053c07e8cd882c3090467a4125812a033e1b5815b0381025e04a82f7011e0efc1e283c70a4e2a8c1b5815b05b5025604781c7038a070c508836b019e070404780cf038a071c0e18a110fca07244cd87e702c2006404b8a1504f202540764097838e071404780cf0392266c04b80ed071a09cc50b820f2582286204bc1c5038e0724047899b0fca1f9c0e18a1102c2033c00c8063056e025c03d8a1b09da13dc50f8a1d07ca32d466d81251a020c3c08192bc824b090467b40cf838a071c04787e50392266c0e18a110fce031499a81c5038e023c0e4899b038628440658a17019e28541078a1906d603a40928391067e13b416b82b509f216443044125838a071c04781c91336070c50880cb142e033c50a820f26062862067c1c5038e0724047899b01ce033c1c58678819f07140e3808f0386084c508408f811e0dac09280cf02c206bc1c582d2819f04940678343035d033e1d0812503521fac1a383a1011e071c0e4833d032a1f043df867b019e00620cac3470742065404747eb868e0e8409281c703921fac1c6833d2a1603b433d47eb874204940d4cb170361065606580c5038e04ac0ca81a9003119ee4d189a1041e26a21a3c3a1024a023c1b583472d6e19e61c782308743023c0ad82f704270dac1694125811e0dac092821185ee056c1694125811e071c0e4812501ce01e43e080590f7e00640b084f70f224942092c08f024a5ae4049809f01d60dac0e381c102c2542c09581951a2606a63f8820f0fe906563f9820f0fed04ae400880300310496047836b038e072468f8059134254344d1820f2d7226a204dc3692ab5026613c8230811f07240e18099011e04ac04d8125032a039ca3689ba832b023c095809b035604960e1812510825b240d44151813e08c204dc12b0132071c0e481c3133a289404f80e9013504ae0478099038e07240e1815106865a843f487eb133a039c09581b082a3023c04c81c70392070c0a880e7133a06a417b8159024a05e20a8c19505ee05440d541a98392070c3e287c70031065604781c3038e5ae4515820f144e28a43f587e90356545c3c896c31445023e04c81c70392070c03c808f032a26740638a27041e507c5154195813201e40d5809905ee01e40a8c17505a60e140d7408f813201e40e481c3011e26ec1a381ae811f026403c80e9011e026e1a38230811f026406480e900fa01e40e381c3144a0bdc029805525fa103c0e18aff16022c140e38a25013201f403c8063056e2c0c0d4830f011e05440af8b09077e0ec467f408f83862bac58281c5011e03f4000809b28fe1a6c357819507ca33a20d4cc9d19b6100466a4151993633342008cc88137070c0e38a2503a200940148afd025a3262047c0fd274e00fc01e809b011e327a04dc0fd038e07140e186790cf61a643588151032a11fc1f283bf1a2d02660e182b72d8e026404d805300aa08440ba812d025e084c031809303522c0458383a116060e646508caf19923354672802519850e86b5f838d01d906a60e181a9044a327464b8c9b07422bbc0e68cc28743075c66141a9838a07240e18cd31952331c01b80fd035251fa109c0992d8e026c0298211025a04bc092817500aa070c15b88410426216c41e88531092072c6698ca9198e339403983a11985084e0e180992d8e026c10881251082014c096817505ee0064423883b2a3a072c97e8cd319c20c3c1d34211ad8e026c02a8053013206ac040809301d602841098211070a06b2420c83f108200621d3c84d109e0062108c2f725fa14041bf81c3056e0e441a58343108a0844107884d109e2cb45958af316620e9c58c484585ee070c41f8841003205641694213813606ac0758099038606b41c283430426093c57d4213813606acb6380eb035a0e1417b92fd03862114127821316192116b63809b00a606ac05080eb0126020402a850106fe070c15b83850696093c4228b11161e2bb44218b0b16260e9e00c81cb25c605646698ca9198e0e74661409b813606ac04d81c9038602644dd96c7056e05d409683a72a1a26f4107941f13810e9e0e181c9137e26ec0e381c51372072c6698ca9198e01cc01b8cc301fa53240d4c69b25561abc96e80bc813707240e187c70f8a5b1c0d489c30136)) (q (ReplayFast.packedGroup 6 0xd4439a873d0c9e18e416c9281245219a43de89130182548ca818c949633143400a8509163209041218e9b1daa15d4a42864109e213ac5878ed908be39341888ec3097a52e258cc50d002a1424468841b08323b542ba864109e213ac76c845f11ae12f47614b13802a14240b28b0d02d215d417b836d05a92c461618912961f0054008850902ca05a458682f701b60b54aa18ed4961b00540b2941b02d12c2e7d180411f1a004406d80d504722bec237963f1bc92c2628f8ff2960f143400a845b09ce1172582c50d002a1424581c48f15ff1f041e24afd9f1a145c7f2446f83ee007c2374afb844a0094943942895e706cc03b8fb71f1a143400a84ed08be3ddc7ee84bf020a0c3c0cc86b32d592bbe0218049041621ca576c8fd07ca0e6c8c34aeb823a04643f24aaf8a1a0acc17e969a955b0054008893303020e9a553c3d9154e1032555ceff1e06350c78583d103f621fa1eec3dd0a562ab46be8d7f07962aaa556c52b03f641d41e88aab929e14b44a6452b912a225c295887e954f142421194992ca12a9649e855b11912a8e28e9088954303a4550446da9be427c866846d1e112a8684c830f20152a76008823506762a7254fc4c3062a24ca54ec0a904f208ca54dc6e90d66065a54cc303041128ae19d823094530c0400880ad015209dc513c053040d2896512829b054a45e2512cf5d053a3cba50fc11902e5286e1a4854504f608ca50cc26f04a12856083828a938f59a483a49c3938645fc18a902893870c44187906693830ec41e949bf937e38541878dec937f0c541888de8937b1afc0d249bb915a0e6445949b5905e0e6441549b38a424b4a043c085010e22b24d4c5212c91266e18c812a928336646e882c51b5124fe0478c8f19ba24560fd8c8a90b709b4071485389e215d2427c4e9297d213600980112561211601c93c9036a4aba0f7c03d03de210694a8156907b10749b183ee8dd718b418a82430dd5206e084817502c91fde1a581ac8fe71fcc6bd8d8b053e350a3f9c7f31b5a0a946a347f3853a0a6c6a847eb9b9e361414e8da88fcf1644ada47c189d2117a3d4d05d062240923c9c913122a00623bed2832a451d5649f89410a1d1d1e9e5944327911d1603e94f08e5f193c1ac93328e47028ca6b471186d2036236ec2430ba51a76332869b8dfe503a340c3110ba519ee20c93788cf30b2493445e380fa52922e9c6652469171618795968aff090444f4565844a0862280c30f042d13fe327871c88df0104331952288431074b3f43eb844a49221ebcb5f172602ec57c43d58c3e16ba1d9c0b3016e2cda1d0c0f70056199a12ac255251d0dfe55d8a1502322afa1bdc241277d0dde20c83ea86eb4fd41454347868e313c0a08b22868f050c09f8b3485b70fe494d4255a4564eea108d24b0431080e07e95f08353164472c419582025a320c9c04f13610586120952282b303fc3914155800600049dc414f8e9e491c079935108a904a67418e8908323a02092c1c3027e0b94a5b816c81d30c541888ff881930e1c1c282ae818f0bf40968178812f0b8414182aa812b025482291cd2389025604a91d30986411a04ac4bf097a4132047c08f06d6084404a408f812e025404781c50392070c4d9881b10320324063801902b20da4a4b40c9838a023c0e18095039226cc0298a99012e03a407388191546206c058850109fe0dfc1bd8043153a049455681950e8a053c09485b502c2055455380c90032056416c41619032206c05882f707aa1ccc36f82030486108455380c90032056416d838506c20264550820f1535053e17b8161029e161c5558aa70aa60ec42104129832a1ea43db81c3038a023c0218095012e2a8c0e489b301ce014c54c8125155a2a7440c881b05ee140427f84fd06fe0dec1bb837503262a9c064801902b204a455481a907ae00341cc8aa504aa042c68d4255aa3e2abc20985330a862ac42cc861c8353056417b87330dbe080c12186392c2e2aca0c9c1950e8a1edc04781c503862a7404a81c91366014c54c8097154602c428084ff06fe0dec1ba804303521e4c2f18aaf03261ccc36f8203048618e42108ab30b9605520c9c3d503260ec42e88aaa83531b74397820307aa064c12183b10c722aac2e98ab2832b070c0e2808f0086025404b8aa3039226cc0298a99024a2ab4074850109fe0dec336872d03522a9c0ca8193156616d42e58aaf0a62178a0d4c1c50386206440d81c913660bdc064801902b204a4554814f035216d416c414f9032206c298814e83531d5439686db0cda07140e188191036140427f84fd06fe0dec10283d70bc60034557951f02224d1c085846f153e0a7468141958e5a19b404781c503862a7404a81c91366014c54c8097154602c417b850109fe0dec1ba80430ab6064c2da86390f721d1c21083b1155605842e885e3155d064e0aa83d50a625094557415587622aac0af82d8824b07140e18a9d0a0213fc1bf837b0a5e04941018205048615f43c187110a420f5a092c52f0db61df4a87921f154e155c27a8ab2812f0254047850106fe07140e481c30086025c09289b31546014cb4f8a99155a14bc0aa8aa701da528413c8a9d1536064c36d877d243e15fc122822b192d064e1bf837b040608141208225192d055629781c9038607144d9850109fe0554559836d0326543c90f8a9d0aa6) (ReplayFast.packedGroup 6 0xaac3c088e3118a21cc0f08acba20e145c83a478180b2010c56587fd0f0221da565c97b154e04647a282c51e4d2a9e3f681e10fe925ee83a8f19053643ba35dc0810b2e0054008819b09be02b4119861f063625ec08e832f034e1dd435d87fd02564b2404b497b8ff255e447342ab8b2e0aac0d6882285570164021897b10ee1fb4438881d038e12c408c8355013e05cc43686a50d560cb412d92d707060aac65d82c5198925ee3c087fd0fca1fd40f0809f0fe2072c77f846720f51e060e384b1023205cc35286ab25ae1e0419688b312b2078478b82951dfd1e0615681cb116609743c089599146027c41248b3913e027c410478183c20d54b0046b98102005409c80590086245c47a8889101a256446981c704ba07841aa86b9105e027c45981cb065a337ca4446b9865e045427181a719764a84a8945c3860a0c0c02f805905f20bfc13083d9002a04e4583850d0b66010c2cb850905be0e2c1c7838701da08c40d894a70862170c1e280cb09ce13c418c86110f0220d435c88f511662224b5e8976906b207c411881d2d7a20ca35cc04309be2ecc41a87f9159612c408b86b8906b2baca3b4781966e500448e88b911fa257c49989771066098c0e5808d15d61e02130c05f00b20e3c13080ed0a120f6425d840e84c314342d9805f00b2010c2cb82df07160e1c04080a30142039c97b8aa70a86187c18d826111121fb4439886d103a0cb43ba426192f62d7c4108825103e208c41a87e5104e09840e58aeb17252d7e26f8bb30eea2d7a5d9c32906660cbc5d9497b91a6245c47a88b312f62034417892f04c204540e58b938caa071c1534b5f8ff21fc457581cb0f312cde44487ed2a02207259ac4f302c6128a2e1c393078a13cc2e1932301b5170e2d285c30bcd2cc65cb84db17150c2e185830f062219ce0db86730c692cb632a826b0e252c4e2ce82ed0bc12c2e09682ae95e7005457984f709de2c2c59a8af3162610d427484f509ee13bc5858b2d0a1a005422f8415056e2cc4121920b25d641aa589caf309d213d427b84ef16162cb42868015166e05a40b28b3105ee090416a83610c222c4a59bcb0b15f92cd60b48afc9663143400a82d902ca2c3417b82d506c22324308830f062241c2596c015165a3edc591c16916330594588c36128312c2e57984ef09ee13d42748415027a00f416c8b0b16222c8c58c8e9b22b62cb4217830704a64e1446a814d118d2c8e12082431d6210bc76a4b11961604f416c850d002a2bcc27784e908be13dc27a8b1105862c6448c8241090a3b0a588cb0b0a1a005457984ef09d2117c27a841500ee3a6c596917104820c1c94495569617143400a8af309de13a422f84f5082a01dc21a8b0b16222cb48b89181060e555c121928896232c2c5798435027a0b64286801509de13a422f84f709ea0b0c58c8919048612149054b0b95e610d421884f709ea13a48ad91df04862c62579c50d002a14240df8b11078a2c8c58584ed09f206f422f82d915e60b0c48c8913123a2cc482584bf23a12cc616180ff00ee1424242841920b6482c18794510ae92bce0df8b0b037a2c445794b0b9646142458883c5037e01dc00880db161a2cc47e68b0b02063dda598cb11002206fc06d8b0d05b208e406a8273164602c403b80ff0586212c95e8351061e0c440dc86c90f7618d4493837104a219048384b238a122c441e281bf00ee004484b915b166a2cc41838b2301aa036c5868fb7166e03f48174b3780822bec2378e1301ce36ba591c50d09da13e45914b358022142411c824301b652148c04b318a122c441e2915b0082425c0df8077002a087437192292a4648840f881f7056e36bc5988fb7037a05a2598c077043a1b8c91990970a1a00540088b3122e2117c26584ed056a24c40a683a6966304049ce8afb078e57a47094b11837e01dc00884e709e613c406d8239162200f458c9097165a0c1c10e86e3245251048bd4b2d8a1a2c8e3088b2c963304f416c80770a1a03fc161891d1096249c95e83070bf206343089070962300440df84f301b613c4273850d16221844304836315a52c4627382b516222cb47fa907109260c3c90784bf12652c462738a9f165a3ddc1888493126612f482d41bf8a1a142458881bf09ce13c458c823904a615bc13a950b049e0d8c3088b2316622a7c825849d1eed2cc68f2849d1fe92c8e286861116462cb68c28a9f205d2c8e286861105862474493890b0e9a17e48384b19837e13c458885090aea2c8c7588e9b1daa12741218b18964714240df84f10aea2c4412088d1083a477c8c0849d16332bf416c82c3118d06fe588850d002a14241e28eb1048206fc468841d23be15d432084eb23ca117c46b84bd23a106fe5888509078a3ac4120915b04a606fc16c8fcd01fe0b0c58c84ed109606d48254b19a2b601dc286801508be24748e884bd257a479418386410c212c46286801500822c6411c82530aa62cb40df8b3108362c8c4b3845f1622121457e4b3180ee3a6c73c8e4d1d5203fc0169374965b094c286850908fe139c27984f10ade09d412783630c222c4c20d879f10ae25c449685f9031a41c2589ced9153e398a0dfc2530a122c4c27c81bf1657549c2b74b11a2e22c4458981b3270a0c3c82d4b11a2e20b645888fdc9647106c11c804100ee12dc27584ed25260fbc4b88b0d10ae)))) (q (q (q (ReplayFast.packedGroup 6 0xcc402581730d4a4b5c04b831910f525ee024804f0fa91ade6b68d63153e355a130c1250bca0054284830305fe0be4182838b071e0e1c1308139026a169c1f083c10d6e0f8428680f1013e0c645c988dfacf2183a35bc7fd0ff21fb400a80110a120f044bd880484c3049400a80110a120c0c17f82f9060a0e2c1c386b711be0f0413088050ffa1fe43f6897b8eea250e141899a906713c43044775989e322c4a34261824a1adc18182ff05f20c1416f838b071e0e1c3ba82330462027c04080a3193e0c6c13085a7160d170e25884b31285098629988df0a120f042cb80150a964d4c058826109ce13b40b387e50b8620cc4759691136920ce4bd8115124a255c49d45c38a120f04414883713690986286801508be13cc13085c3106604543d34833904e20cc9948818993f143430f854b0b0e132c32086088eeb0e2c1c383190ee92e4e18d8b9311c621cc47388eb009e22844a38c9b03f232761628dd099370c446cf4b93972621dc43f887b050632666458c979b42368c1e58da89917524c1e783d1227d313e6bd908b079e42425c9cb93114a242c49481cb009e35ec5d9cd8d058a35e25c9cb9314e6013c14188a9039655b25c9c8a10396228c555c283128f3644482c1f91b512286b158d7a8eeb049435b88df06060bfc17c838b035a1dd44148823103a2094413881f009e0a0c0e58d7a8eeb071c09286b711be0c0c17f82f9060a0b7c5d98775022a045c471887311e6239c47588a111ea098c1a784b30876169c482865109ca1c7246fcb0507bd1dd6555877510e6239c475804f1a820c3c6a34775802a1dd435d92f70196058c4a381cb10ee21ec46f883a928f228c452883f11bf0a0c09f88b382fe3d9a3bac7750396228c45288a903c20a0c0278d908eeb21b4107887a8d7721c40e5889e8d6f04942f2850d002a0044284830305fe0be418282df07160e3c1c386b70e4603c40778081014222cc4a383c502ce0f7c46f84ed09f2032c1fb83190c2220d45d986bb022a1dd446a88d11196235c5afc3b101291dd65af877514e6078459b8aed1dc12cde16182c51ddd29ce43b804f12191dd66a087751a8e354c6a696591aa91aee471887311d6231402786ba91bf049435b8509070e0c1417c85e5128e0f141ef801502ce0e2c17f83030e46237c459497b89ca04543cc85171dd5237e3f28509078a11dc46f4947802a1424279816309460f841e048b38a1a00443fc87ed0fe2072c45984f109ce0fdc40883190c224b4a459c80b0ffa005428483c502ce203c1ef8805076242e47c082c721151ade09285e50b2e143400a850906060bfc17c830505be0e2c1c386b9078211dc2d986b709e6059c45987fd0ff22014404880d101e202c1cc83b112f63ee4161913e916714241e0801502ce22cc4da894711d526d659b8aed009e35fc4b2c5171b8522ce28483c12d22251c45988370362027c4da896514e62bb643b8143111929ce02781cb289e35f24b2c8b1076222da4a3c90d10fe251c4a18143055604644b28aaa8d6f14241e0801502c6128c35b81b1013e1e043f288df91be5a444da887f128622a408c81cb155526d653983b1110e26d44584a73911a22dc4dac04f0396356246fc4a30fca2cdc57647e59726246409f885c8f0300540b1850907821ff44028809101a203c40587e907320ec40a68fb88d6f14241e0801502c6128c3f287810d6e181418d47818a120f0400a8163094626d45768b3714e62e4c46f8780972705040a1884a966f3ee47e583d11ac12bb6251834710fe251c1558f8103ee35824dac5090782128cb488837105e22cc555834710fe251c155896583ee34fa3f2c01502c60c6435b87e52d2220bc41b88b3121a24a41a3895785063b82459c8df0762221c4ab88b312c9237e446897312b622ce02783992a0120de4148831076220b2417c119022a20ba3f2c509078200441f987e5106e23cc4778aed11d520de08a87808fcb3ce47a48ee51e521a5477b4781905226d44178aeb1e711ade00a80110ffa1fe4404880d101e1fa409587e509b62bac1ab814d065205fc35b46b9824a0f822e1c8fd108e4ca44734261924a241440a898d10d224ec41b84d906ae04fc194817f022a1ada092c30305fe0be4182805f04c2169c35c812507b114ee040823103621fc404687e4824b016402180150a120e2c1c78387160a170c23b8111026a066c3c08871118e1fd446f8651066214ec1e284f7086203b442188b306ae098c092453b91be1434008850909de139c27984f1093a15d430488d701b6210c47085870be603b49ab813f0a7602842a88fea8f03066c582850d00221e0427784e709e613c430483f701b60c6c0769357166e2d7c0f086ca96bf404445c820f12651e060cd8b050a1a14241e284e909ee13d421880ed0846182418d8781166f21dc4ac96bd12391e0628686090d761b2e44c889110761b2c43d46bb83c240444c788112a1225fa35cc05f00b2010c28488e30ff221cc1ec85c3118a078435c83c511f213d4a8489068d732314482850d0a1213bc27384f10aea23cc30488fd120e156c2f9913a8b8714241c5838f070e4bdc12880cd01ce12ec9ca8231081e13c42a8949c85573e547d184831f310986182830300b2010c2f285970a1a005417f82f905be0e2c1c783870b662c1c09c82610b86039c97b86b90d76) (ReplayFast.packedGroup 6 0x179c2da89010b0e154c32385750bb64bdc06584910162039c118891105be05b445e81c7027e11e245ec8170fe21fa432783590c720cb413181c325b105b60588aab05be05b43f8894303963df20b6c1c702da11e6435883f0c9e0d6445e416d86ae06ec36286c90d4e1eec0b686390222046423c897c92231fe4483884706b218e409f962092032aac1c5838f070e2d7c4a0825101da24443fc88f3120223142ac81e11f3e04fc0a1884709e623e2488cb5f04a224444908b9303c2091473e829d1d152e4e46d86bb11a2155411980a311c2152c31e86249243248483e85132105248628680150022078455388db0aaa238431e84f109d60fdc46b845f25a524463c2908121260b0c7c447858f0a07e4909829d22ed1e163c291368d7f20141f0809706060bfc17c8305071e0e1c3fe88e31226071c35f86cb00b2179c488892116be09444638559226e42043c2c29d21f51afe18282f90ffa071c48982ff11c620141f0809706060b7c1c5838f070e1e1402c85e7122224845af8251118e1afc0fc89410ab257924a0c38f070e2d7c128850d002214244a080db09f2176a5afc5090c8e15ba488c5b50a120b7c1c5838f0b0e154c3238575124e4bdc065864f01ce212c118835f114622f631c832d04c64b623c2c2f905fe238c40283e1012e1fac0fc85131b151b7e135826311791afe4718921118e09aca8787830f0a1afc36f82050396228c11880a301022564488832f022a138c0d34aef91a225ac2ab897095db00441fb896913363a4a555c01502c613cc0b34aa7922607844684899954e1ff2402c3e1012e1424182804311322aac3df804d14e62012555c89900860f8404b850912f629ce2f383df09360f124dad01103ee4b4a486c325066224ea44cc38f008603bc4da83e1012e142418182f9060a0e2c1c380a5121a250c0278a73050622624a1c01500220e2c1c389430ff92a8e2b48250936b010c1f080970a120bfc182838f0ff22bbc02787cf11d624340774941802214241c7838709e213cc2b7825101b524362f395fd07bd20565519094901344b40fe90808d9736446ce829d1af10f8604b85e705fe0c0c43982f910ee025c1c5838707c218f427584f90c4a0c6c36543e1860a0c0c1f0805f05f2143428485db09360f621f0c3e105fe0c0c4398097002a0be418287f3101204e4248847490271f2402c88870fda21dc00a801102c620ec06a813f016a34aa404c7ed002a059c5768d591aba0a746b447d1858a1eae7d484831f590f8604b85e7060a0be4181809705fe21cc1f080430fda21dc008838f070e16d4349849b0b9213cc1ef889b107621fc1ac813f00961f2407780b101b606ec12886c90aa61eec31c4693910e143400a80110a120f142ed888d07be18f4275887f07ee224422f8b5e87c3143428484f50d261fb443b801509ea13dc277889b02c61f9444685bd024b3edc7c6829d1fe5025e286801506060be4182838b070e179404b83e10c56049443b87ed09d213dc277889108be058c41d87e5111a16f47db8fdd0616113c43d88890636169c304461d8f921506025887e824b025c09285e506060be4182838f002a13dc27781630a821ff43f4880f029a13822a0c4ef09ee1f94270842f009229cc3e883df086203ba217c42f1acd13861308941085f35640fc8d5a84c302941308f7b03fa3e6a130c1f704c10f8604b81250bca0c0c17c830507c2143400a84f509d213dc2778817124e058c22f87e5131610bc1ef82ab12a6013c15382c51ad510be27b886b071e0e1c217843104a203bc47087e303c202cc0248d3087c313d444d426183f60b1486c40a5aada07dc0fe90f6812f04942f2801506060bfc17c830507160e3c13080970ffa1fe43f687bf101610fc27088090c3a1fc411880a5026a0f842a086b9809a201230ec305012e09843df83030fda0bfc3fc82f90ffa04942f2850903960f841e08805009a2ecc6274541921a0a9a29dceff03f63c2a270c3050f7e0c0c3f682ff0ff20be43fe81250b2e005400882df07160e3c1c383f909c2169c09c880d0a7615043f880ab039606c45758dda8a8300540088233143614cc30f8813063604ac141834f064a0a9c94f81fd2ad913863df826903920b7c1c5838f102a194419884e10a821fc411982310a66020430e87ab0f5e19bc38f80e106aa02c497b87f48a830fe4008821f039602242a080ab0aa237ea04bc6b9012d266e48e88fd050624ca486c90d058a266c6c6490d9af20a6c6a2477583f235ea307c5171b51025e28483c104c204942f2830305fe0be404b860f0eea243443b87c900961f544a089b50536266c6a249b59b420f2c6d1499b85360b146a9477591c621cc4bd87750faa251c64e8d98928f07e46c983cb1b2924364bd87750faa0a6c6a788a183f235123eacd7f2ae235f2307c12506060bfc17c890d10fe23ac4bd92f512520a0c153c9471af5025e0e38261024a17942cb801506060bfc17c830505be0e2c1c38111027211cc2d3809712f6183c48688eb12a21f543288269054e226618c8928854f2aac153460f92f6005409a8139022214241e0850d09661dd418c81af0102226430788a10fa624b421f93389143326c18788a103f235da44cc4610a1a005427384eb09da059c3f2860b1ada35ac6b28d572cb2356a04bc87710e621fc44c87c90966)) (q (ReplayFast.packedGroup 6 0x1bbc100822f03c2022460542cd85c62f546388c69140630d4196864f06b202240e48c4e8097018402582cd0326269c27f89a11509269e5e28c4d184a072c3ea49a189fe31c46379509180d13fe3ea89471b3207845d681cb17ed0b3616684ff134201244d387d5128e36646dc81e107322eac0e58bf4934f012425889a717e62ea46048119065a193c1ac94e4934f07846c985211af1268617781c71342276c4f389f114162814196835502861cbc38482ce9343013c3ea89471b3236e40f0839913d113fe27f89d913de27dc0e5804f0fa913fe258804909fe30845e08bfb18a20464196835d0c9e539227fc7d5128e36e41cc8c2303962f0a166c2cd14b229ac53c89a7149a29f453b8a7f06ba0ba426d844103920cb425284fe859b0b344d089a5134626ac4d681cb03c20e6483a42cd85c607241668a6d14ba2a1c5448a4f15020d54252864f065a136c4cfc4450e390b3602687d5128e36646dc81e10732297a025c061188a012c51b8a47147628e45218a3f147a267c196864f06b20b8425284db0882072438e404b89620b340258b4b16e22d8c5b7808919350b3625881c71396273c4ea89cd0232136c22083990c9e1daa025c2e50962071c16684490096050c5cf8b5316622dac32783590d530cb438e42cd85ca12c40e38b4d16ca2df45c2832d09b611143279494809711240258b370faa1a8c35486a70e0e19bc07282cd16aa02245c742cd85ca12c40e3864f06b21cbc1fe82cd052a2d9a622cb51172e2dcc5cd8a411702274c5b48143038e0b9459b832d0d4e1cba507c5230b06161c1c7861f0bdd064e50781931405283e0268049150926c650789c5136227ec1ae813f1991310607e9612980339ac0fb8d3490132f9c4048d9a97cf07dc0fc8dcc979f0e2418c4b7ba1ae429a2d2c5a5258e1694287858b0c4a0e2c2f74add822e3542512c46d144a07e478e49b79e123d6414e8f2c8f330d6431c43e599ee122a18ec38d0c4902be18e8c41015e31245e4820f180102be0578b5516f6083c5b040af815e2b741f28c6517ca083c60643e585c226dc3cc81e11c0a37bc1f2828303962f3a3cccbaf1592305c0e5811d0f310f967048def07ca072c5f34c41815e2db461f8c4518522fe462089b703c20f9470445a58a1e16942f34b998c9e0d4ca2996a2971b2e3426a84db17312e365c684d317113b96ac090889a2b193c1ac85bd1a2a4c02770c64f0b7a4c0276fc2ff0b520ac276cc35f0c693ac68c9804122193a2e1e5887e9d0b13a427680da9cb316349974e1582024c4a709c03f2a3137ee03e94bc9bd3019c9464de5896253fa6edc5910a1e149c1ef4dd182ea058a660c1c5038633026e7c48308a136b6987857504ea542a29fc00500060b0c29f4d33861e4a4a1d5c3a9075643aa696cd2b1a6e34cc34a8d2c9b5300140018da386224fba6cfc2c903dd367601580210a2a353a691cd9d0056009c0108d229b3b36746a4801b1bb93676011801d1a4d365607b80fd1dd1362e9b08d8580e2521a6bfc2c70206121c9e192229ad709bc119942b046135a60d9847f02d1358e03e93409ac3149c24a8afe9abb13a41e24d578e1e0c5a6aacf1d03ee11b26a9c263065a0e0a6a8c2e5028605ba0d2c181034935361b194829a8f0154a9f4d4580f657ca6a0c33925f534fe03d94bc9a4b14548974d21870a0e341274be38a462f8a68fc06f23d5346e20d945a9a2f0e54b5a4d1380da06d424292d09a074dbca2d4d01819a54fa67fc2432851335617982d5070a0ac20f5ccd503d533e631d949c99ef1d643db4cf5856e56ba674c3d900bd336e66d8fd7092e472a66dc49509323f2266cd421026d335605b805099a74aec7504ccd89ea0f12665c6c1036d2f8e31d8570859f0b8c0f082ce84bf112412f468d838e137c08b868c888f112422389dd05022f8a664c0bb0ab6588a663c301040d33161ab81ba966f012c17284b302e10a9e59b82a71dbd330e2a593d10a9d32fe16293a29977145c8244cb7909a54e242dd4af2696216a345c017070313dc277816486fb508c1be83810d1605ca65ad43100ee4952659c58f08e64caa657c33729f932b60e284e52866186a654c4ad07321daa653c34b2d7d3296188919498eb169c2f743db98ea0f6a650c351037131d621894be962716dc31a4ae58b4e17aa56fcadf1496045c5dc4adf823a0454529425f8166097c0714add96262b9456e84d315bd2b9626a84db15c92c4e26f84e309b231d2257c4af16251cb6182817a87a70ff439683d296eb0c142f54af78b7a18d2578caf115ee290c0a68a3a95ef04fc0a08b7495e32bdc511814315e1327e221857a993b195497c485b8896216a50fc2eb143d326e08c844905d64cc2627c1cb17671c545c9c6ef045d2d7e2c9849108bd29ce247810d246213b40b24943ad1e3a124a0c33906c60e42490c107020a408a488c4191203090c949480580ee4ee23dfc10526211afe08180f71e011ae601080271a4911e6992940e87c317fc9c4821c82db12f4083831127ae114c3a586e50f363d8410e409785f21424286809702da13d427785db0bcd0c0e4bd86b90f7d0a9e16392e882db20141f0816d054e1afc04b850905fe0be41828aab14e610bc1e082c30d9636543fc9691027e13cc423416d8d7e20141f080970a1a142418182ff05f20c141c5838f00b2) (ReplayFast.packedGroup 6 0x2692223c4db088212b45258a5505d2193c1ae811305461c721becce519e207e468541938596012c11680650b12151416682a10a86161c2b385630aa653140d1969503260ab6b4a805e8493193c281422f8962287a0c9c533032630d45368bf3187230cc61884b1038e193c21c84db0e36140c39f8691045e27c4a2f8081055908be12e80492821064e2998249045e0df4131819286fb2f544ed8ba917a62f442588119009202dc21c84db06f9064e19681cb09f6513c0e382e90326012422384b11416279c50089ff08d6193c1ae84390e3913ee6be90a103f641d2117c53328be020427d8263045d13ee0e38bd517b22f4c5e884b10c9e10e426d871b0e7e0ab61d28408845f0ba419681cb045e1bd437886f30e864b2427d8c7118da31ac08c843909b60ab428e840889f7071c327865706ba301c6018c050962136c21c867084930ba452e8a4f15122a0c540825d06ba0cb40e5864f09f626aca2f9353010202c411786ed0dde1bdc38a8249122a33aa27dc43904ba0ba40e480b7011255ec6a9406580960192223c2e90092046450589e713b6193c1ae832d03964b5221bcd4f1142350a203c44109b632a21fec64f06ba4cca0d1c04b00ca068a1dac3b5076702241d943b589b611045aa8a370c9e046465443b389b6110464d8761148e1cfc327871a863b193c9fb41a380960b2c16681a30b12161ca6285430a8a154c2b185670a4a0c721aad18b0a2e426a18ec5332d2a0a841d9822d0bda179ca12838b05be165c18e8441076a0d540e181c709fa288c51d8a41148e13cc1cc8d1514850ed632784fb17362db452383990232379468383cf1a190d5622083b306aa136c65480e3022202040d88ab502320474509435584be2e6c5ae8b6916a20cb412d83550e390ece25684b314810d5626d8b8d16e6139c94b8b30863b097c5c48b6716b628fc5c38b4f16e22e3c25681c70876096c19692970c9e1c745c584e717190b3602585ed071e161c29283d8859709fc54c41a3809608b4b4a8a3d16ca071c17581a316fa150c2c4949b0b0609641c6827b16b2154c2b18b4d170a0cb4327835d0e261ec431385f10c6d068e0259695147a0a845c084b1038e08b426d80650b12161ca6285450ac6159c0d142a18b4e179a116c2ff0b5217a20d1cb4d16fe2e145ac8b65147a10e4327835d04b60bac3544065871e17b2026c64f06ba1c72025c5b50b8e173429185270b9e161c2c18259071e09ec13a828104fe14cc2a18a0f2a0a0c742cb85a707b2012c026806504be068c5a68b6517022e145b78b83139a0b8419684db0c9e12940e4899e8347097c032844103462d445cb8b7317362d744e98b69094e193c0e482e1065a1c7494b8b8d0ab613a45c841a3873208b415081a284bf097c5ab42a18c9e33cc6838d0d1a222d545b089d5048e0f3c0448cb119224e4c651425f86b20d545b0422d8386072468789b9139227542ad84f713a1068e26d84411952044402e817c80cb2df45c489cf16ce2d6c5c78b7117162d3c25681c908920b8419683550c9e1c7494b8b8d0ab613a45c3404d8b2e0e3412c82cd00ca0b8c026822d0c9e0d640d18bd1176a27745ef8447175612b40e481e1134e097c2698be109da13a406c83b317b60ec4740425f8ce21c7438582950595068e1ac864f09b6068c4ed8bd71752072422284a5260219c42ad870b17a60b3c27b814d1601068e26d82e3095a11041cc825f195219c4071871d0222068c38580812a3e06c409e82cf1571097e0e48cf103c2275a089c441095a136c0898ca8845b0b8c5f78baf17b22f944f08bbf094a0d540f084410732136c0e489a719e61dac089c2a10e390136026811318d6303412f8c3e82270b8c1168399076a072c5fc89f506aa07846798112876b0e6422089a719ce33940f080e3011227b2116c4db05c6282c61c8c7318120724222832d039612941aa81e119be1c72026c2e30c9e0d6402683b509b608b44f389f1140a078419681cb094a41d466e871d0e2a10145c9422d89b60b8c256844107320f4c4f181e1134e33c4071822d0e390f4e19681cb26bd0ed64ff89f313d2097e0e581e1134d01361ac864f05c6044c1da804d07a62fd40f089a70446112425681c907061c7434784d304be30f42768b1a87a701340e482e3065a072c39786db0a5208121dacc311806072c0f089c68227072426d84450112038c08984a5186e0cb46274113811211140e487650ce219bc3a08d5301c2101c5f980b1016e0f8c21b8c3281c7136c25680e280cb01944f78c291762308c6138c210392193c26d844101121294071c7650e821d82032c2e909fe2f1c5e18bc1179227645d384a509b61104026864f03920d741e983fd0eca4c04654871d076a1b6c3378113023e0a8410080e500ca038a27fc2e9065a072c344864f09fe2ff45fd89e509b611041cc84ad03921c74852862f21551a264fe8c5118aa112402680890ec21a2407244ff8c9e0d7427f89f713f212b426d844107324d7a27fc35d0c9e072438987150f621bbc31c822f048602244d38c4a859b0b346308bc518a62ffc4fd8c250c9e0cb40e5808906ba07241748bb2859b0b3427f8bb917ee07840e789a689ff0b344d089df009a017427f49a1865a072c4d381e1182e26844f549a7a0ea41f41e5907693430d6432782e30392013439787150db6))) (q (q (ReplayFast.packedGroup 6 0x2c1c2f783d9040213bc2748429011e064e2a1840c811f142428685db0696023c2c48627179e527a047c597012e064c50d861f0b0208a4168872d011e0924116889b111221fc11788828493263c4af8977129608be327840684032c1c2cb85b50326286c28680110a1201942ba85430c3e1604b4e83f30452176c1b184e7040208b44c7895f12ee21844a5864f0386101a116d40125a6072c4dd88a88403226c444887f110e2e34448883b110621ec25684390bf21c0a08bc01502760d2c0088587022e160a0d8c90711e6211c46281a386b633220bec34b002218f4323933f0b0e045e2a19553035d02be02580af022e025c00a85090bda31d427a85c90b96191c27c83c50b0605a42a1951f07b21e0208bc0970326143400a80110a1205ac2f68c7509ea17242e5845b0c7a191c27584f90c962aac1e285872d2e1f941c6827505020c6c06d805915da1a4c4da86b681e3072c23540af809603c4284850d01c602bc2ed81c702d6025c0c98a1b002a00442f78c750b2e116c0be825904ea0a04a8e805902ca521427b84ed0b060f143fb83f71cb214cc2a183df106a170c08a811710e622243e48883076a21fa0bec0150a1a116c28485db038e05ac0c98a1b0b12161c11485330a86187c8ff836907b215d467485c309d210d421494d90fee20d408a811710da21cc44487c9110621fc13283b2822f25ec21b40af82d6038c04b81931436004428485d10bde31d4555859709de126c27984e7160e0194aa28e590c460f6467480af0b0e08a42ba824d29b21fdc41a811312f610dc08ac115022e23d2089c16b0c3a204a057c543038e286c008838904b209d414085812aa60c6c06d93a115da02bca00809525a64044327817d10e6097c444888310fe0bac089417d92f62024553841f1a5903c602580e301e25484a8f849f02f903c602580e3012e064c50d87f90fe21fb40e580f104ea0a040d180590fda143428485db113235e4181849b07bd03c602587f9012e064c3f682e901c616d450d850d0a12161c2a981b101e2176c3fe84f3117903c62da80f08363012c04b80e31556068e2e8817d0bdd064e13f820882fb142428680e30bb616d450d80970b4e03c409e82d104520a0413a817d0f9e23e447a89070ff22314252946506ba211ca558cc90d8a23cc3ac84e90916113c47e417d845209d413f828104b204f450d801102fa230444d88e10fc6205c19681cb05d20724a3280d310d60d6ca5580b30d8232ac389417d8c9e08a413f8281071a096409e82b71436064c35d889f11aa21c446987cd0fea0cb425282e9039251940be8843008601741af83c707064ccc0d887310db606ec2468201016a49f20c9c64f04520a041c68259027a286c1ae819328ca05f4021808f03460ba40d8822d065a072c1fe871f0db61ef410082430c7108b641f94ab0f9506c6174864f0d821b24b5187bb1aa618d499e88a4834709fc140838d04b221b40d187c910761b1c059866f01be020404281b1103908a62c486230721068e140827f0f9252ac41d4193802a143422d80110a120594a4284f709da161c2c183c510160fdc72c881104fe33a42ad92d320262f9c3f640f1812e547c169951d0ff2205c3f8834d06d20dac2c382090c9e0cb43fa87e90aa61fb412d81c30c720ba496c40e3812e17b2032c509293a160a025c5a5009608b415082cb059a068c03285890b0e531429985430a8a154c2b185670a4a064c07881c705de12cc027837d045208bc5da8bbf17722edc22084db01c6092404086ad0ed205cc27e8aba845f08b415083d3009e12cc17781c7055a0ccc327835d045e2f7422082a30e3a0cbc1928abf2a962f32151c4e30fee2afa117c64f038e08bc3558383065e0c941518abd2a962f2a151c1190732136c6f282a31e050cce5f28bed0732046479f8f1903f23c0a156c4b3038e0a8408881730d461a9435386ad0f621d4c1568be509fe2fb2156c35d07fa0c9415685c70b522f2a156c5c7179908a6299837d045a0a841e9804f055a013c25982ef038e0a8411682291876310c220864f06ba111c281871d06661fdc568450389c62b4497f820f1859111e32781c7022205cc35186ab0f620e0c31b83270be20ad4616422989660bbc0e38533045a111c35186a50d4e1ab43d8873f0ea608a4088850306ba0ff419385a91856171e31b85f1056916a622084db0491140e61f84ff8732136c23885970bcd08a627f8c3f0ec2023411444ff87fa0ccc19382290ec22b34aa58c2a888f013c25982ef038e08b43b48173022208a422387f7159d111e25981730222071c11687f7088d038e21d80e2888f10ec5668ad501c7193c071422981024e8456a8acd06ba193c26d844104521c721bec22d0542013c25982ef038e0df42238bf917ee2fd4327844109b61d8c07186a7010202340b98ac309fb04449d04447809e0ab60e582ad0fa90df625981c706f90f4e02784b3038e098c12e837d975a2eac5d28baf045e110426d86ad049103c6b4a80f104c6097452440f1854208b4b4a80f114c6295c5348a5f149212b4174864f08820e6426d83d306fa038c1ac8353011a296452d8a1705f24bf2078c2a1045a5a54156846b191e03c40e58a51088e294a078ca7101e229ba235c4fb0faa0f441e690b081e311041cc84fb06fa111c0e58a750c9e038c040808901e2) (ReplayFast.packedGroup 6 0x267405d89a2888b391c7258e3f12223912220cae115d22ac45638ad906b23322208cfa70a2a3eba1f2c5211f710df630f854d0b1a16b41be858d07ca187c2a6821509d6182c19c831909d20e64206c3630ae90ff6903851523550fee8578517239d0f9630f858d11be163410a861f0b5a153428482ff07ca0e24a7d85ec87cb4bbc10a43df9f0a145c7ed43d39f9a3f5c20d8e4c87a316f41f2804c876b0ce415743b385c60c721cccbcf0b0d0df61548e58866713ec6dc81f91b250c6ea7784b50f2a05ba182c24710890be6ab0940e85d7133c1f842cd80fa54e2165cd1f048a449c37142ad8b26117a151c4c1259e4e1a0d0c1a1062a2a6a150c2fd2d51099601a83cd0832507212fcf9b0a2a3e4a12dd59927ba41d2117c00b0012090c91c96ae845b01e407396a48453090464a80392531084e109810301fe3dca109cfb301fa40aa0c9c2c503d905f630f841082cf01bcb014119872e164c9544117890649ea078c01f274902fe0fb81fd1e3d02be866829f211d01763db8759091901362de8798809702fc15a804b072e09fc165839307b202fc1ca8193011e286c28385f105521814057861f293616242c1949d290a09641c782810aa613bc2f6805d0b6a045c026822f1289013602e85070a16059c07888ab0eaa220446687d712aa252419682e903921114252804c81e312b40788119088211243ed416789b6134c4b040f18726227407888c28233193c31887030f761f1c0e48670822f23b447b88f112122124256844109b61c0a057c0bf0c0a0aa4025839704fe0b2c1c983d9072a064c0478a1b002e179ca9085ef0b6a33a409c838f05f2161c2a9811711da23dc478890911ca32f4256844109b602ba08bc39702fa08bc5128cbd095a22145c6889d10f21104057c359015d02fe109804b072a064c1cb827f04be0b2c50d839307b2023c08b805d0502162430f80bf228a42848db8311114e23a40e5887c817f084c165804b07260f6408b805d0502162430f80bf0bda161c3238229072e09fc08c83950326286c047850702ce0da41b5857509d2099446c88ff1126258445d897910c6264412e832d05d2110426d84ad185d045e025839503260e5c13f825f02320e4c12d8117056e08b428b82a10fa908b66dc90a1234646648c5801f006a041c03b86650dfe0a341879038822f012c08c825b072a064c1cb827f04be0b2c50d839302ce36e488390a1234646648c581f7020e01dc237887d041e21ba05fc21300960e540c9839704fe097c1658119011e005c1c9830505f2179408b8ce902720a8c05f8167045a0a6c79f421380960e540c9839704fe097c165839307b2005c04795210bde33a409c82f90426059c47b88751aaa36e213fc5a708e9097e165811900960e4c1ec808f143609fc15681170bde097c140805d08d5045e18282f9022d097e2c4861f0c46161c025808f02320b2c50d82ad072e0e5428385ed0c8e097cb4e857509d24b4c4b0839912f1097e165804b011e0e5c28583950a0e02fc0b385db217e432486d84e7097a097a156c27f055a072c47b839911e10ab645a8399115d09fe44583991109059e05f804b011e04641c983d902ce045cb4a82a10faa017414085870c8e09fa150c393079e0f4484d4117872633a4235811710e9059e05f8119011e012c0b382a1072e0e5413284d104bd0a8628585070552184427484e70aea176c15042a98c7a1904150c5ed071e161a132c39707260e541324167817e0464025808f04ea526c2c385450ad2005c1c9827f2d2a0a846748139054608b4117816703fa251a151c397002e0e4c59a427f872e142c1c983950a0e176c27387e704be0996a0083cb0129097e47f89350506247a05fc04b0a0e04641c983d90a16096c674805d060a5484b4a80dd0502161c11483850c92176c277849f0aea08e4126825f017e145c84540bf872e0e541e594071f4e407c8a09143083602fa12fc393072a454c8a28e97212245847d79027005a572a12dc39319310466025839307b2023c49588ed0232243c141825b2a42519c6748881014a1fac3ba86ca84b7012c1c983d9011e23b44958119121e0a0c19285a7128a0b2c2cb839307b223b448782e1072e142c1ca85071102029412d85890a8615143aa88ab0396422467082a9211e4234671846325920fea12dc88104ea0a04466805d03c2364208cc04b07260f6404788ed12560c9417c94250bde31d42e585d1128a25544a48353094a0b2c08c825b04f609d4455820f1199096e025808f11da0b2c44082e90b9625542cb85b505f216242c382290a8a154c16888ab0c72547c0e587b5022219aa08cc39307b222044aa864f0a0e201c08c94e50fae0a042c394d904520934124c4350ae9059e00b8167111e21f43f788790232050c4ab4117872611ac3ea81170fdd08be1c988b501e2222a116c7fb10ea013c47d80170726059c4728143128e359a109c05f07261fcc0be8c8b022e1ffc141880282fb0e5c4a28a251101045e1c98c8b009e21f41418878815f193c980404b8096023e1a28ede8097012c04b850d002a142405785ed18ea04e409d817d011e13cc2ed815b0425023e04b80150bda31d409d817d027217bc2cb81110a12045c8ff83d9011e23d448388eb108e193c0e1840711de150c206820188525272047c0970bda47fc0be834b18ea)) (q (ReplayFast.packedGroup 6 0x4b9c17f808f012e14342ed85b5002a00442f883a710d6206442b884706a60d2c31a83910f6203ac41d827704e220fc107884281d7096432783532d46072449f80eb0f8a0a04432405d8b6a0bfc30285090a1a176c973809705a604f42f8805d06830f141ec405d80ba262c435893d12e2254c1a8817f0762129c0db848d0eb21b1202ec34700ba24a41a08850868f2174498834182fe0b5a02ec0150022129c1a083a710ae0d4c1d8805d0c690d0625382d71db205fc3db892d0eb20ec424642ff8a124b9c04b850d0bb616d42f8860b0c120d84169813d09d20f141a096c107b20d1c17f8951130e21a44b784a70762017476c4347903220c441b88291db2129c02e42ff8a124b9c286860b0c12176c1b0809705a613a41e283d909ca07141a0864f027a16d42f882ff1db21ed43d294e704190bfe42e885705fe21421a0c5090a1a182497385db012e182c1b082d309d20f1409e85b5131621ac4cc89710386194418c833d1072139417f83d912a50bfe25383b108763b0438c42d786be19ca154caef286a156c2ac899483072ab40c1817f10c108567f085171f1101862c6861f042a16b417f82a90682018413d839105ae0d9c72c84e90552018410a83410b1a187c2d682ff04f60e4416b836707660df41a342d78c3e163416b43b386e20d8c305437d8aea148c2f643478552018413d858685df13a427a8e58859f070c0e489b8838f0d8416a41379c821112030c61f042a16342d682ff00c217b2093c303085d03668138515203d027608193ec80c308542c6861f0b5a0bfc15484070a96138c1048341072218fc30592e51cb213a41b289411a820d342da85330b2e17c4273849b0a12018409b81c7024e0364167813d01390b3e2528441038a137c16782ef1692307c64480bb0caa10f43af42ef8c9e18d43db87bb0eb21b24338848d082e10f40dd8b44859f316463e8c0f0c6a1c3416740d9894a13fc3d187b10d821c1c3ab863505de03640e1814d037612cc24682cf082e304206cc65115662d1c06c8b3885df194462d8adb01b2318a093c34105fe0e441a68597024e04f417784ff0f461ec4360863518f62d0c60d80bb03750bbe60c8b41190e068c63c412786820276a8f8127013a08c20e3c34105fe0e441a6859705de071c59d8c8118fe317457181c30ca232bc13582e3066e5052177c2ef05c60d1c31a8ae7182e32146418337059e1c240e28c9c868f1ed43db87a50e120b3c562861b18290bbe6308b2517fe068c62b41c786820bfc1c8834d0b2e04f4a8f81110462020405181c715ae1e9c62f41c7829a0b8c4e28aa9167e2cf4136876c826f04dc5cb8b7315ea05341774137826e18d43da87bb0f4a1b2427f8b9d16ee2be41eb814d198904de5cf8ba3172a2e8455b84a50ca2036621e8cac80c308542c6861f0b5a0aa41a082ff0a96138c1c8863f1cb2182c273849b0a12101c10492e509d20d944a08d41069a16d429985970be2018409b82ef068e18d45cf8a4717462e545d084ab038e03621a3c7b50f6e1e9435384ff173a1104522837d16ed0bbe5cd8af516ba068c5c841378b6a17c41a381c705de010c02780491bb61c8c5028a011412281c09b844885df0bbc1d9843702e21a8c3d886351652541c58a4437895612c459d43b385de0ecc21b8ed90f6e1a9c0b884ab096231da21bc2ef18f6304462d84ab2a0d0ece17783b3086e02ec0dd86c50d4e1c240b882cf095612c462e44379592307c60b8c1d0ca212c421e868c87673b640d187b70d4e05c425584b118250d1e1a38a11142e28740d18a20868f0ecc1a38a631522068c5174347838a137c1a38447086e129454981a314c90ece0e28a8d151e298453d8a8b066e155c12e83b2888f10f454a81a314cd10de2598703152d0d1e1a38a3080c308542c6861f0b5a0aa41a082ff0a9614ec27183910c7e3964265860b09ce126c293894117c650bc0304347946a28cc5168137887a153206cc43d0965018615482150682163430f85ad05fe0e4430583651a8239642748941060e036409b844704122bc41ec8061068e11ac0278947086d04de10a858d0c3e16b417f860b12820aa41a0839106ca03649728e59096e0c1c1fc821f299604dc94d85639d3e0034759453b899a18f472c44379b8637346bb95971a7102fe21b80bf0a75138e2c6861f09c6237a2a6c4a5096515160d9847f0fca05343fe4503907220840d1882c89ff137430a44b38ca2137425944e389c60aa2203c21505520d042c6861f0b5a141c1c983d911be101c23f849b09c70e249b2449b85fe16341c88d4106ce126a203c2a9080e0d949b244078b1a187c10a85ad0552101c27144fdac4218ca271c2ff2995101e2c6861f042a16b415480170a0e0d042cb831925820d9c72c840725ca04dc27185db2d29101e08884e7080d12ce38d87a50c29101e42f895d131225d44a481c30ca2101a1bec4a515b90b5e30586430b0d0aa615484f909da3962154c58d0c3e16b42a6837d09c6005c10a82ff09660aa427e860b06da172c16b44fd86c20b4a259c61f0b1a05a427e860b067212cc6a044fd8b965092271c4e709e23962154c58d0c3e16b41be82a9072e0e4c25184e70b923962259c58107310aa61be85070c3e15342c685ad042a0bfc154849b8bb617b2231c48705922462224ca0d136227aa223c76f135e) (q (ReplayFast.packedGroup 6 0x70c18794b501620b9416f830125ee1c7c11e81c885cb0a844718ae5124612a41769009053a17820a3c50d0132184425b860b025a1184075805d002a17c416c813d161a059417b82d515ca0d341c28389028e0b9418ec30f05ff24f44648243048213f2172d085061e147c89e861f226a08cc11388a4828f070c16b81b71316238449e89970d8a1b0432984a90cda1d64245810708a61d443808289064a0bb438985e104760a74842409980ba00545918307025a03ac02e85f105b2249c48c8ed90f761b240e28147013252d480d82d180de4f4a04cc12d00ba0b6407589190a8a0a844718099210a0a6c14e8f25227a11cc89482958d2a443204cc0eb036a017416c8919028e249c1af81c30be201cc91792bd047208ec16c828d046e1be491493ff00220ba40e8831d1cf20c8c197832d01a6228c4ac8098838b0b644938ed90f761b241af8fa3037602c412081b1118d04b607581c300ba005415b835702d207144c5814d1f4633447c682b9052a0b94460822105a2088c09287130706241c36086ab025a09040dd42d19f1a089c1108cd10be2165c1688999066a505430b42e59f46004419d9365070e0e241b1823111c20784120889b1c9a4e3c10342d19f1a0cfc30f83191fd20e2411393ae854f2c247c6429585a224f20e2c50d0be23b643db866d052a3e8c7c681c505720c2c30589310a3e3fcc2d389390952178214ac2c3042f4214290910c838b0c1c76c87bb0d921edc35387bd0c9e0d5c0e18fa31f1a0b5c0dd82b900e6040c0588241007204b40d888c5052a1c7c1108fc5042e00b494341b186c6348418c412d86720a8418c838706c60abc46a87f502221d9a075c05d0be22174435812d05b2212c1ac85bd15ee1edc35382ff07ae03ac3f487e509560b946a881711f463e3408881f7053620ec42382fb076903ae02e886b01d6216409682ff07ae21742f882d910960d6457b87bd0b7a193c28682a1108e0b8415382c3038a421467e9117053a0a541a281b10e3e182472c825904420cfc9f042a785b2212c1708ccf1f463e3414a871f047608840f98843107e20ec1808d4c838b217416c884b0b7a0b0c2429085038a0a6c14e82a708e606c21ebc85d05b2212c2de80151f6e0d748ad8485038a0df626593d886bb43fc28483c515e6108c8b242ff90ba17c4435805d025a0b64425835915ee1ef42de80eb10b2193c28680150022182c1d382ff0fca1fa41508847064a0b841418d0521fe425c38f8259044207cc41f883b1436331c029886504da1f121a2c5091ab90bfe00a8011074e3edc168c30f1eed04b6075885910d6193c42e805d0a1a005400885090be204f4586816902ca210c15b82f706ba071c3058611074e2b9425b88670b6e12a458987b70f7a19b43ac848b025a43fc121820f230220fc148ca1b0ae104b608384530ea21c0414482ed064a1784676829d0e3e08ec84240eb90d6217402e850d002a118422d812d01d61844430844f038a2c6416c41c590ba00540b4884b0b7a45c40b7d12905863f72096c86b10ba017428680150be2182c434816f012e071c0b4884b06b216f457b87b50f6e1e94353812d0b2e1684a2a8846825b071c4258869094a118428681b10b660ce410682af103204440968d510fd105be434846110ba143400a85ad10ce16642db816f03622c440b441b1a30644f416c8ff30586212a0b7c01502ca1fa416c87e51fe503ae00a850d08c2116c42e84a510d6193c02e80110be218141d3835301d6219c2db8b130f6a1edc3dd92a10ea619b435384af108e06c40b287e905b21f94a5482f11fba11a40b741b1868a118455782fd022204b415888190b2e187c0e2832909be19c40d3847101021014209885481d721ac00a885d00ba03ac2de884b05b25a540b240eb811e211c00a80110c0a0e9c02e80eb02d2212c1418fb70fca5a543f440eb802a004430283a7012e017416c82d5161a05941c2838910862dd430f8233041e20fa02ec50925ce0bfc04b805d0c4217ba06fc4e90c21017602e85090a1a176c27492c10c21017628482ff0a1a176c02e8611067e4b0202ec50925ce0bfc047850d0bb616d400a80110be2181402e834d070a0e2416883690aea036c06f83a710d6215c42388430ab603ac41d825d173232e41208cfa81d7025c10440df812e08240e185090aea023c075898b127a25c4483889b11c20c94174825d017606c4b51871f07061b04399868f194206ec0bf81411072205c3fb81af0e5a04bc040804312fa037c3f18055194e254c4e089628363074c65540eb8386193c76c87bb0f621b2407581c90176156c0d88e751d123a64473887b052a07cc14887128393231443883d704d6098c46d8a1b113d06c605d855b19420c3c74c40eb925a23cc44388d104ba5a8a02ec2ff0c0a1424973808f012e14342ed85b50be20b4c09e805d01d6070c0e4837d0c9e0d7c76c87bb0f621b240dd80b11b5a094c28181b106960e4412c83d7034624b4b51888687af2324b51887086fb24f4483883911360d44192834b05d20f5c50d969d06f90f5e4b881c3261e265459686c1037602c405d825311c1072607582ff0a124b9c04b85f1039224f441c834b072209dc138837d91820d1e10788e08393142428685db012e0b4c09e85b506be3b643dd86c9037602c4a8685030fee206c10540eb8a12) (ReplayFast.packedGroup 6 0x423c1038da7052207dc44d42d7802a01740758099010602e40a28169049233540b282f705aa14340e381c3161a0e240d885f108b60a0440d812f040e0b5c8398ff9052224f40bf883885af0b5c28f90fc85af070c148893d1072226c0bf81f71ae50a462db893911ba225c481824304762e62140c50d002a5502124c05d0132020c05c8145002a05940b482f7038e0b541c2838903621434308860b0906187c119820d0492132c8b54249844e132c847420d918216dc45f41b18a1a182c241801516ea2b9430f845b22d6146c84741458906122400a837d1f5902e6041809901d6017428680b905b205140d3814b012e0d142f596950c12187c2a293591f61069e2db85bb124d052e4cb85bd1245051616c8fa9028a151449385b72d2a248a05cc083013201742868015161a05a40b282f7038e0b543058611070a0e241a2908b017223842db88dd16ea187c8aa8233044e227a05cd0f10a12090c120915704923a42041c09900ba143400a8509010602e4586816902ca235417b81c70c161844498834521e2083c12188b70522455a0a2cfa9059243c2041c09900ba143400a8083017205a40b282f7038e133430840df8222165c2d385ab025e261c47c883105c20cc4382820c8107026402e808301be2c3416c8919028a503473e41458106037c02e8b0d0a1a05147d5879f096e06c4308414580ba037c58682d91232026407582c9036a403206fc08313160264075805d0be2235406f835f1cfa090ca2b87bb0d9206ec09e82c905b9037e02e80eb0132235428680150176259c2748611164602e605c898a81070264075805d0a1a005400880b10106052c0a28b0d02d2059406d82f7038e037a0a2c00913160d7c2f882d9123216e40a289851f5606ec04b93590d9217ac7d887bb1cb218dc0b7c4b72485020e05880eb13160d7c04c805d0a1a17c403994b50d861b1c364870f0cde1eec31b855302de2c3416c89190b722614041825106c60ecc498808f062e0c9447c408384e609bc13a87df116e260c041934882df03ac4c5835f0be202c4a5a86c90f7618dc2a986c30eba143400880db01a623542ab898309d20a042c2860912fe150c4ad84d507ce131a0a5c14b013201742868015002205bc0d380db082a4da4020803f09d23e445918610834f03ac4c5835f0c9e02640e1805d0a1a17c411c8b0d05b224642dc8985012e17ac2cb81a70a66187c030860b130e0ecc2d596c111f220c4170832f195e1e8c3d787b10e3e18dc12c855304a1069e0d3935921f1069e02082c90cba3ec4372960282df004483980410cb24da4914841501b608e458693c91ef9052e4c580eb00ba143400a80110002052c4b383bd086a13a439386090c22117c4bf8737067e05bc06988d5034e0b5c4c185851436187c45b82e505da090c83942ed83ae073447c888d05f65152172c1db21250b5e2f885572126458c8b6945728624d6425c87b508861cfca6d41a7871e09e4140827d038e22dc4c1888d1232155c0e681e1210105be1b183188297017404c898b0022105406d8b0d01730b6448c85b901c6261204cc0eb00ba005404c90ff017205a47db814b029205140a6835d22b605bc03981a715e645920d3c011034e4da420a81c5899a0fda0d3d097005a452a0b7c05d013240ba0a5c09900ba40bc02e80eb013202e400a81691f6e052c48c8545036a3a6c0b78825030224741a2915b090a132c8b8416f80220cf40d78319070e0d8c9c7817a829724642a2850d002a182c308890b068a456c242917108b640bc0bf8825025e1fda05cc05d013243fc075850d002a17c416c813d161a059417b81c705aa182c308834d205e01cc17f817f030a0d148ad8b0d027a425c87f80b91db21eec36481bb048211bc4108daf10361fda05ccb0d21fe2384121824109d22c3a04cc0eb00ba005404c80b902de2c8c18380150a1a116c2f882d9038a249c48b891901fe3b643dd86c9029652d40d38485089e24741a282d1222d069e1689128829717c416c89271db21ed495087a51232071407f814b122e0c1c00a850d08b6142403981b5034e44a4761922f257a482c14ac2390491069e03983070be2113c146891d0dfe1bec30286b32d621b94492819709ba0cdc30d811b2b72069a0b7c0150a1a026422d805d056e05a40b78afd05860a5402e8015056e05a4b0a412d80e6041c02096b12d5902e600a850d0132116c075805d0be204b405c82b706ae05a4b0a81471f1a3e8c18e830f00e608e4498893d125e129476c87b70eb2123402085d3005a3f120e4caf31fad051e0a6830f126104b6081810720b502e6286860b00ba02e409690c5028e47d430f851f23f9051e28d90c4825b0174579805d0132421428f913d00c2146c89a40b981d601742f880b9025a0c3c485893d05b20d7c09e8b0d063a4214016910c825b40240169040817303ac02e85f10172406c09686bd04820b5c7bb8b0d11c104b6286861100ba005404c845b20b6406c25b80eb002214242f88e630976412c0968ca10d921eec76c892705b22c3406d88e1085a090c835412d927a52e416b40b9861e01cc485893d051a0b641af8ed90dfe04f458687bb0cca232436480b903750266075805d0a1a00542f8812d0132182c0a38169124e246476c87b70f761ef43d8866d0d92242c18585450542238c192835f0c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec05a87cc83633e5c20d8e3e8227044c3f641a783f239d2099c2c5082104a628b8fae818f0aac0639117090a44a2063c48709124442041c2c505921eaa02ec015018e05a4041805d002214240998ccd09ea18f427586450c825a5c0a580db0362212c48988c7017604a40d381c708c6122475641c795e63ae20d8c1b1029a215c74982c3058e58e4242911683630aac3e88afc834f13d4489884b00221914320814b118e036c05d817f8486392a0a5c01104a2094c13980d4826700541be41258a8a1f943f440c780ba005406382f702ca18f416c40e3908605043fa40df848641f2063c05d06da031a041c05d002a020c0b4816506da0bdc063c63d05a902be05781fb03fa399a05cc241048a44b2057ce7303ee3a1a04cc0af013239f2057c241048a43ea041c05d0c7a020a04cc2431d31020e041893100ba17c416c8919015e261404c8601018e02e418780ea817317c404180af130a017404c8601018e24c44c3832b0ca20b6448c80b910ba0d440e18fb71efa3e4415e80e301be1b04389825903e6082444640e38162090446a837109ea093c1398967016a1f7a06fc2d91232331442e40c79262261c19582d912322174286813f101e2dd4a8f85970222038c06f89730b661374063861910621eb40bf89bc81c7217416c891905860b1c0a3901a81330b6448c893110ba25fc04c8133024902be16c89190172020c498885d00ba038c057860112fe0264099c18d2c7502be2ee82d9123224c42868987026623e42d782830b3602ba099c98710ba0b6448c813f101e1774498850d054204cc4b985ad106216640bf963b2059038e2ee80b9010624c442e805d024a18040a580e3026622cc41840e3930e177428680e311f1052e16c89191262217414188f9026620c40bf80ea826714341a182af02660ac2092c2d9123224c442e897f01320634075cf65058a3dda05cc85d010624c41a8805d0a1a14241c3838f0716025c4c280b9101e03ac47c82f305f624643f285d9111a052c0928329064e20c445b8231013e0164270414b84ba09ac46a8aa3130504963298261266d03ae05c880f012e2614329838f070e2174041893106a2017419280eb05b20bd42da863b111a094446a825d260e14b42c3898281d70a3c05c880f012e2614041893100ba143428489190fca176414180990c02261c071c5af294502e604b8985010624c402e850d0a120bdc17e89190bb223e414180990c02261c2d7859b1f6a02be87e82c923050266498885d12fe06348178f6705924032041c05d0c06261c041809901721f9440780e3012e0bf405740e3810601743018987013202e43f2880f0b2e515447c859b2a42261204cc85d00ba0d9c303897f01c6180c4c384d70be203ac4c2809705a624641ab92ef11f20cc4170809881d7020c42e805d06ce181c4bf80e30c06261c26b85f101d624643f2835705ce203c092809906460cc419b88f9161620c204cc651038618643d187af0d821c7c0dc8259016208f404c41258ca2070c17e830111f2223419886190f461ebc360871f0372097413180b111aa545445b40eb8c06261c328836703860b64a8e82d305ea16d431d8d4104a20b7c17b888d11f22354407833106b6097498294a881730b64a8e85cb1a8202be4c2859b11f1020e42e805d06ce181c4bf80e30c06261c05780831232165c05c40e383020c6419e883081730d5c26b85f1036e1b0c3d293590c29020e02e885d015e24640418f7d0a3e3ed2057c60712fe180c4c384d706ce070c28685f105b2547416985cb0c76350412882df130a23e42d788d50b360cc41ad80e31f41020e1ab82b70c0e25fc301898709ae0d9c0e185f10106097c15c80af017223e409283310c76167c071c6510c323fb43d782430e3e235412c82508173143428494550566025c17e82fb022217644c2880f111a3e340fc831a815f261c26b80af25de23e2057c597130e19440e1850d051e0cc42d78619012e1e8c3d786c10e3e06ec12c823b016202661c88d2111a9020e1ab80150a1a181c22f8603130e0c1c1628f7b1f32041c0418fa1053a496c47c86ff28aa1d3c04b938b0b322612041c0150a1a181c22f8f991ef625fc301898709ae0c1c00885090be2165c041828f066216cc30c84610f464e2c66696970d821d247ca8f97037648cc9654083942a1bfc3a7938b0a3611840308f9c80bb017404c8083015e02e416c8919058e0b1412f40b981d602bc4c5835f0106017428680150be204f4586816902ca235417b81c70c1624c4187820f036e22dc3648a1b0f76260c2ab8636815f026402e80af05b2069c071814a815f026402e850d002a2c340b4816505ee071c16a860b070a0e24057861f04665a5410680b90b6e0d1c49e40b99272083c46e40af80ba00540b4816505ee0b541c4834d038e2c3409e8083013203ac0e18b7519aa0b7405782070362193c2db893911ba225c18780b88363070c49e88e1132e226c18786530173097466596a2815f026402e801502ca2dd40b48cd505ba0bdc28681c70c220d14041881b017202bc2418145828a0a6c14e8f4c828b584478240b990360a02057c9b7015e0a6c4db4083813203ac0e1805d002a17c404180b909060514586816902ca0bdc0e382d5071206c41248cd505ae423c8b7829110363cb415282dd920e16dc4814291a1ea) (ReplayFast.packedGroup 6 0x2e42c182a8815708e402e8509015602b6277885281570914042805d0482139c2788e5926b244ca02bc085013e09cc02e80110a1208d4056823909de139c27880db2a8a39643ad82a9017202dc13e80ef00ae0f0405582412266447488a8227083622c2055c245015502e604c851b1da102b602e8011015a1334aa240ad84e602e4421809f113e08d4042805d0be213bc27384f111a23964470835f0eb6236c1548267087a18dc3dc866f0efe02b4a31853d119d02b6105804301660af4042817d010203943e6827d015a082205cc23504e202e4128423580ba13bc0df421182060c3c2e941bf84de021402e850909ce3964a4e4139805200acadd40b9870e0822042c08501720e3409c85810c520af209cc08500ba142408ac4ef09e215ba05cc0b3017202b61c380ac8173021402e8509072213bc278840d010d02ce15e833f010d02160428387071602b618c8086810b021402e80ad07120b5424f951c815b0214056839106c2021a056c08500ba0e14169849f05a9021602e84ef010902ae1209080810b09cc042814b06c6021a050c2431d4902661088e74810b0214043c05d0a1a139cb494085810a017427882bd05520cfc1cc40858022071404283f90142004413980db00ba11fc1578233057a004406d85090782026415780ad067e0c641c39455010e0a1405540ada16a48fc86040ab853a46ec8ee91f7005a52c2043c8c511e602ec42340858142004413980db013e017404282bd0c0a18a42a78087015a5a7c059408786320e1ca2a838900220fcc28483c101b6026400a92ff035e02ac077808708ea124c5af81be810f143400a845d027205d4043851f214a3e2486586952009021e7f6906923761a549044085813e00441c6833f067a1544056808701da0212051c0150276084c0bc811501450286050833f0579028602e830704e6027c18c83870712515405c80a108ea2c141ec41bf837e08ec15740a1802209cc06d809f002a04ec09c81af01424a8c05540a1802209cc06d80a1055502e600880db08fe00540d680b907f2139c23e9545160e08d405b80ef00aa058c08a8213014508d672f8eb7264e3afa05cc01101b602b407680b3816e02146ec40a39e663c8477693c11c6d027e139805d0a1a00540088509046a02cc13c80a3013e02e427784e709e20af43088a1b06922a7418c96850ade0e1c1b192c501b60aa40778055026a11f4167423b84660b141638f9e8467212c48980bb118d02e611a80b3013e09e400a827b04fe02e4b3b805f07160bec119823b026a0a0423e423b817209ec02f967705ea02cc11a809f04fe017428680150a1213bc2788b070782175c59a40b9846a02cc04f80a304f609fc073805d0a1a142451484ef09ce13c415e825d0c22286c1a4857325820aa411d85d7225a45dc7649061242a02e49df427f80ba005404b85ed2cee127c24882bd02f209fc047813a859f04547a085211e1d0266749809911a109ee13d805d0a1a0b3c50c836306e2139c30842cf816609ec680825d059e286c15e42cf8166017428484f128d5097612e825284f702cc13c80ef04e6017413bc01109de036a130c5211d4908ee11d852a84bb143428495150766190c50d856e8423090c73341a780ee0842070c0410ef902ce15e8349143609cc02e850d002a004428480b304ee082417a8233070e025c180861f09de058c06a9515016e038427885d681c314242b9847f01c213c415440e19d9239d47448ed31c961e2c76a40b3857a286c02e80b301c209ec1c382610c3e17bc96284ef04e6017400880d504a609bc15481a704b909ee137805d0a1a139c9b2861084df13c402e426d89de0172070c2bd143609cc008850901c20834a8a857309ea15c2106c43501a9038615e8a1b00ba142432184ef0add02ce15e8349143608d40408273059e1f2444a826d016609bc11985330c3e152413d88830aa6327ca8d877f0162545497b950b06c64b1410640b3912a112c1368273107617c443880b301c21a1c3d886c105ae180c300887b11220634b5942d7a86e515c44d427b857a286c139883b046a020402e80110a6609ec438825309de035213dc8950f9202cca8d855909de221a12ec4ef04b908d611a827b0a920af602e850d09ce20ca13dc50d057a286c13d8a2b11bd0af611a805d0a1a152c1a482310712139c278940a85570aac05bc0b710ae1f7405988d08567091446842af9da6147c73a42ab9d4a148473a41a7816e3b240d38e8884bb23cc12e878521a908f628685090bae15d41e082a9041608f443b88970a56226c2dc9214854b14846dc4087846a3764043857f1c1904561358115104505160a29159269e422a150d0970a42452a08ac26b022a1fe202ec05d04e7143427684f904e618241b28ad2837f44e40df91f885230c0c3e485410fd90a0628683d484e7143427684f90c2109ae575882f1019083e404820f210207ec86a4261870a57ea043cdfd044e38aa042c085010e22b212ec96d0a5a25aa12cd0e50a4246f2124c36b283108f640483dd21a908ee11d89930a5e253a11dc52d0a622532107cd8917ce366a103c0492959021e0428087103d022617a9676810b0224042820681131f0c044882a841b225443b887b10e61954a8842078fb2021e043808d0f95071e13e8a2682ff05fc71f40b7838e210c05b87c4838f)) (q (ReplayFast.packedGroup 6 0x3afa224c449061e0c548ae4449a0420c448264437833a0682217d3772205109616481ee882f0c54a2692bf2ac510362ca84cb0926117a1f8d449092e14141e24351807201c41208805277609549c183270dae0d4492386652c9e50c426a81b7098a1b0c0838d568667041c9c6432189f202aa115c4850f3d02b62128525086e02b2104c51d1a4907f628a8e48832b145c6dc4191866613ec17881fd220d02b621280ad00f60fdca15822a8277041403985d2815b082409d84250a4a0b340ca819108fe0fc408080ad04720c841b1d1b70a2e42aa190c525064237ac1b182ff1ff50fc67e383211ed107fe0ff903e86c73da401b8e56868f145c7bf4339820e04047b34195a0b21094292813b0412064423f819506720c8626083208673009c28a8e288643041418a938126d61d2c31586e52c3e15d20cac20902760b3429085151f0e436c739831503290826104832127a90cd66ff85131bf108261908209084a149421b8fbc84130644166820906423a8401b84252856386c29280ad047240dc07e82ff213d08261048321891e064218cd58905af0c54188901e84131094104822b07ee01ec209425d862203fc9e0422b8a4a13ac1004209a34a04ec21282cd07e60fc4031807b096e40dc75091ad1c3603f40da831504564b0a0d5c2c9055504ee02b8525072a4bc42128525032211fca9c80632a9a10bc09d8057072a0c8465b96090bce13341f88417089206ac21b939f015a13c42a1854704721834183836306320e2c19c817904ba082416b90a7200e425434a8f8a85af0b5c11285211c3d0b5e16b840c84130d1c290820884bb0cd412e8347044a148470d425d84ba112c9d4846908ca08946ee444ba616114212ec0fb04ba040476d4449884a13341f8954d082510be00795388277109409d842e888f111c012801b1af9111e6f9801f1a4d11166cb8d371aca0b6c6d3444180de01cc1a58e552a5238ea21ec06f00e6395a1a5c06f00e6397219ec06f00e6394217ec02d0042360a178c1f709f50bae6ad8d970d2a35c209dc13b084a55340c894d1082e14949cf80ad09e2336420985810a86183417e89408277109417882eb02760cf41a594d10c82183221bc49d078910be26683f085d7109429282ea85e31494178842505d735140c88057072a105c17592cc882f534424784f10826396423a42f1827635140d7417185e205c2206c5211e85082610491a8880f144481d41ff8a2640e20b9c4b50cda1a9ca7781ff02e5101603e842d037a036a0f7c1b5048207ba1f3c48325950f768468fff217a1a547c143d78a263f0a1eac47f29150f06038866487670b141d943b59c260b2435082fa87670c3c168439989e233321c8c03b083e4dfc68f438d858a0c4412a4383836a367a1bfc4832a610d9e12395e706cb4ab41944361890a055a1aec05706410c06015802d1e1905ee2538ee080a70c04029817a86b7102c2f140bd872a02f216dc06f02b102a60378241249e1962053c0a70152087c16d4349883a09149494347a192163428990cc868700fc1e5941c866f4284801800d066e432491e90b1021a00ac8488f87007e0d0c86a852320fa0bd486c4343801a43240868f87212248bc83e4337801e54e419b90d52122400c9bb907c867f42a428c90de866f598c19b8017002a432486c85930a1d0cee18a82ca866f00348504335866a0cdc5f485a117e10cde2ce859b17d50cd65de8bbb0b322ee2194c06d006e50fa018c329007a00c2194c3291c7e00cc6954329807200dc1944331807a00e4723432f89e613dc1e2432d865a45cc261915e865b12fc2609166864b1a7c192432b848a0c8a194c02f1ab500c601b80311a610c9624382c702ad0c8e01b9604863b00946eb40b9858602e218dc6e51a3d0c5e03b95c481430c5c0508e7e862f09041229108860b015c292839325e10c0e250945d09ee206a067c0cf296505b603b816c85ff01a457d42fb807e566a17ac1032d550bb607f9374855f03f4a7040eb855e03aa0d0c07303410ba6036830485cf148c67c42e585d2354a170c0710cf90b7620e8d8a85af2b7c1bf42cf80e220f215ec0730dd50abe09e963a855703f4b17428782021c92142c10524ad0a06082952481cb040c072427f80ea330213dc0752c39069626c81a484f301ac2b24273872a53d2138c0ff1e2109be08382888273044409c426d86be06ea133c03d2c3109760828d9484a301bc9e2423b805a1ae211bc35915ed08d600b93de843301dc10c420f82065722104c58d0b6106fe08195a482fb03f49e7411581fe08da077c07726f90396187828681730b1c88640b380e6592a055c4f30bb5028e0069198813f00348a2408f80665772043c36f06d2058a042c2230e3d01760398103061e2a6c91b405780ae09b4059405784da02e405880ab00ae021404f827300ba004428485f109ce13c415e8087022a551472c830704a621c444f884311a2236c05b82a911c21b7c21e94570f721dfc90f857b0afa232c29e852d119e083c46e8d0900aa025c2f685d118ea023c55580a28173017427780ab010a027c139805d002206fc05984e709e2021c72c80b901b60d8c0a540b984a6227c1548e75044e3b42059c1bf010a017427384f1010e02cc72c8bcf0b0902ae02e8509047202b413680ab00ba139c27880851cb20044139823901b6) (ReplayFast.packedGroup 6 0x216a064c08700ae0ad400a850d08be016c46482430c8e049a043c031002a020c286845f024a05a417b801100ae0ad41d38b0d05aa0db409b408380ae0ad449680d90a1a14240a1805b010e0cbc27981c112620dac48583210586020c1e9408780ae0ad427689330062050c27c893d125a1434284815d02b60f1449885db121602542de80c9010e405490740c99cc6106c8294087953e13048f6403180ae0ad400a80110a1200c40648163049e021c2ba8233125a0e9c4648aa509da24cc809812780ae0ad41208126810f00542848253010e2caa119c0c9049e00c4284823d0aea08ca127c01509f213c40b24163819200c400a8509036605940b184e709e208042ba8137046608f606c8057061e0c4482a901d1cca090c20e88d08467036402b830f062241b2100c50904a6348497b969d0add04de02b82b5125a14244648575154a02ec093ce5f1d6e2a7c76b40c98062015c15a801500221424093844d02860324095892d074e080449984e7160a13ac498893d028212ac11988c90aea02ec09b423384a6082c2a983d11215080602b82b5125a00540088143074e080446480bb0a1a12dc22f823d049e242c09f8233153e391a127c057056a24b400a801102860e9c46480bb0a1a117c28482d909e253cc2ba8aa5163a2a7c75b423d925a232405d80570a123a3412188531dad080625b80150022015c15a8143074e036411c820b121604fc119807304023e3c7d28e4f007208440168fc68467036400a8f6d01d638ec20d94f31ed5080606c8057056a01cc54f8f9706623e0c108802d1f7503260938031019206c4100820b01b2015c187831120aa399480e82c31226106c5828448840306c425b814301b2015c00a830f06224154732901d0586090411988d105b253cc20d84488363036418780d900ae0c447bc40c9824e050c1008e410362139c4b48861016a1f8406480bb11ad0326284825301920c7cb6240c9a5ee348406c8057056a09d4b4e824f133603249a682b083633904093844d0062036402b850d002a142422f83c5089213ac11e82531a424bdc2a9856f2d3a176c13581b108360f4c1c68fd884d7005400889670f2625c440584ab07a108f62848575047a107c159423d80ae0c447f84201824e015c1008b0509ce08f422440e381c6235211ec127028600c406c8057061e0c4482a8e65203a090420d811311a2082ea8e950a8403049c0a1803101b2143400a850908be25a44088861027e247416c951d09e253cca85857511ae02ec1878b1c8287143400a84ed09e6117a093c0310a12049427984f903820dac1b785750112016c02b82b5002a00440958931121623240a1824102fd049602d805709a2036415a80150022022449983a7017e03b426184c11f9e097475940ed81da12fc76281b51fbd03b675d81b51fb102fe02b82b509a224cc02d80d9017e41747bc8e65020e4f0205fc0bf1cba09747b740bf897a24847b693c11cb5022602d80d900ae0c3c1888aa10f523de473281070d7a00b418c405b80ae134406c82b5202224cc187961a806300c428480112aa20d02018c01107b2554400a83f709da059428483c509d612dc06c850d006202fc02d856f04a60aa405b80650112176c1198113058a3fba032c0d900ae44ec80b9115224a3e7c1888d1280b700441f980bf00b60fdc018827d01da102c275806482271f94161812514f902fe1058030816f015c7578ed71d7e392c7448311297100c60089551002a0fdc276816509d61434284805f00624d4ca9f94d9071e54742ed85ed047900c6148805f00220f64aa8801507ee13b40b28509078a13ac25b80d9040211d4a1584411a5a0bac05b80310476094c69092f7017e15bc58b969d051e044c16d8126806300c406c8015022203e423b8d23284209ac160844488eb036402b83191b66364c6af94b91b6d080600883f709da13ac28482010b06094c15480b71a750f6600884c907ed02fe05f8d4f1a963a2c6a4432d80223a1206cc0d909ce036427480d9068a0f641968057056a24b449880d9068a24a41d8908b07eb148489f432d8952126a06cc057056a0364499849b065a00441fa8475096622e4a30898d0bea5a5c4c740d980ae0ad423a832d09621274249801107ea0fdc25c84af047213d449e85f31276518445280d90982513484790f50dc648a40e79522895f12e4196849300220fdc23a8057056a232425784c121ea090c120916d085a3a52257c4b900ae0ad446484af12620cb424984b1093a409480684850482090c7b38e55080a40aa25cc32d00220fd423a849b0bf217dc259969700ae2664a3088c08967015c1128227137e53ac4e144b1802257aa257c0112a8a0cb224ec32d092611d402b82b5204211248a884c11265124e28680150022551422f432d893a143400a948f065912362909140865b015c15a84d108ea0cb42498933091a12a628b84a8865b015c26882b5204612bc1968932895f11d418a9022895311d418a9026893b58b423a8057056a0b5c80f9141125a2a7c26884e7160a24c489f83b107b224a224dc0571541124e25e84c32049123623a8057056a3fe454f908c88eb015c84c851722f911c612285d286970d2c2e9446f80ee0872235c5d52bae176a234c4a102d11196189828a88c7154c121894288b7043493f4451836a0b0c0df444bad1e))) (q (q (ReplayFast.packedGroup 6 0x51c400908500e609dc106823900a6174c43d81cd03a20272032c0af00ca022402b82b5010e24c401880d90a1a0054041890b016e24f42de80c909da06f422f893301d63fd42608fdc8193015c15a808712620194041890b006202bc05b893d0b7a14241e2892d0112036400a801102d20e9c0758f8d1fea3f340d1810300e60edc2e980bf83b607746d440b780ae004427c864d06e2036a057c065010e00c428680110a12020c2ed84f90c96052c06d4083806202fc0de80c880cb021c286850900ca020c27a85da8107015c15a80651216022404389310062005427a893d0b7a10ac27b808300b605a40e4406589ee0adc20a808900ae0ad40438931006202c406c850d002a00441d3806509ea24f41af826d0d8a1b243ac87bb013216d431c842b086213a43e0805b12660254121927d00821b4425381070915026600a93ad05b1019602b82b5010e24c400a8011074e022401880b10a1a0d341c4836d06d206ec49e88c90d921eec04c84e908be24cc0188057085610c402d809500ca090c241863720ae130c8f44099927a16d431c85570131022602b82b5010e24c401880d90a1a00540088509027a0224161890b05b2547405b80c9015e02fc17b841509d21f04b1b82d312661cb41c2836925a610c446480d3012a090c0738485046206bc71391e9114a209c04683ea81930b64286850909f20dac2ea809705a502fe00880bf01b502de02b82b501b20224161890b0062004405b83f709da0cb405fc369029502de2158030811304f402b82b5010e24c40188089002a4c3428680110a1210ac1fb84c909da13ac19680c702960da42ed408980ae0ad404389310062143400a801100b61f0422f84ed065a0e9c0a5814d06d2242a043c057056a021c46484ef09e613c4496814b127a0e2404485550133161c49b408980ae0ad404388c909de13cc0a5836912160e1c278893d002a00441d3835f09ce24ccaa280310162036405a90130f760b0c364826c810f08e401884f304ed019602b806504864874261906a80cb090c8fc4031806213bc05b8089010e00c427b842904a6019404c81b080cb00c4044842904a6108c04184f7016e021c02b82b5015e23240bf82450482019204cc0e301b2015c1878098815f005400880af025502de0438031002a02dc2778030813701049419268811300c4277809b00b6015c018808909ea021c06c82b50a1a005428484f702ca082c08985db036253dc0e44089810e00c400a809b00b60e0404440b789ee059204dc0830061022601884ef00ae0ad40188087013602dc28680150f82022205bc015002204ac27784f7015f24c40a083a6813700c42748057056a06c446489330482391c71d84c31c9d026605b80ae810f00c427b8087013200c42148252810f0264043803100ae026c05f8057056a232412082450852405a04dc0870062036402b82b51cca394c18888c9048610a472f4099810e00c402b82b509d2026c49980991cb6399425e80832d4d026604c8057056a026c46480310482020c02d409b810e026a05fc3190a422a8205bc3110482399204cc08701360262057c0d900ae586a04dc05720b20c6204cc2530aa600c42b5805709ea348427482b5002a00441d38933127a24dc0e1835f013202dc1fc84d5088602bc04d87d3019e52cc2f9878312761d0c31384090102330a05bc0310472021c20a801509de020c02d80bf02d24a4415b82551cb5026e27a893d04a6154c97b8d211a8e026c494890b09de05ec49840998062143400a948f013102be02b85330a72189c49d409980ae0ad401884e9136624ca043c0d9061e00c402b82b509de13a427b8083126224cc0c18827010e10a412988c90132113c497812f08ed0266231844a810f015c15a80d9061e00c42748933010613d427781030a1a142402d8087153e130475983b305a254b48f640878062020c02d80150022015c15a80d9061e13dc1d384e9126613bc08180ed02d20adc1688ebb097e5a9a042c5210631020e2868015291d00c601880d9061e0364018805706222a84026c51720c900c602b82b5125a00c400883f7009a232427389310a120f1425b80d9002a132427584ed127a15d455283a701763abc05b8ebf027a120c0d1404d802200c41fb84eb09ce015c15a8931002a004401883f709da0e9c0e18d211ad62294129855301b21434284893d0402193c1af890b0bb605a40a685bd009a3e8c7c687bd04420ae4042403180ae0ad4496850d002a00442848083074e00c4273834509d624c449e80870402242c2ed8169029a16f41e940878062015c275801500220ad404183a7125a14244648575154a02ec13080988063021c278803100ae0ad4499892d002a004404183a70a1a142449e813706be094c69092f70402154c2b7890b016a1ed43dd92a10d9202bc092817908ba04449a68131025e18944738827121a069205ac057056a24cc06c850d002a18dc31c85f30b6a0b142dc893b202224e4572845c815f04f497b8d2106be015c15a826d036e02d40c087d3104e351c9a981c7276a06b2043c0150022015c15a8083074e143422f812502d2021c1008136810f021c02b82b5125a24c400a850d08be24cc28483c5012a0ec44948031010604940b482f700220e9c2e589390192094c6908d472d3a54342a987d3126e21ec05a80af0a5a) (ReplayFast.packedGroup 6 0xd0616082f3068200b41a243418682082a1acc6690d0a01cc75481b50482030c0b38415285646e21a6c07b090a0104a2c434582863e9a179c34505e600a4290834c86a30e54aae812a869b0414160807b0416010403994cf0cb20ac491482df059e451ca9b9144859f0d6c167434584160bcc01483418a420a4408280412b161b5c120944122890cc68da826b1d510cb628b8f3e86431454708431f8a42146c8dc42f78a424512179c5170a423cfa177c5191e610bae07e8fac85cf0a6c65f42e586ba3d7a167c42d05cd0b06167852105810b3e167820b00820b9429082eb01e6040c6fd914285d7089403380250cca1ba467f957d2286451c267874481af08e406b42e5859e01f41058041004a019c08294cd05625ac437483950a420b7c28b822519fe0d748d842df8a2e46d2169c04105621b6433c42cf8a420a4429082d300e60b3c7078e1b02060ecc18784cf1c420b440e382ad058612646f042cf8a2e0b3c081914485a7148416942db86ba45ea169c10500e60b04167c241004a145c11295ab228a1ba428042c18a2e38720f5c02d008207dcab283cd03d506ae24481aa838f133c2c8800f021651cc1fb8201038d0ace29181508563120ca2c42a989061efa14cc521052b145c28d91ae8523145c751428f80da57fa105c2071a8a082a13ec517236109de03996b10dae5aba13ac5210a3e3a9a105c207041609ce2668d6284db146c763420b8416041429085171c3a3a8c012826c838300940e0426d844a5642135c1f9015109a6290918a84a700f47dc4145806636ca048c28f01220512127d6b10dae093637496af039e499a11ecfcb047a3912125c0392b22073c054420b84160882124c02d2b5108f6036960c8467480c9bb92068463145c8b442218a2e086629091a2841b145c8d1420b840e082c00781b88417133caf542078a42145c8c5420185de104a0e4d18b227e464492e8fb8838f124423e84588383148470b41bb83ee03c4b4341b9891e522a0d8c5171d7906be07e8424835b091c16741a5801a3fea0d1c47300c1060e086840c83030f2c01594e282ff14547fd416fa69a05bc659417b858a0d420bcc07702e7090c1764171820e03fc7b7416f88fe05ba0b2cf710a263dd2063c595018d058e25e937c819f1484067415f843e08e410c415da6d24f949be415b858e00dc9d14151a45248cc31d804124d2548c15b8239254e4d6c2ba414b820e03ec7794149848601dc3404011802249020a3c0112561046600881188287004468b4141802209ca09fc01127f504de0088c8c826b0044240413180225822097c01129e904ae008923a824f0044a8b412580224d0a00cc0110031044e008850e81db11ec81b40eb820e120c3c387492921038e0e993a281b34dc436940d1a0b20312067c517207103368288ffa81970f1caf440c988fe4c7a063c4971aba5122062d0390a2e3fea05ec039078102de28c9028816b1184030409380224bc202cc011103605d4a8b931f06d6016466a82d5018a04d41c780932b5902be276881a81333f9c81a409780724982044d22708321e22043c0110179020e291863b08d501969a2931080b7145c8cc40578622497a029c5212291012607c803185360dd200ac4b70622095a008c0110a2e0052008c49b0021005600880d900ae0c3c18890648023019402486470106012428685090bb613cc02b82b5127a014c46480830a1a012428485db12160d642da80650aa600c405880d9002a00441d3820d019a18e424887bb2aa21b2402d82c31989020e02485b500ca154c01880b101b2015c15a80150022021c1b98379010624e404484f109e624f41d38053119218e412687b70f7619b4364826d027a0b4c3c882f705e621ec09588e702e60a7ca5440838092015c15a85cb010624f2044c04900ca142428685dd0c8e1752043c057056a0124043893d0c8e0192043c0490b6a01942a980310162036402b82b50a1a005400885090c56193c02988c9049a020c49c85d509e60e9c0e1835f0c721edc3dd87b10cda1b24136813d05a60b7c17b82f30e2604ac47382992951020e032803100ae0ad402988c9049a01242da855301620054008809705a604f40de83a706be588a029c62b00ca00c42848294809301942848049290a0124032803101b2015c15a850d002a014c09e82d9121613cc27682c312624e5422f80c680a7015c15a80490062034449680cb0fa610fc05880150022014c12496992d7604ac04b887b127209a4103405380ae0ad4024803101a2242c02b82b5009213e449e80650062143400a801109e613b40de8931272a117c1fb85bd0392031a024c06501b2015c15a850d002a004428483a7009224f4029856d06e213c42758ccd12620264586845f07ee242c063814d058a0722029c01100ca014c018404980220194018804900a710d406d4049802a004402b82b5074e00c405880530106242c16c813d04da1b1435386c906be193c0e1806506d22c3412582d52ace057c1c5809705e621ec095893911ce12d40b882e526760124452882702a21f4a041c0150022015c15a83a706be01942a980310162036416385bd0b7209b449889390d92025c3dd8277041a033427383f70169014e00a801100ae0ad41d3835f00ca154c01880b101b218e43dd86c904da06e409e80ff05b2242c09f82c30292)) (q (ReplayFast.packedGroup 6 0x5104108917487830c3cb0540a980ce081c1e085170152147c29091b2815300e405443c180da00e4b5886e90dae00e4120944122c257b4a9791ef060a47c21dac52123310de601c826b238d0d5e28b8eb485a7147c8f891fd03e707e40c941c7ac1a4584b3091f2838b145c8f741318a2e471a070c517236502a603084610501024628b91e680f70b14b3081930f2e500c2e081f31731019e05480e100ce34fc048807b06ad02460e2806680f703840338d3f099e01ec1fb8415021604340798d4501520e540e38201012239ac8448f7f036a0d9cad182d2812302a404880e100ce351469f810b099e071c1008131066e01ec1fb841501e653ac1ca802b06020f2cae08e2f1e0215e41da8f0f06ba3c4a100cf050056426a0e3c0e1099e019c03d83f7082a34fc08680a9072a071c11a8e6b21123dfc1b383f2838f03840338d3f099e01ec1fb8415021a35140548e6d2c0e3e02033c0e10152071c6fd835701c2133c0e3807d07ee37eca3480a90402042c1e0810d046a37cc84490a71efe3c0c033829f02b10db6b4480271ff50d5e11a8ffa838f071c0548ffb015241420e3c0e10152071c1ab810b07810d5e0e383eb01c2165426780a908be0c3c08183b707660b441d882c30932377c0138f7e838f0fac1ab8041020602a41b682f5061e03841bc81c7046a42a21bcc0e10b2a133c054845f06f239ac854824109320bb47bf43798082199437480a90a2a4a3c739435787d6040c07084cf01520d5c1db83c107a20ecc08594f307610d5e1f580a901c2133c2ca8357072a0bd41af83eb015237cc1bc909a87d702a41f5908887e706ac16943eb8152560211ac59504690f6628c90dc87a32b0484d4357807200f473694491c7908d628a8234844f00ac84f42238a2a427a0fac1e7026d0386054809101c2427a00dc01b284d038604892b9015303840674097ab22107c1138243007201bcac8834128fa02a432c960d012e088c1ab877903ea4a04a6e929f288d0bde08381011ef9024604882f701990d362908e8e868301bc01c82410cfd0bde04880ce82cf01bc238409182ce071404842b1a4de434a048c2f70122059c03e834d01c20e5415883b10782049c1a08ddf0d2a37ca1a0c07d072a049c07080271efe48bc1e942f7812201041a6810501c201cc17a86650dd257b417b8340859b0f6428a920c8247595c7bf409181c211340b3809107a20d341398123059a4c341d881e726ee42921e8c07d072a049c1e0d5b12b7502460b3834d01c20abc0488f81015a048c7c493771f1909ce84d86951f0102460b380e1072a02442da859102460d7c84d41238a4e12ea048c16700fa0e540938273069a040c0708df521363c1485c819d058a048c048826e8247426c78284670dfe1a5c09180918a32024485943a79f0e144c7c5436f9cee062e2898e7282cf062c1a680e106de01ec1d383f3061e0ac41e883c107d6059c85243f382ce39aa1f5c39506b90f669e690a287a3059c85443a780f6010408180e100e60c3c15894cf2d62516437486ff08fe57b414682b7251e0e9a1b7c18b069a040c0708395061e0dbc1db83b307620f041e883d386ba42921e8c02706ba37f21e0c041244a107c371923324521dc4a2d83a30abe42821dbce6b004e37521b7c34d061e03841b6818b0082040ca6696b105ea1cac37486ff2bda0a3415b836f1cd639d473c83b71ce50dbe02096b106dd0ede953847f2a650ec685480271c010e9e73a92a71cf10e3e852851521a90e26b3890a8870f5894735418b81c2062c1c38d4521350e1e0b3818a870b040c0398381861e1b720c5c34d020603840c58e6b213637cc1bc95bb088e0e047bf8303076642a21c0c0ad245e42921bcc0e11cd602b485281032b561ba4af6418b869a038434a818b0476009cad88df51bbe0dc418193771c010dbe374928e831703841a6810306de0dc41b995ab0dd2062a1b9ce6d015a39d21b8cdf5015a37f21b7c0e106da0d340818395061e090c9bb85d300720d7c2c88e7886db019c0368dd486bf14540898359acc642c21a6c0e11dc90d16230806108d90d061ca82d285ef14541ca82f721a90cc628e90b6865b11fc0d9881a85ef0d7486c42d3a14a0d748544235866e08d2167d0a10583144c85340e18582038426794eb0531026e16484890135071603d842b03890a1e290829081c30384110424fa40e0d74901420b8a2e0bda0c4c51722890386160820b01c2093c03d8395024e0624196424f85a6082c160807b01c2062414382b1061e01cc020824f2d621bfc50a829b02ce3d141678f4085630104b2f82b083130414020818905861214a9886d90e024ffc0e8826e850f0b0414380e10416050c196c12d005a0bce28b8fbe850f0384160820b050e0b4e016802906590a1e1878073020a01ec02094cf049e0bd4b5894590dfe11fc50a828d05360adc0b38331254e3d020b3c00d010d04a6016955881c3082c09484850582059c082804100e60a1c016801f228a36840fc8351082a10b40708243228d0a1e24283af050e4da4645841506a2325a0d7c02d003e0652094c2c105e601ec1ca81270251059e160820b06820d14016807b035e01041ca834d0db20d640b38ea32a6e0d7475241678cd21b643428241065251040b38415285646ba0d7c48505a606bc0fc8ea2868b041402094cf0699) (q (ReplayFast.packedGroup 6 0x1b407781c506ba0de408481f281df0104036865d255603bc147841f048e07c4a719595018105460a8802d2282158c0168029232e000400b80f306960ca40da81c723360d74292966d233250ec92e86d7064a47f20e3c13d2392071c1ae86d7064a472a1a5c02906520b0caf386d524b2077413743298a2e5732169d16504cf561c1334151891a0d5c00b80f3007201b433286d7065207141ae81510a4a59b41694329807201b41c042e7883259fa152cfc502123d1211ec0172ae60d74b1941ef81e63cec0848fbb090a0b0c0f74213a2c63cacaec841f065106ee333873d2cfd06be0148039002e462479c84bf012204248c78fb906ba06d46bf919280f701ec14341878832057204bceb50a2a3a7a041ce2d1c6250ec71a407b80f6020c0d7407b80f6025c20d818c818f147c290919c8187145c152407b8376040c041807b072e019c0c381f70856030c10380c70392084a063c0c70a4a07ae8a3851522ed061e1cb8187039225920c3c187020636ac08189050185061e0818da4818701b401c8247083a50e436b8683248e030c0c38d8483770f04041807b00ce06ec03680390cb248a433a86670e5608f40f58431228108f6036803908620d2a0ddc07b072e08f41fa81c9037508f6041860e837701b40dd851722ed0726292801081df06ecb068dc6810701ec10580ef088a08f401681c903060b9c20d81030b2a0f5c0da82c3089251ec23f8cb3087e020c8d8925d237510fe8da925d23810f5e7e284911f7e32cc1eb42e78836069c17941c980f6082c0778445047a00b40c1837b020600e42ca843f036a11240e4813705ce35848de41c9858607248c58cb3287611fc420443f9f7235847e244238a3e3f0a11ec0ef0416040c036803900f610c403d820b01de1114036810300721964914865f24b2113c211823d0a4210fc09b82e7236250ec7e0443f80da040c01c865924520f94a1d844123b508f6081806d047a10fa211c423040d113e01c82c52cc2064c28d93b103f2113c09b82e72426068c908444fa3aa068c8ec40e38cb248a416280e303251116077820b088a00a4016844b80720904187846f0dc648a4a208f3e834f040c0d34449883a0d9a222c3c10415110e14d815888830e5c1ae91d6847b01b408180390cb248a4a6a873d2bce361411e84b729e510fe01c865924525834af38fe48783040c0368039078110c620d815c86f301b408180390cb248a41bc81ab287647ca1bccfd11fae0b14abb42e78b2a2132135cfd3287647ba0f9c5171ea20b9c8f941c79f9250ec8e34151a39607cc8e340ef8416019c2188097005a040c07740978416040c036803900f6019c32c81c7012e09ac0c183790a46110c0a84379820601b412083b305da3f5a0e3c06d020616541bc81c7160510c6105807b00ce10c421a81030072025c1358441087d110e0fc8fd104820bb2220c39706b910fe0368103007219649148241076651048f9443180ce10c421ac02d00523cea218c20b020601b403d859500ce0de40e38aff07660abc66d41c7807219649148527038e00e4292826a88570a5c8a044298a2e019c1da442589120b24a3d418d80da00e40c644238b2a104e2659448881b125c40d44098a2e3d2a0c6c241031e0d042e9818d26f909b6241826d25b505f60ed81dd013901ee0be807b07ef00b414841a7836a568a0bec17d00f6007c0008067034e0fdc6e28241061e11bc37192292882372a1fbc1a702fa01ec014802d00ce00140018001232e4f6c79e83b3061e14fc8d582d108de3ef415b86e3060637449408cd32d15069e0be807b005a450a0bec07b00ce069c0be4161883609040b043eb858a00a40028f511dce0beea1d929505f50f4620f83668653091c19492b32aad08a60ed81d50451069e0d383d1083612fc1208d3287a3069c00f8029005a00146da8f3b01df03bc18782d1056e0b0c7dd849f263d069e01680012282106c25f809124ee452c1fb87352cfd05860d3964f039a1cd4914816084db1d443808749245200040c981d1280505f60be826d00f60f441f5839306b90fae1f5802d000a0ecc16f43eb805a06221e8c029005a12fc79c913f04820c3c02e928f03361b94a60417d80ce01ec1e88005005a00a400f91411b6a3cec077830302fa3eea1e8c02d230d0d2e28b8dc684db01ec016806704da0d2c00f8029005a45048cd91871b6a3cec91783031f7509b603d802d04da0d2e048827c84db00b4002806701df45041d9919e8123108439a922903aa50e203dc07b036201ec13680a900ce01ec048841b008203ba025d2a728f20adc910823917c615d402584e9035109b60818230831f09040c79281018606140c39292831f1b8c39a818f251d03be12080ef068206341a5407b815201ec03383570a2e09b402083d080f702a41f5807a87ef451c204914480f70414036806700f60fdc0208659038a148c0a881f9076910260fc82b287ef010403686592502107c123959f2c1a599c9b480c307e63f42135c26b23dd01ee2f8848d07ee0414020806d0cb21e1c68c807a87ef14848cf43f3856e35a203dc1052b161e3437f86d70082120c03d43eb820a12fca6140a987d602a40d8418f831e593a1f5c0670152578401c8241042208c20a3c393028d0f4628f8281016a3b2a054c287015201b401c96b10dae146c03680390482) (ReplayFast.packedGroup 6 0x6040068219034a426c3c384830445086600b835d001a0862111c74925b5086e3c396748303060403582271e11086603590a8836301ac059806b211d06060c0806700d606ae85e800d213906060358181021203440d5800d03620abc7bf41b1801a01ac84441ab83020344084806b211e3e1401e82190e41060603581b103560f0c0c0821b001a03cc0358f7f034a12fc11190a50a26429c11890a924de08ce2c6806b068a59f4229830724c508c6a2e8415061e2402111c00d00d6071c160421b8302086c1268041001a005c079806b299a196439e8787034a42a417383d284370034035909a830301acae98181215e079c84f418180ea03cc03580410432432c20c8181213d086600b806b06ba082e17a90ce835701ac1e181aa83e701ac11141b19e12003478141ababb602ce006908880d7145c0598025005a01ac03d81ab072e028c0d58029005a042c79f41ab805a468a088c521236902ce08880670a2e082c06880b3020606c2088c06b00ce145c08891e70b2a082c03d91c7035600f47e88497021a4e546b080d123de4ddc8f941ab8222145c03391c700d6479c2ca820b0356042c6b091f305ea03420d5c1110a2e019c8e3806b23ce16541058f5101f206ac0868d61016607ca0d5c20b0a2e019c0888f51053603e47e882c301a202cc0d4d3f501c904461058111008206ac06841118352145c105806b00f60344187851f035600f408881830431044608895c71fb63f2c7f1813f269a3efc6f184b7209d06a60d48517041601ac068851f0436165420982688437473c902839301260c142938232835301dc28b820b03520e5c10d803d1f96034428f8fe301260c142938fe126ee3f9210dc20b0a2e034403b8103061e1994374821b04620a6c0e594711dd508c603b81030cca1bfcaa341a98a2e082c0358fdb08863d5a0afc0e72abe0e2cb52815f2aa902d60958ddc814704ac70e406b81a202d40d480a300d601ec00782c3039312fc03a830f0e9a4bac9de81be816b145c0d480a300d603440068fbf02123cfc14d851f0a3649b48d980b5235d06a60358517013d028e28b806b00ce028a035c06b041602a60be80d080d7145c214806b0416041c03d85211c3a01dc09f918b0082533407182310ea2147c14a91b5236246cc030861f08c24e440d4406b8a2e10a4035820b020e072402086650dd2533439e8521044a09e467f821b01c608e48d88307015246d20e4c4290416145c03581070a4208948c5851f072646cc04983050a4e46c48da824324ce08c437181c92452074ca02424d80ea0342124c4bf01a108f67a481e71e7908c632c866524520932109c02926f907be24392db265a1d2420a869924521d1a0f0c1f7003e51c20acd47103a605620efc03300ee199437486d703ee08940f081df043507b620c824326b9077e14181ec83931b8437386cd24b207240ef41e1844a07120e4c1e504dd071633293a30d9e0bfc0f081de836301040b041af8082505c1bb865b0e6a0f1c23f922901dd06ae03a81a6824f01e409341a78206058633296ac819707c40654155abf200cc333415184820b140ed81548243145c1da40efa76a33d498f40a98a4618ec97087e681370f2409083f90aee4d52048d4c727ce0f2203dc07b01a1014e28f8052810715dca6e407b80ce01ec00b8091089a043408580a90136020c016802901de38cc01485170836005cae38449034e0b947ad40ef80520d5c1f58ee71eaa0d741e88f528107010407980ef00ea199436b86ff0782020c28b829b1c920b0c072409b802e05440148f2b1c625754adb841b03f2084c04d8f3306ba3cd20a8c48d069a071428b80172afe45dc0d582da815301ec048810b00ce02a40a8802d00523cec719810b08950546085810d07820d5c03a8517002e03cc71a8e49053600f465f922f03dd02a603d8091089a019c124834d002e12340e2851722a607248bb409180f6019c0a880a9012206bc0b081b1005212fc1368517002e589c0f7822b8832553a0b0c1af005202440b085170836005cae38449034e093a0b0c4bf02c106be048804100ea005c07994cd0e7a06bc28b8ebd29f20b9c24181ee835f0f04048c1af069a00a400b80f308360244adb95d5036a07e4212821322da0d748b84091883600a402084bf012208ac93b823c835f06bc0d880f300ea0104a66873d002e12fc17382a90a2e07be764835d1d9906be11880f3038a01d4a66872b002e00341f3914706ba0b7a054c1af07ee02a20d7c0a9005200b4033807b02a207bc133828f0892468c92e81af234e1494b3691a8835f00b40d7428f8a2e571a133c517097e01d413382c3036a0c3c0df4267812200a400b80f32ad60d741d9963083df02a4016807b03de56a2109c41d048e0d94a1c41ef815200a4016806700f6054404881ef03f2577c0da8267042659148a54213802e455c1ae915a83df02a4033807b02a20244014802d2aea06d40f78487279649cc96d41ef80f6005c16d91b0838f1494b3641c581e601d401c86670e7a1084b06841d048e1eccabf415182a207142b18029002e03cc0e3821303de479c7a791e902120d747e791ed05860bea0f7c02903de071a109c029038e107c1b382132b863d3a109c02903df00b40f741c7802e084c8b08f2b2bb20d740fc81b505a507160a8848d01df0d5c020801701e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee03d84cf00fe003caf5407f837201ee03d807e82b7446c881407f872600640ad807e853f57dc84e426bab7e3864012909c82b7351414f807bac8a1134040810b0556034403d806d01e604341be80370cca1b5c135815b211a579c83c415b80d6447c879815b1e350df67c1806b1f2d0aae12d806b2b7a00ac84e429f84ce165420980811a8a0a7c03dce8300f639ba14fc29f1a8a03440408383055611fc1be43839f0601ec7cb426ba23a458c13590c0855703f41558383223e0b1c879429f853e0faa1f8c0211b010fae6a2808101a20f8403590c1211a0f9e9bb90c487c341e40169102870701ac86090c51f06091c1c143d79fa214547dd43d39faa144c7e8437986f20342050c10b02710206040829f01410f0e85280211b110a7e293964304cd0a7614f908281b33bfc14e8f228143036405083c327d20f0c05095a101b1008e78c80231c0d0e9e1d3802d00563b72174c2e9005a00ac78943c381b2020406880a104b601ac1e983c31cd50f4e1e9802b06f63c4a1e9c37b05d10e9e7bf80291dc50ba685480291e8907f68da85132381028604081fd00220364050832300b20e9c016909720e6424c1748f7c874f422403d90ee864739a40168e8e814307f4040801101b2016405083a700d6034473c93771ce9028606c80d107a600b403d80a11f26442420e832287a70f4c12f837b1f190f4e1e9844906f643921e9d0810657107419543c5a0ea009470341fd81b207f41cc408181b20204293849504ce0f1420a810b0b26001422680d107a656a417d90ab00523d1a1e9c005005a00ac9f482fb1e290f466ce8da1003a3c9a1e0cd9d1b26007478c438182524fca040c08107820e0406c8059078639ac0148e32878700b40158e2e87830e041cc80d8876f145478f43b3a0860e34820438181b202041c083b300b203441db93e92b410ede12080050006000418792bd043a0adc374845b0d6606cc0cc9385076b12dc20a83f0827356cc09c824f1bb901660868497072601621d9c10d092e0e4c12d8059881a4c7c65996bb00b10e0606c81fd81a202a40fe818b831600b40108d7a83fb07f41bd90a9003e36fa0fec02d00420dec6c6418ba112007c6d040a9a7660e02040c0a903fa0364054831d01a202040028003076639ac7348e7b1cf200ac18984c3281e1bfc37d86b3248e1e6c0cb827b0bfa0ffc0c587a6876702a406c802d02fa3a3a1d3ce67005a39fa18ec3b7005a0c721ccc3991a5e00b469a4399803e00847354151acb6403a054c0d902a202a47be802d1f4d064e0028001058a07540ee9321032502a60548122871759ec854415182a203641c583a7212642641cc9096874f00b48a3914b229a0e6620e833b01a10e2e0a880d901520e2c873841d065603421c5c00301a206d418984c306ee1984163841d21c90e0629b907486f3130c20b4157821600620a8c0d902ae0de40a88229211105460a8825d2155054612e815123850de60ab82d90a4a036401683792132425c16480d1056a0cbc0da831516410de6016852507260d1c12e8e6086ef06d4189837682af0d94292839306f20d1c06c800502ae42a48e191c10622496c37f86b301a2130cab141578a4a0b1c06c80050002034415a832f063206d4a078b210df20e649f8869916662cbc2db815686f3149406c802d05b2421c8428311058e0cbc06882b5036a2c821bbc4c3037d07f60fe8e4286df147428a921886cf48a4b30434b82063da219fc41505f506368a485132289036614a80d900d606341c342e9883a0ba4068418d852a0cfc06c806b01a20f04849841d03190cfe00880d881eb03d478040118a4a004218fc31f067d036606c82b18a4e0d2a14cd35905320ac206cc0d906cb58b48a2834d8a2e422206cc0d9050e0e1a06cc295069a03621acc0f91db90d3628b851521560e3485440d9868a0a541d7834b0a4a0d3495280d906b10d36038858f0a4205641a69449096e46c48db81ad23690d3601c8fe50456038a1a5c393068a0d1e2c7811281b3436c20e824701b259821a2c0e106732dec289851d2141038628f852101c10ca61d385210845014e029881484eb09d41b742e1848a0b82192cfa701fa407a17fc515068d0bee261937906261ce492c879d2a550b9620a83e085b7145469a42d38a2a145c73542c1a4ea39fa154d0f70a2a43ba14ad66b15950a3eb35827f8a2e441a0adc29b02b509e61888348834b0694ae9426da0be40ea134c4e7109d099e2c98d60829704140a54171820605c2132c1050671093e01695b080230e5c008423b8476111a126c1091ba108ce082827e8387070c3af421180e60842118c02104c908ae08180d0838f071c83a4227a15614648704223a14a0b2c85441ef8a4246fa0e3c51f221506ee29295f8836301d408281ba8357145484d418180d6019c0d5800f00d606c40c0810901a207cc00682231efe0b0c0e390a50892591473581ef2151071e006801706ba071c85490a7090e177caf792da8447060406881f3097e0034084806b0446426c7bf822b2149088e0f9800d0302034408481b1002e01ac1ae90a9097e0b149cc93f8830306c40c081e7044603cc03596452152144c85381a5097e08cc9294223836206040f3821980d6427a0c0c06b0302086400680f3034a426c85284bf05ce1ce4937926b068a114a10cc06b0362) (ReplayFast.packedGroup 6 0x2de04c8527072602da02ac01100aa031e95c909e80ab004429080548133016406381570a4a02641c980932c99055e02c85210131031e02c80990a420d94082966b0a2a59cc1d590d5055639ca04cc3650726026429280b78126036204cc099215239ac85284210e6a0d9c83a409980d609fa02cc05900224f5202cc0112346145c84f405584324412008c011092e016402a8099084e0f6c1df4099816e015410a80c680ab02dc1b9809900b20044086826700aa02dc24b939506e610acaf18156816f02dc0b2818d042a5a0a0c6c0b702ca085428e851520c602dc0b2821500220434133836f00b200440b28215031a0a520b2c0b700aa5a0c02a80590022125c0868267052a02dc9ca851d0a2a0c041b7937720c502de05b829502ca0164008810d04ce125c9ca914b229a451c80f84c3057902de05b821503fe02dc008810d042a099c0fe8295016e085402c8011031b125c9ca9377060102de02a818d00b200440868267092e01540fe939506020a540b282c526ee410c12180b680ab01640088497021a099c2c787c1077e06f4539845b02ee015438882d4842b0044134923083d7040c2324183805a009c6f74165830600420abd19f085e466a0a8d0a526ee42a2008c2b10021051e0ab82e8822b14742908dfe81b3038416740a18142006205bc07706220c5c91692bc80f7036414d829c802302dc20880b7054201ec05680b7085601ec05b801105520b2416c811500b24e540a384572d060ad40ff8319188e453205bc07b03d6085405b8059272a11fc056852508660a9c1e982c502ca1d349f582390df22c7c2ba40b7816e07ac1b781fc816f085407f81eb02a2016403d939508fe149421980b7061e0c448378318842b06e40f5c11500f50546008807a816f0b0c01e847927121b4203dc151082205440f58151042a01ec0c6836f016e01ccb4040b7848600f49e486d7016e0964332425f80ee01cc04c425980b211340158027064204fc28a95d4816f03f4afa407b842a05441b980b704b240bc8a59165230a54d403d86e9005a00ac923825f1e69096612193c90da61b9412c829704864f2436986e50dae491c03b846f04c257d401e80fd2a6a19940158f3684c30164085934d027e12dc1f689be84b30c64912901e816f090c035909700d60dcc9e486d70da648a43729089211a491c035858f007a016403b846f060e59f412c80b701fa196401582ee84bf016412cc10b269a04fc25b83ed1be10856154815182a2096410a41498066052212cc15115fa097c9bb826082a305441808259038e00f41ab82090a2a41847ad821780560bd2104c2ff2361071eb32910882a305440dc922f01a106e610481c682a30b1c0a88217245e09c4838415182a248bc1388efd208505460a8830f281e1bec3cd837302b606e43169480858f0b1c10b922f00d64022163c58f01fe0b1c14a803d245e090c17686d1060e59f21b9c0590992358a1abc48f19650c06070838e85ff145c85242ed85da590481c42ed8a2a101a169c2ff1f7e14847c3427dace60b7c8544261ac6a3da20dcd131221d020608183130101031eaf180c6833b42ac0138e02818f4664289919c810300e4932405980b2020406380ad053d031e0408059015a031c08ac58f028d03c6290827c812f430c855407b862a310202cc365012e01ec1d7805901e20dcc8739081022a3e240868267071a439208ac3af04ba0dca078c38701e204540ce826101e60434b2b8247007206e2130c24704c2099c1c6900884c300e408183130da20b140438267076259520dcc2c30da20c4c82c419d822a0e4c0dc810b021a14647fb8f7b060206720dcc11504c206e47bd82671fee01cc8428311048a0cec1da965c84c3009c0438dee822b113483a8039048e0984079810b021a57447fd8357022909861338ffb06f642a20f7c3131ff503c68559087048e07bc085810d1e2a402c7c7802b01e107be133900b06f643b202cc07b00b20b4c130810d021607bc29091091e8240f47e0802902290b4e130852105a50456036831302290b4e81e910904ce0dec8de4059850e0164086810b00f60b4c29082ec8603149c2c9811285db03cc18082ec86af569c98483a68603091c01c80f306321b441618f69074e0be2176d00f1f26096c78c806d062600dc01842d3821a042c290910f1f8e410c7a3824700da00a4176405980b20a1a101c2d31d4501662908203012e01ec02c40f180da0bb202cc3010726099c00c831906fa018c68f86e90dce496402c81030766403a02cd65501e20a2c6c98f930536016478c4301810e08a41e2420380f6148410142f982060d5a155c2c52ccd080e887826720860dec8e1419d806e03fc03681b506260be410182ab251612dc78990df033a53ac70042f982720ba4180862d29d612dc17c437d806e03fc18c816686af0c3c0b3409780f602041ab80f302160434068842b07ae025c1be907904ba431a1bec03700da10d432c865f245249641be8313022a0a2c14d8f1a86fb4484af391fa86af02041ab90c1211a41e413383e701a10d5e040848d01020df41c18357010214841c991030072099c00c80d1233e018c08180e2870700b400f84351f7636d4181805886fb01ec040837d0a4203fc8d091032caa3a7a1bec3e1005a466c13891a0855700dc34e41b981fe00dc03fc31102cd)) (q (ReplayFast.packedGroup 6 0xe441ea819c859f01041c241f383e657dc0c241f3826a011414b82df059e07cc165806720e63fdc17c8e6685bf132415342cfa12e402417c8e7883e703a42da823703e639a49bb8e50859742648058e7b00760be215fce6901f238ba15cd08700820ae215dc397068e5a0a0f9cff71cce07cc84242b9a10e0e1480542919e2638bc11bc41f0595084e35f82131ff1061684e81851efe422483a827100ce42aa117c391270a053495e4185845e021c6f980692112061411b8139026a39ac7fd8245061e4af405c839084c711fc1c84185810e37cc0349089046e41d40208184845f08bc043823a845f422411780731ff508be6be803520ea090c03390ab0622174c178822e846f040c7fd4045871e011406342339cce04ac6f741ed9efe422483a8485058609c40f690ab00ce4272022c045046e01dc11984191efe385493c90ab08c203640308298846f0114131823707b9098e7bf80b7816e3fea11bc08729a601a4119c2bb052501160638045083201dc16380d105ce12fc39a87390e7a48a43b886b10cd208cc11b830f25d60ccc130c3f3033107fe20c908920ea090c1308ffa83fb00ec20f9368808b0a7c1b28045058e07fc0fe803b026a58920fec087040607f401381351bce3754187841f1a3e1b8c1d19444840701cc10141ff810e0b1c8448ffb1be60c3c0ff80012b6604d47358205883e09149c2832d072107fe187807320ea010436e41fd8086197432c85150dca1dcc914966b00ce090c93381fd2d5e15742e98327069e0ae41318311040a33bc38b418580ce090c34090aa808b011485290cb078606146c4803503fd09a61d2828083ff4014040c0810501061602290c1008a36241e190cb2126401485283cd006a041ca67872b2ade439428e90e30b161d44039865f061e420403390e7098207fa022c045030a034403b82911b0635ec1348d788523008420c8035046206c4081908e832b106403b941d073632d20c2c0450832427c6be803501a20b9c0d88735246648a41dc80472d5e41d205bd089245e41d2022c045213a42f46c080d104be00d401096b10dd241e405b908c808b04d4148833d008a0afc6c18e7105fa40041e6841f048a516c95a81950e4e061418d42bf808a0a4416382bf1af634bc6b7830f083e0be468f83a31a050b1e08281071ff10afe010833d057d01161488d7d1cd63fec8448245083e0be41878d1f0dc648cc9408044857f197437282bf1ff241cc033953521310afe32e86e52cd6019c12195ed201603a42e942bd80fa0062158c2f7211e03fc7c24209a8560a6207dc209211e03ec78042ada72e427a155d089215601fc73542a9896e0a9e24c82ac846f01dc20c8ce320e60104121891103fa5abca9a926724861584184830d05c6098c96c8236854712f41a4404587720114a23429d807600fc71e4297807601047334291807600d4697427fa18e0e348624269861e12fc4884215803a0852133c0691bed098618784bf25250966a4680d08433007478a42138206084a0d5c3130355085610885d3042703e4778420981f2041c784420380d2379a0ffd29d270d07f6121922083e7107c19d41bb808256720dac41f29b906b60958df4835713046f44195883e01b4a0e40dd835642c206bc41501ba035a0c6c22527dd059629082df051e0f8c02a8059020e0654019807701c50196032937c81c7064c0714099801a02620abc0390cc60eb208fc393075e14741af859121d10326162931c80ab015406840b9856e032202dc3130545015602d8055213a0154afb405b8a42015402d40b7abda4302046c1f300d6432202ac36500b2015400880b70aa64e5423f808d03ce04fc34a939508fe4b6c3a887010e961cdc25f83ed2cd614846ef93eb2c1e3802046d2db0e961b9435784bf020602c403a8011264e2b2c05c806b21420c3cabe8181032e023409f8df281734b6c3a887010e961e6c25f810300ea0d8c18c931b0bfe56143cb82bf0586588a05bc059016e02e4293966b0a421454b39937721a902e6afc86692cd6148428a95ed21a902de02c80b70a4e0824565815126ee0b7a05bc30f2bf219a4380957d142a08240ec95ed20e9026628a916881030e94142405586ca026402a80750022040c0f380b7097e1a54040852701720c4cafc86b50e02066414681b3056e11a414940b98d2a12fc03a8521210e3e3c73d830300723c54a5d83a10ea1020602a8099016e02e42908387075601d4b3580812ce502e604c80550a42421c876837b1cf502de081807500221484969907b1ce243440ab80391f0a0dec867945d06061054784802b26f90266008805509a259241b28165020a01d404c90ab1cd641d418981571efe02dc854852728ba0c0cafc84151e061c04a6a93d7023e54f205bc313020a06b43cb90a50e0206ea04cc1650132080c29381052bf21ad43808363062607acab1925b05360bcca2e8303094210547a1858b05f5026614881650132149408280752bf21ad438080b906c60c4c0f58199051a0a6c0d982b7049a3d1405b8f1881730cbc16c82f3017206d4593416580ea00448d6909f1d42450c8828103007202dc8d581571f7a5174181841504263cf20abc07505860dda05bc193010102661b182090a2e46d4751841d0e75015605b805501321644293839302ae1284666809308d5055e1b286950525) (ReplayFast.packedGroup 6 0x3dc07440ef872a0492074c225086d033628b8110816f01a49b640b1853607aa052c5170a4201a470e4093801a41d203fc41d007206c203ec07704cd00762a9801c80b30b2424380592701016e019806480b357bca76402f821a0a9a00ec02f01de016402a805b003901ee25f8de880bb00cc01e8d5880b301648478d7b07a23fe48398033014a09da02cc01d01de016402e80d100f6149c1c49377138d01ee18783932bf219a438095ed142a024c03d405d853e016e03389c6805f0004017401d80020074017c01101b900761b280ef019a025c017801d00aa03ec063807d03ce021ca3a846700b601746ea407d9e060174735402f81de007402a842700fa03340fa80f520ea51740a8401d81f602c400e908f1e0242646bd83d11cd23fe4017806d0982199c3a894bb21110076058807f1e12360c7389001003a02da03fc0b101f601fc07484c1021e01cc1c080fd022a199c3a894bb0555045601780331ccd043e6a1805d1a5d03f605b8e2e81d339446b78ef101d20cf4122802f042901fe6c7807f201639ec05bc02f05f102c604b80b1211e35ec1e88ff901d2037c83940b181de016404b80fd01a20c4c1c080fb000202dc05840fd81de01f407e81f5213d03f60778427012e03f426082090626109c03e8137021e079ca2e8f031be642a493892b726f503f603e81f51ff502c60588d8101be41e202ec4c12cde091437486e700ba1d3c92c8453023a07aa077c00101b9037e1218033027502de0b680b7029255a46be40b79dfe119c83a40b1a15a3c1c02a801d1b01022633b90aa80ff08646c74045872e043415e40358a524282000c001006a011403f838f0216113407980892bb63fe49f48073046a423420c834321210226086810b089a0224068922f046a096c917803f01e6065483c4089aba60e9c1678f7a80ff0004022844d214a02dcae8404580020114000807f001a031a03fc03500fe42740ff909e80ff019c83a4035800200d41c7807f021a042c07980891efa42647fc93e9007e533c39e867b211a145419b82ba8113042c044802b28e9022608682b9052609c4b35407f821a03d201ac001006a0116852800d219500d60008035213e42ac0009089062205340f690750212090c7fd8f03246e1304374805d0e9e046c9c34035801a4f52000c38f008a01fc0008035053a037c1c380890162560406c93d908fe0ea491f40b1808a01fc0008035053a037c1c3808900ee1064058815c811309142ca908901b24f6423f839101120c1c315861081bf000401a829d00fe0e1c12280df1efa0de484c40df883201dc06f824501de0c4418b929107361b8c9198d1a81df09ac7c740df848a3dfc84490ab01be0c441174035808a01fc000813d006a03bcb1280d12b020364187826327b103be2f88077083211348448e6b0076091406c93d908fe0e44921865b244e02241a9830f09aa1c9c262958e81b312dc1a480c1861e034201ac07f0002011414b8419030a036415384b72c9e1cd491983b90746106414b80d9054e12dcb27873524660ee41e3873d0cd21dc491492810a2a126407e813d00ee065428c803501de091416e82e1018206d4b37862f036e1dec98b40ef852e01dc15f816f04e900d684380ef0069036607e829700ee045406c816f04ea08140748e60822b03f414b813d00ee10640ca821302f605bc13a820506225a0a07ec13d083203f415384b72c9e1cd491995651a5e363c13c8d7a81fb03f40c580a9073200846c7838d1b1903f614b8077083206540bd80fd02de09d4122928501a103f615f80fd048a04520bdc0771cf642648769087031e05ea06cc02b27d2036478a4185a11242ac735831104460aa41a441159af6425c9b9956481fb03e406cc311052100d684c80f91e29000603f8045006a04541cb812b00ee03f406c800100ee06140c340d981fa04541cb812b00ee10647bf803f01b2057208ac1bb072e04ac03b80fd01ea04540ca40018002045609c802702de04520c2c03f2cad03f606880fd02063df2058c0b102de5a0c07f8328816302c407f835881eb3dfc84490ab04e241d206fcf7f01fe4222058c0f51ef9014e095823a806b061403f8077008a0e5c01a812b01be014c8398df10082009c2008187035e084a029c39702560344058830f03e6014c84283b1059d07ce187841907c60e5c9bb82330a32100483f9249043e1474841840f0791037e02283970256061403f841901a2037c84c8c6720e5037e068841903e64a1428a80de83e7067415c4053854e12dc28a891120f900d60c2807f008a034403b81f31af600d4118821302de014a0f9c077020608c4a27418580fe01140a6800100ee0e5c00c807901b304e40b780d8829b422406882cf20e901fe0c295f703e60614022807f026a009c0a68d3f297a0db418e8df10b8a377a0a6c135000a000c0008237083e0914b2b826b01d20e449c29597029a4af47fc426ba016171484c42379c7a39ec19182711ccd07f6138836480ff07cc0c28045026a0a7419e807f0596522c23f823701fa07f497683cb1ce508de7be8f6305f238f203fc0e900fe03f40b3962480ff3df47b18e3d020601fa07ec0fd01fe3fe20f9c185008a0e5c0f98001004200ac11b8d8104d63c1c09580d11cde0814187908c846f01141cb82bd004e021c18e8df11bce0b7c1878e01046e))) (q (q (ReplayFast.packedGroup 6 0x3e02099c4830266246a0b8c39707bd032e1cb83930592246c244848707f502ce0558397072a066c03582b101a208b411c836504be0c3c95e93bf016502ae055822d010b00740cd8395072e134406882b5010a032c49a40ab872e02ac0b880d104ca0baa065c397072a26a2055c2390156066c068836500e60c3c91b81ad0dd102ae11c839707260e54068836504be0c3c10e86e30dd206b4035818500d648a4073850b0026141c910800101960adc31d8415015603520d6c39501a20e5c1c984d1056a24d48959649012a00b4ac640d380260da41b580d2833f02b402a419d85b634e20cdc06b00390576187869a8247446403590bc809300a402440eba15602b400e8ee500aa363c00890d1020e431c03b939508fe03ac010819c81d702b401980eb00aa363a075c0eb015a015409140eb806602b402a8dc902ba36c4b0781648193426c035919480c300b40cf4015852a1494291827d00c20e7c290851527aa00540cd90be802b148400e93d50a2a14941cf80670e8a0d9400a90da80c30a5414c852304fa06b4030806b0442145c8db80c902420d94083838d0622064c0c78ea306b60292064c06b0a2e46dc29283550a4609f424180c906c90186292829506aa0a64291827d068a428484f8483035e03ac030846104360d92075d09d0a4a0d54291827d214242ac0758364835f0a5400e909f00ce1d141b28015215506b614a8525008203d20d3d113220105868919104807701cc0b04037807600dc7ca41a1815a46c2053c0e700f2130c18a80a6833f007401381ac8337012c06841978256093a088c2290495029e053819b032e0684358821f0e7204420ced2d32621055e03b815681d3130c074418b808200f40da4183885a0d4206bcdc11abe09c46de408f80ee368a028c0410cb248a402086590cea0f3c0fd9427011e035c0284179872e05e2065d229246601041dc80cb2a4505e6086812a82cf12fc0cc41638082094a0a2c04102890576019803d1ad9055e0348e2481df149c077414da42e046490d414b8cca1ba433387a1062212f417281628287199c3a88313270e13042308612828301cc0348dea81ef052c07b40f9858a2de207bc14101f203dc81241419e5a040c77d413b830e197a057c02f093202ba07fc0ff0695048e01c80331a79047e01e81168237040c1ba41178586497a025c04100950376043805480df01bc0348dd6808f011c9db40bd808200f40cf408b811609ea059c2c31f1902861cb80a08137148408f4091807e06ba041c15d033902060c183c480ff00040a640718022079a036c02503bd012e1d58080803b0e1c002c09b018e271c02580dd003a001419c806700aa01c4123806d017a10740418535028101b6033806f00da423484e810702ae047a038c06700de00e484990c1214a0f0c12081070cba174cac88737060e087c04883d880db01fc068401d800a012c03680b300e20072059c117218101c6036809700e202f408d80b304ba06ec18181228167422405980271be1045e08b90928237062c11d825d02864e6a05ed09d00aa0fc2038c071012e0226b2a836480e3026c083962d055901b600283e300aa01b4163807080db062c044831100d901c603880390cce1cf405e84bd1b0a595484940bda1ce02f484c406d81120a8c1e1400586720c14056806f0072026c00290c70482034496981052c7a0c5420b813b0dd21b9c359874f24b2065c9c3811b08c23c1c68e81a72119001605685250672026c0b380d125a60154002818b03d602242c5806d09420cfca2e41678672034401c828500de04140b3826903d9059e1c9812e817b107412080710072059c0bc80bd02ae0d043bb830b0ac107b68548157211107ae0c5837b071501b60c5939b061e01b20a0d0a30042361a08bc107022e02b485290e7001a5954013808706e1045e08390bb213659540068027010e37d2025c09b018e271c0a0804b022e425c20d8258822f041c038841b0076092408b937d21520ea41d19314809705040f58001067218ec02584b71cb20b32025c63b0a4601c420d83ef0f3e1cd423f9229009507ae1b2841b012e090477c41418282019c14f414182820d9413f81ed020e00ec0f594eb285612dc20a8117071107ae03781eb02ae0e220f5c19d071a0ec20a0c29f0002050419c406d80da114204dc01103d6000483b909b000200440a681f32176019c856908b01360cc20f9c011089a07cc85c851d216e32cc845849904ba06d20f9c011071a422a0f5c11903d507b618f838d044d07ae1b28389138e0dec06841bb86ca025c1c4838d138d06de008909a836b3e140088f80835f1224979940e834f0c3c0cb85bf0515065603981a68167004484780b3010d061e3589259030d063e33294130dfe4eaa0c6c23d001a3ce20c3d26b020e0c4c260938104c20a3206cc47f2635026e85a814d01b24d32041c41d048a01bc04d821f04a24f1c37183f90ee2020cb42418584e642ba0bdc02d00523ce20b6cead001a3a7205bc025016d057601680251c45054600090b4829b007485a414988164e4a09bc4bf020e018423090eb08a60fe43a59629079104c609890ac824b0c3c07d411d803a432a08ac01d21490446ae7924c821f01cc08192872af902de0349287016d0406000909a81fb04041b040e181de038207dc069031903d610380dc81d3) (ReplayFast.packedGroup 6 0x1bfc91992470cca01840508cb3269a11fc25b83bb073a493201ac0d1002202cc051909b211241d47bf830f014e42a40488035023d029e1cb812e814702cc068801100e6028c03a8f93220243bca74830f0dfe503c08c910c814700441b28163061e02dc051409386ca043c03982c30125028e1cb851701310206008813080eb02a4009808080db10649be936908fe12dc036400d801a01d2050c00d032d01860068060813f003406e409d801a061a029c00d00a5026600680a2810f003405a407f801a021a038c00d027d004e006801280db003422f4019801a0062032c00d0269017e082816680b305cc1b2404f85a20d92024c2f506c900de1578364806300e401b402ba6ee0d9200bd3eb06c9003e0368364801b0a540158031001e005c006844d0092064402790a1213606040cf90ab04e24292027c017001a01240c88031001e07e4035918b236e067c02a91b1207201648da852701c101260158031007a005c00680f3009201ac28b91b720720c4c08b4049806200f400b802b001a113407990a1030242ac0f78116801f005c2268031027a0a54b29802b00620b0c00b800d01e601249109269001e1bfc137828d03a60c3c7fd400f83e208e40188017090a00ac161803d001a03cc00787290d3e4edcaab80fd02a60f1c20a81b3017605ac02780db00be34d2024c031002e121401582c3007a003407986d70daa1ca434f874f24b24edcaab947f229e1154137820f095a10ec26985a319ae1daa015c02b013e005a015c017001a0d3200bc36500ca042c008801700561024024802b802e00c40388065021600447fe8201055d005e0188071007a019408580f3005602647788073002e1bfc04e8664802f0194038802b02160264778801100fe00c4161801701e64fac5bc8f1306ba3c5204ec0710056026401882c30df21bec91486e524d207c400e80650216004403f8031027a003c1c080a10306057c783409980e200c416180d10132027407286f90df648a43729269039a55f204ec2c303ae0744abe922b27fd02660398031058600f407995930127024c0e5947080570124015409380e606a2015c0650216004403f8119012601c40328031007a042c00b80f3001e02640a3802b2b4e0c3c08b8529012102660388031055e05fa049c07100624284801802b055d01c603889c680f700440d3407180ca042c02483b71e3101262908048807705f401d406582c2031c076806500620b0c079806b0a420c64157807303b61e3a032c099228501260c4828f0052145c81c82af00630b4c086803100920884ae8404980620fa4024803105a604240868017005614840d2908f023a01c400a90af0226010428e90cd0b16082a024c2d3021a0584018c03105a601241b2809304be042402a8381001a034408680f300ca045484e8d7d002a0552032c00d01a20154084810d00d601eca0081650a4e0192049c2d3001a01240338319021200c4056811501e6024c77a95a70536146c12580fb04da395ca1e8dea81270b4c084800d006202b408a851723620b4c084800d009200c4056811500ce0c6428f93772bda1b9c92c954905360a940778f4280cb0154094806b001a03cc03d814f00ca1bfc0198d490162370203dc12900d63cec6da91a105360c4c019811a8093003456540318062012414780310126012600682d3018a0d94006810900923c0c035812d017e3d1a024c365061e01cc020800d0212003c024801d000201ec84e80670e8a10b420290ab09da08e40d580d5042237cc073838080f70d940398041061e0124000801d001a005c07984bf00f6095c6f990a906ba42acb2380a7214e0e042c58142806300341698109021a03cc1b2903300e60c3c018809d031a426c064918702f601240749655028a385c053816c813b00348804031801a4404006903306ca0b4c084810d031a0c3c039800d02120434079909b019205ec14d851b00625954092809d231a05140b68e17043e052205cc04101c502ce07f8324815741ec0089076812b41d405b8e06811b048414f4085810a06cc126881b056e0362042d2d1017206fa009c013025501d600c8013852a0d94009839707260e5426880d1056a0c3c49a912b012a592401680410329004e1cb808d00260adc1ca80d1020e021412f830f257a08e4116401380d6004c0558393093e4c7c953807e8027021407380ab072e0e4c1ca80b3019605dc069813309e6004c03a806b024642b48628483058a246a03ac075072e0e54a9d8075072a034407b8f55240238e486240f7872a0e5c2688393058a246c48f8483012901d61cb8393072a42748c39197233e01ac24184d128022602009c39701ee0e540688017072601d4009816909f21344a0089811322247c2de82e91d6246ac09d91c282d30e5c1c985f100d60324854909f061e12fc12b401381a20e5c1c9816900d6004c85790cf1e12010410b40138726004c02581c9058a42e20b4c39501a20e5c1c984d10a424b4c48f82c52172012c8674133802e004c06a84ef02d1032e07380ca81a7034c16a40cb802606f406540b381ce004c0ba9583016613cc065c68b01a902ce98f96bb103502ae1cb83930156128c16c80b301962bf41fe839707260e54099915b23ca472c16184bd09a2247a099c48512360b0c15040cb872e02ac16c83930946032c0b8813307ca)) (q (ReplayFast.packedGroup 6 0x90c00580070022068407a87970e02018c1bf401180020d940018295002a0c4400580130f2e1bec3cd85fb0dfe001c162801903ee0504006851b0a2e01dc6e28c93002e004407a4013801e01cc820400d80c6004c006806e8027004c0a040158002148400280732085003e00080030a2e14848d1800f002a0a54000804101ea149c00d80e100a9006e14a80010a2e010407a8527007200cc0ce84bb1b8d00661b280570529005e1b28001052a041c0888001052a07dc6da8c01287a36ea007c00f002b0d94000810700760342007c295001e010407a809f052a000401980c2801f0a54000800f07c60054020803301ea145c02a8d28802b0d94000801500ee041c00b8311011e076c0c7401780020014290800f1c4500560008365000a003c03b80150a42005c1888e22802f0d94000810703ba063a00ac29500020f8c020803301ea0154061400f86ca000414a807707c6041c28b800f002a005c02080f50a4201546dc401786ca000414a8025020e063c14181d328dd00560008365052a00140838077001e145c11283e3011e005402080f500aa374a00ac365052a00040128225020e0712002c29500d600064e38003018e000400c808c80030f8c000800501a2012c07a8055289d001600083e3000a339c6be805501ea010400a801b01a10056068801d000235f4009813907c6015407a8df300ee0d9418784bf2972100c7bf90a3010a42ac09b8344800300041b28005003a010c01980d1061e12fc00a801719ce006c11d807100f203d412b90a903920adc953847f25b61d2491980470565006e1b2830f00ee041c32f8037050a06c414094f904221ac421c84db094a08fc0e1805e802f00cc025802101ea012404d401580060f8c06884bf06ca0c3c26882b5126a00cc0218001002a01dc083801d002e42ac029814a802f000c019801500ee0d94083804b004203d40a580ea80030d94060800101ea0e4c00e83e300aa014c03b836501a212fc00b8515003e48941c280df00361b9c02e809d1b1d007e1f1800101ea015403b8365020e3624952805a803700ac04d4017800203d41c9801d00a6429406f8d7c8023120c02087290e9e4ff41de8dcf08aa12b421d84d327c5000e14c800300220d540018011073d000e00b80030033019400e400386ca005c14a8001023200741158003072e010400c8515003e004c029808d008201dc00d401f8a2a010400081190456000c03e94d3004e006e33286ff21b203e486d4019803a08ac1cb909d215642a403b8311058a1e5c80c878f0dfe014c923801301a2022c6f9401786ca005c14780190082000c00d81930092013200dc0190aa6000c08c814d0a2a470a00cc22b00320a1c1158041062202dc28b83970a42026200bc28f0a2e005c1158003003646dc767802d0495006e1158017050e0066114808880070044001801b01a2006483a81012136010485081192152012428995b30346429a00cc295003600441cf834503460062001c003003701ac14a4003800600441cb801d20ea37cc84d8ffb06ca004c03c8073045642846be805300a1000e00d800306c9006e290966b00224b7c00e83970032068c093833480330e5c0008041003a034405085150232012486c4017802e000411583970032018c05c80cc802f000c1cb80170036000400f802d0052009402980af010d007e16780ce8037006cb2d830f000600bc25b83970032011403c815b0a2a382c82780008037005c001802f096e12641159107201e01cc187801f1c0e01140ad8419003649146c987390d62066493881b310363c6200fc1790005005e078800080070b4c0118003002e007c01b8030803f007c036401780220e5c7fe803700c2426a001c2990046005c1698035007e000c01e8521087900f601a803f00ce0b0c115803d02b200b418c82551d5500f60ac852105ae075408f4003802e008c1698035007e019c009835b0006013c29080d6800700d4009803f00ce00f4115800300b21484049904280b300d401f822b0a420b5c6ba81f7023d00fe00e835b000100d601a8203014a00d601a803f017e056201fc01d000213243a2403580ce00f41158083006a00fc03480931bd900fe0348e02806b019c0418159012d008e169822b00f600fc01189c70a42403c1878094804701fc00bc02300f6008c16982c3007a005c02c801f0a420044064822b2032020200fc06b058600441cb8061003e36cc009822b0022329401a40598022008c96f81b6802f0b4c01e82c3004608ac008815700da199402c86ff16f2005ca25851d036d005e008807500d642dc00b815080eb00448f1801723c101b6008839700c207040db402380460b4c1a28017000201ac290851701e207f48db40238372056c03b807505a600fc115858f002e01b401f815b00ee02448848d9302de008c00982c10656403a048c02d000101d6169803f045602341a2801700ee013c03a804300420f040b7910880eb00fc2c7806d80da071a027c1e1000100c60088cba802f034400b8365002200c4039801d02060c3c0be818e806300c405e82c0806b44040278e9c802f029c01a80d10a42097c226801700ea02ac7bd9073210a53a40ae401784be11341b2818b020602447c18f8d0146005a048c30f04be004405490ad218a01241d1809081530b0c1878103051a028e00883970df2) (q (ReplayFast.packedGroup 3 0x41c1064009801e09f2002c365052a003c00282c504f90016007829506ca0004005800d0a2e010407a81650066001437c922903d2090c00481a11b69002614a80010016003400286f9245207a412185170082004407a4005800a0d940008007052a002c0098517008203d4019800916f20a246e081d900aa499c0d0401380020d9414a80050016003428b804101ea00cc00486e30dce48a492c81e916f2090c6e0801183420152006c2950002001c1b2800903ca078c0e781d30df9002e2908000800f0004290836500020a54001800d0016005428b800700260b1400c81f71b960d9400082950a2e0054188801326ce) (ReplayFast.packedGroup 0 0x52a00041b280030016001c002800901c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32384 : (runProg 6 (evenMask 217) (s32384,get4 s32384 0) p32384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h77 h82 h83 h85 h89 h98 h110 h111 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s32384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R (R Z7404 u77 77) u82 82),(R u1 Z3 1)⟩,⟨Z1010,Z4860,Z7817,Z1010⟩,⟨Z1931,Z5531,Z1931,Z1931⟩,⟨Z3134,(R Z6957 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z247,Z4276,(R (R Z7497 u82 82) u83 83),Z247⟩,⟨(R u96 Z1247 96),Z5012,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2191,Z5841,Z2191,Z2191⟩,⟨Z3386,(R Z7098 u83 83),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z421 1),Z4454,(R (R Z7588 u83 83) u98 98),(R u1 Z421 1)⟩,⟨(R u96 Z1456 96),Z5212,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2469 48),(R Z6501 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,(R (R Z7204 u82 82) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z622,Z4676,(R Z7728 u89 89),Z622⟩,⟨(R u32 Z1640 32),Z5375,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2870,(R Z6798 u82 82),Z2870,Z2870⟩,⟨Z3830,(R Z7311 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R (R Z7435 u77 77) u89 89),(R u1 Z39 1)⟩,⟨(R u21 Z1096 21),Z4920,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2002 u47 47),Z5588,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3191,(R Z6999 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z288,Z4318,(R (R (R Z7525 u82 82) u98 98) u116 116),Z288⟩,⟨Z1324,Z5062,Z1324,Z1324⟩,⟨Z2235,(R Z6061 u98 98),Z2235,Z2235⟩,⟨Z3430,(R Z7130 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z481,Z4498,(R Z7611 u83 83),Z481⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5247,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6657 u116 116),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3639,(R Z7223 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z678,Z4736,(R Z7747 u98 98),Z678⟩,⟨Z1727,Z5414,Z1727,Z1727⟩,⟨Z2965,(R (R Z6829 u89 89) u98 98),Z2965,Z2965⟩,⟨Z3872,(R Z7329 u83 83),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R (R Z7451 u77 77) u98 98),(R u1 Z104 1)⟩,⟨(R u21 Z1160 21),Z4945,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),Z5631,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u111 Z3251 111),(R Z7057 u89 89),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z323,Z4366,(R Z7542 u82 82),Z323⟩,⟨Z1372,Z5101,Z1372,Z1372⟩,⟨Z2314,Z6205,Z2314,Z2314⟩,⟨Z3460,Z7155,Z3460,Z3460⟩⟩,⟨⟨Z519,Z4556,(R (R Z7689 u89 89) u98 98),Z519⟩,⟨(R u96 Z1556 96),Z5301,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2754,(R Z6749 u77 77),Z2754,Z2754⟩,⟨Z3675,(R Z7253 u98 98),Z3675,Z3675⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4773,(R Z7766 u98 98),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1814 u67 67),Z5444,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6847 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3976,(R Z7358 u98 98),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4234,(R (R Z7475 u77 77) u116 116),(R Z193 u66 66)⟩,⟨(R u32 Z1210 32),Z4971,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,Z5692,Z2136,Z2136⟩,⟨Z3324,(R Z7079 u77 77),Z3324,Z3324⟩⟩,⟨⟨Z377,Z4418,(R Z7560 u82 82),Z377⟩,⟨(R u32 Z1414 32),Z5170,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2362 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3517,(R Z7177 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z550,Z4604,(R (R Z7706 u89 89) u116 116),Z550⟩,⟨(R u96 Z1599 96),Z5339,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6770,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3756,Z7291,Z3756,Z3756⟩⟩,⟨⟨Z941,Z4812,Z7793,Z941⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z5476,(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z3075,(R Z6922 u98 98),Z3075,Z3075⟩,⟨Z4030,(R Z7384 u116 116),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4086,(R (R Z7409 u77 77) u82 82),(R u1 Z9 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4866,Z7827,(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1950,Z5550,Z1950,Z1950⟩,⟨(R Z3152 u117 117),(R Z6963 u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z263,Z4286,(R (R (R Z7512 u82 82) u89 89) u98 98),Z263⟩,⟨(R (R Z1278 u17 17) u57 57),Z5020,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨Z3393,(R Z7103 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R (R Z7593 u83 83) u98 98),(R u65 Z434 65)⟩,⟨(R u21 Z1474 21),Z5216,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u113 Z2514 113),(R Z6541 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R Z7208 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z632,Z4688,(R Z7734 u98 98),Z632⟩,⟨(R u96 Z1645 96),Z5383,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R Z6802 u82 82),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,⟨Z3854,(R Z7316 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R (R Z7439 u77 77) u89 89),(R u1 Z43 1)⟩,⟨(R u21 Z1103 21),Z4924,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u111 Z2017 111),Z5597,(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7026 u116 116),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R Z295 u66 66),Z4330,(R (R Z7529 u82 82) u98 98),(R Z295 u66 66)⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨(R u48 Z2248 48),(R Z6113 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,(R Z7135 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z489,Z4514,(R Z7616 u83 83),Z489⟩,⟨(R u32 Z1522 32),Z5257,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u50 Z2644 50),(R Z6725 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3649,(R Z7239 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z714,Z4740,(R Z7751 u98 98),Z714⟩,⟨(R u50 Z1731 50),Z5421,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2985,(R (R Z6833 u89 89) u116 116),Z2985,Z2985⟩,⟨Z3876,(R Z7344 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z158,Z4204,(R (R Z7455 u77 77) u116 116),Z158⟩,⟨Z1173,Z4952,Z1173,Z1173⟩,⟨(R u48 Z2048 48),Z5662,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3255,(R Z7062 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z330,Z4378,(R (R Z7546 u82 82) u116 116),Z330⟩,⟨Z1380,Z5114,Z1380,Z1380⟩,⟨(R u111 Z2332 111),(R Z6253 u98 98),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3465,(R Z7159 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z529,Z4568,(R (R Z7694 u89 89) u98 98),Z529⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2780,(R Z6754 u98 98),Z2780,Z2780⟩,⟨Z3699,Z7258,Z3699,Z3699⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4785,Z7772,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,Z5453,Z1819,Z1819⟩,⟨Z3031,Z6862,Z3031,Z3031⟩,⟨Z3986,Z7362,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4246,(R Z7483 u77 77),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1218 32),Z4978,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,Z5754,Z2146,Z2146⟩,⟨Z3328,(R (R Z7084 u82 82) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z385,Z4428,(R Z7564 u82 82),Z385⟩,⟨(R u32 Z1424 32),Z5192,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6369 u82 82),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3524,Z7181,Z3524,Z3524⟩⟩,⟨⟨(R Z564 u67 67),Z4630,(R (R Z7712 u89 89) u116 116),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),Z5345,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2822,Z6776,Z2822,Z2822⟩,⟨Z3761,(R (R Z7297 u77 77) u98 98),Z3761,Z3761⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4817,Z7799,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5491,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z6935 u77 77) u89 89),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,⟨Z4054,Z7390,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4102,(R (R Z7415 u77 77) u83 83),(R u65 Z29 65)⟩,⟨(R u21 Z1045 21),Z4904,(R Z7833 u116 116),(R u21 Z1045 21)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5565,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3157 u117 117),(R (R Z6986 u89 89) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z269,Z4294,(R (R (R Z7516 u82 82) u89 89) u116 116),Z269⟩,⟨Z1309,Z5041,Z1309,Z1309⟩,⟨(R u111 Z2227 111),(R Z5991 u98 98),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3399,(R Z7119 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z459,Z4478,(R Z7598 u83 83),Z459⟩,⟨(R u21 Z1484 21),Z5226,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6555 u98 98),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3613,(R Z7212 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z638,Z4708,(R Z7738 u98 98),Z638⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5390,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2930 113),(R (R Z6807 u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3861,(R (R Z7321 u83 83) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4166,(R (R Z7443 u77 77) u89 89),(R u1 Z90 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4931,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u111 Z2021 111),Z5608,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z3232 u47 47),(R Z7042 u89 89),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z300,Z4338,(R (R Z7533 u82 82) u116 116),Z300⟩,⟨(R (R Z1355 u82 82) u89 89),Z5071,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6131 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3446,Z7143,Z3446,Z3446⟩⟩,⟨⟨Z501,Z4530,(R (R Z7622 u83 83) u116 116),Z501⟩,⟨(R u32 Z1532 32),Z5266,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2648,(R Z6735 u83 83),Z2648,Z2648⟩,⟨Z3658,(R Z7243 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4744,(R (R Z7755 u98 98) u116 116),(R (R Z723 u80 80) u110 110)⟩,⟨Z1770,Z5431,Z1770,Z1770⟩,⟨(R Z2996 u114 114),(R Z6838 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3880,(R Z7348 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,Z4214,(R Z7465 u77 77),Z164⟩,⟨(R (R Z1196 u83 83) u85 85),Z4957,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5671,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7068 u77 77) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z346,Z4390,(R Z7551 u82 82),Z346⟩,⟨Z1405,Z5120,Z1405,Z1405⟩,⟨(R (R Z2346 u77 77) u110 110),Z6287,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3500,Z7163,Z3500,Z3500⟩⟩,⟨⟨Z535,Z4582,(R Z7698 u89 89),Z535⟩,⟨(R u32 Z1575 32),Z5320,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6761,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3706,(R Z7266 u116 116),Z3706,Z3706⟩⟩,⟨⟨Z897,Z4791,Z7780,Z897⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨Z3035,(R Z6872 u116 116),Z3035,Z3035⟩,⟨Z4002,(R Z7371 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4258,(R Z7488 u77 77),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z4984,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2162,Z5773,Z2162,Z2162⟩,⟨Z3337,(R Z7088 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4436,(R (R Z7579 u83 83) u89 89),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1432 32),Z5196,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z6409 u83 83) u98 98),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3530,(R (R Z7188 u77 77) u82 82),Z3530,Z3530⟩⟩,⟨⟨Z590,Z4646,(R Z7716 u89 89),Z590⟩,⟨(R u96 Z1607 96),Z5354,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2835 u117 117),(R (R Z6780 u77 77) u83 83),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3820,(R (R Z7301 u77 77) u116 116),Z3820,Z3820⟩⟩,⟨⟨Z989,Z4828,(R Z7805 u116 116),Z989⟩,⟨(R Z1918 u117 117),Z5506,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3105,(R (R Z6948 u82 82) u89 89),Z3105,Z3105⟩,⟨Z4062,Z7394,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4122,(R (R Z7420 u77 77) u83 83),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4910,(R Z7840 u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1989,Z5575,Z1989,Z1989⟩,⟨Z3181,(R Z6993 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z281,Z4306,(R (R Z7521 u82 82) u89 89),Z281⟩,⟨Z1314,Z5057,Z1314,Z1314⟩,⟨Z2231,Z6033,Z2231,Z2231⟩,⟨Z3424,(R Z7124 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z475,Z4490,(R Z7605 u83 83),Z475⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5236,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6605 u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3617,(R (R Z7217 u83 83) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z644,Z4730,(R (R Z7742 u98 98) u116 116),Z644⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨Z2958,(R (R Z6812 u83 83) u116 116),Z2958,Z2958⟩,⟨Z3868,(R Z7325 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4186,(R (R (R Z7447 u77 77) u98 98) u116 116),(R u1 Z100 1)⟩,⟨Z1148,Z4939,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z5616,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3236 u47 47),Z7050,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z317,Z4350,(R Z7537 u82 82),Z317⟩,⟨Z1362,Z5088,Z1362,Z1362⟩,⟨Z2300,Z6153,Z2300,Z2300⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩,⟨⟨(R Z509 u66 66),Z4542,(R Z7628 u83 83),(R Z509 u66 66)⟩,⟨(R u96 Z1546 96),Z5291,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2748,(R Z6742 u116 116),Z2748,Z2748⟩,⟨Z3666,(R Z7248 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R Z748 u47 47),Z4768,(R Z7761 u98 98),(R Z748 u47 47)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5436,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z3006,(R (R Z6842 u98 98) u116 116),Z3006,Z3006⟩,⟨Z3884,(R Z7353 u98 98),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4226,(R Z7471 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨Z1201,Z4967,Z1201,Z1201⟩,⟨Z2130,Z5685,Z2130,Z2130⟩,⟨Z3319,(R Z7073 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R Z351 u67 67),Z4404,(R (R Z7555 u82 82) u116 116),(R Z351 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5136,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R Z6313 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3506,Z7172,Z3506,Z3506⟩⟩,⟨⟨Z541,Z4594,(R Z7702 u89 89),Z541⟩,⟨(R u32 Z1579 32),Z5330,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2797,(R Z6765 u82 82),Z2797,Z2797⟩,⟨Z3719,Z7275,Z3719,Z3719⟩⟩,⟨⟨(R u50 Z901 50),Z4801,(R Z7784 u116 116),(R u50 Z901 50)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5472,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z3049,Z6897,Z3049,Z3049⟩,⟨Z4014,Z7376,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4268,(R (R Z7493 u82 82) u83 83),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z4993,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5826,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3373,(R Z7093 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z414 1),Z4446,(R (R Z7583 u83 83) u89 89),(R u1 Z414 1)⟩,⟨(R u96 Z1446 96),Z5206,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z6425 u83 83) u116 116),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3555,(R Z7194 u77 77),Z3555,Z3555⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4656,(R (R Z7720 u89 89) u116 116),(R (R Z614 u80 80) u108 108)⟩,⟨(R u32 Z1636 32),Z5362,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2841,(R (R Z6793 u82 82) u83 83),Z2841,Z2841⟩,⟨Z3825,(R Z7306 u77 77),Z3825,Z3825⟩⟩,⟨⟨Z993,Z4840,Z7813,Z993⟩,⟨Z1924,Z5520,Z1924,Z1924⟩,⟨Z3121,(R (R Z6953 u82 82) u116 116),Z3121,Z3121⟩,⟨Z4070,(R (R (R Z7400 u77 77) u82 82) u89 89),Z4070,Z4070⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4080,(R (R (R Z7405 u77 77) u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z1014,Z4861,(R Z7819 u116 116),Z1014⟩,⟨Z1934,Z5542,Z1934,Z1934⟩,⟨Z3135,(R Z6958 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z250,Z4278,(R (R Z7498 u82 82) u83 83),Z250⟩,⟨Z1255,Z5013,Z1255,Z1255⟩,⟨Z2203,Z5849,Z2203,Z2203⟩,⟨Z3388,(R Z7099 u83 83),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z423 1),Z4458,(R (R Z7589 u83 83) u98 98),(R u1 Z423 1)⟩,⟨(R u96 Z1457 96),Z5213,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z6505 u89 89),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3564,(R (R Z7205 u82 82) u98 98),Z3564,Z3564⟩⟩,⟨⟨Z628,Z4678,(R Z7730 u89 89),Z628⟩,⟨(R u32 Z1642 32),Z5376,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R Z6799 u82 82),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,⟨Z3831,(R Z7312 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R (R Z7436 u77 77) u89 89),(R u1 Z40 1)⟩,⟨(R u21 Z1100 21),Z4921,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u111 Z2014 111),Z5589,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3202,(R Z7000 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z289,Z4322,(R (R Z7526 u82 82) u98 98),Z289⟩,⟨Z1325,Z5063,Z1325,Z1325⟩,⟨(R Z2239 u108 108),(R Z6063 u98 98),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3432,(R (R Z7131 u98 98) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z484,Z4502,(R (R Z7612 u83 83) u116 116),Z484⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨(R u113 Z2612 113),Z6714,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,(R Z7224 u83 83),Z3641,Z3641⟩⟩,⟨⟨Z688,Z4737,(R (R Z7748 u98 98) u116 116),Z688⟩,⟨(R u50 Z1728 50),Z5417,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u50 Z2966 50),(R Z6830 u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z3873,(R Z7330 u83 83),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,Z4198,(R (R Z7452 u77 77) u98 98),Z141⟩,⟨(R u21 Z1161 21),Z4946,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2044 48),Z5637,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3252,(R Z7058 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z326,Z4368,(R Z7543 u82 82),Z326⟩,⟨Z1374,Z5102,Z1374,Z1374⟩,⟨Z2315,Z6221,Z2315,Z2315⟩,⟨Z3462,Z7156,Z3462,Z3462⟩⟩,⟨⟨Z522,Z4562,(R (R Z7690 u89 89) u98 98),Z522⟩,⟨(R u96 Z1557 96),Z5302,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2774,(R Z6750 u82 82),Z2774,Z2774⟩,⟨Z3677,(R Z7254 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4775,(R Z7768 u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u67 67),Z5445,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z3028,(R Z6850 u116 116),Z3028,Z3028⟩,⟨Z3978,(R Z7359 u98 98),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z194,Z4236,(R (R Z7476 u77 77) u116 116),Z194⟩,⟨(R u32 Z1212 32),Z4972,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2138,Z5704,Z2138,Z2138⟩,⟨Z3325,(R Z7080 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z378,Z4422,(R Z7561 u82 82),Z378⟩,⟨(R u32 Z1418 32),Z5172,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2363 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3519,(R Z7178 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z559 u67 67),Z4618,(R Z7708 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),Z5340,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2818,Z6771,Z2818,Z2818⟩,⟨Z3758,(R (R Z7293 u77 77) u82 82),Z3758,Z3758⟩⟩,⟨⟨Z942,Z4813,Z7795,Z942⟩,⟨Z1871,Z5477,Z1871,Z1871⟩,⟨Z3077,(R Z6926 u116 116),Z3077,Z3077⟩,⟨Z4046,(R Z7385 u116 116),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4090,(R (R Z7410 u77 77) u82 82),(R u1 Z12 1)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4867,Z7828,(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1960,Z5552,Z1960,Z1960⟩,⟨(R Z3153 u117 117),(R (R Z6965 u83 83) u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z266,Z4288,(R (R Z7513 u82 82) u89 89),Z266⟩,⟨(R (R Z1279 u17 17) u57 57),Z5032,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2212 u47 47),(R Z5973 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3394,(R Z7104 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R (R Z7594 u83 83) u98 98),(R u65 Z441 65)⟩,⟨(R u21 Z1477 21),Z5222,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u113 Z2518 113),(R (R Z6545 u98 98) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R (R Z7209 u82 82) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z633,Z4690,(R (R Z7735 u98 98) u116 116),Z633⟩,⟨(R u96 Z1648 96),Z5384,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2921 113),(R Z6803 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3855,(R Z7317 u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R (R Z7440 u77 77) u89 89),(R u1 Z44 1)⟩,⟨(R u21 Z1105 21),Z4926,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u111 Z2018 111),Z5599,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3211,Z7027,Z3211,Z3211⟩⟩,⟨⟨(R Z296 u66 66),Z4332,(R (R Z7530 u82 82) u98 98),(R Z296 u66 66)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u48 Z2249 48),(R Z6115 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,(R Z7136 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z491,Z4516,(R Z7617 u83 83),Z491⟩,⟨(R u32 Z1523 32),Z5258,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2645,Z6732,Z2645,Z2645⟩,⟨Z3651,(R Z7240 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z4741,(R Z7752 u98 98),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u50 Z1732 50),Z5422,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2988,(R Z6835 u89 89),Z2988,Z2988⟩,⟨Z3877,(R Z7345 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z159,Z4206,(R Z7459 u77 77),Z159⟩,⟨Z1184,Z4953,Z1184,Z1184⟩,⟨(R u48 Z2050 48),Z5663,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u111 Z3256 111),Z7064,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z334,Z4382,(R Z7548 u82 82),Z334⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨(R u111 Z2333 111),Z6257,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3467,(R Z7160 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z530,Z4570,(R (R Z7695 u89 89) u98 98),Z530⟩,⟨(R u96 Z1561 96),Z5315,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6755,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3701,(R Z7259 u116 116),Z3701,Z3701⟩⟩,⟨⟨Z894,Z4786,Z7774,Z894⟩,⟨Z1821,Z5455,Z1821,Z1821⟩,⟨Z3032,(R Z6863 u116 116),Z3032,Z3032⟩,⟨Z3990,(R Z7364 u116 116),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4250,(R Z7484 u77 77),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z4979,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2153,Z5760,Z2153,Z2153⟩,⟨Z3331,(R (R Z7085 u82 82) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z391,Z4430,(R Z7565 u82 82),Z391⟩,⟨(R u32 Z1425 32),Z5193,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z6377 u82 82) u116 116),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3525,(R Z7182 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z565,Z4634,(R Z7713 u89 89),Z565⟩,⟨(R u96 Z1604 96),Z5346,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2823,Z6777,Z2823,Z2823⟩,⟨Z3762,(R Z7298 u77 77),Z3762,Z3762⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4819,Z7800,(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5492,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6936 u77 77) u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z4056,Z7391,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4106,(R (R Z7416 u77 77) u83 83),(R u65 Z30 65)⟩,⟨(R u21 Z1050 21),Z4905,(R Z7837 u116 116),(R u21 Z1050 21)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5566,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨Z3158,(R Z6990 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z275,Z4296,(R (R Z7518 u82 82) u89 89),Z275⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨(R u111 Z2228 111),Z5997,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3412,(R Z7120 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z469,Z4482,(R (R Z7599 u83 83) u116 116),Z469⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6557 u98 98),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3614,(R Z7213 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z639,Z4710,(R Z7739 u98 98),Z639⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5395,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2933 113),(R (R Z6808 u83 83) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3862,(R (R Z7322 u83 83) u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4170,(R (R Z7444 u77 77) u98 98),(R u1 Z91 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4933,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2022,Z5609,Z2022,Z2022⟩,⟨Z3233,(R Z7043 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z308,Z4342,(R Z7534 u82 82),Z308⟩,⟨(R (R Z1357 u82 82) u89 89),Z5072,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2260 48),Z6133,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3447,Z7145,Z3447,Z3447⟩⟩,⟨⟨Z504,Z4534,(R Z7623 u83 83),Z504⟩,⟨(R u32 Z1533 32),Z5267,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2734,(R Z6737 u89 89),Z2734,Z2734⟩,⟨Z3660,(R Z7244 u89 89),Z3660,Z3660⟩⟩,⟨⟨Z724,Z4751,(R (R Z7756 u98 98) u116 116),Z724⟩,⟨Z1772,Z5432,Z1772,Z1772⟩,⟨(R Z2997 u114 114),(R Z6839 u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3881,(R Z7349 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z184,Z4216,(R Z7466 u77 77),Z184⟩,⟨(R (R Z1197 u83 83) u85 85),Z4959,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5673,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7069 u77 77) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z347 u67 67),Z4394,(R (R Z7552 u82 82) u116 116),(R Z347 u67 67)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5122,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),(R (R Z6293 u77 77) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩,⟨⟨Z536,Z4586,(R (R Z7699 u89 89) u116 116),Z536⟩,⟨(R u32 Z1576 32),Z5321,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2787,Z6762,Z2787,Z2787⟩,⟨Z3708,Z7268,Z3708,Z3708⟩⟩,⟨⟨(R u50 Z898 50),Z4792,Z7781,(R u50 Z898 50)⟩,⟨Z1840,Z5465,Z1840,Z1840⟩,⟨Z3044,(R Z6873 u116 116),Z3044,Z3044⟩,⟨Z4006,Z7373,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4262,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1235 96),Z4985,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2172,Z5778,Z2172,Z2172⟩,⟨Z3339,(R (R Z7089 u82 82) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z406,Z4438,(R (R Z7580 u83 83) u89 89),Z406⟩,⟨(R u96 Z1440 96),Z5197,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z6411 u83 83) u98 98),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3531,(R (R Z7191 u77 77) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z591,Z4650,(R Z7717 u89 89),Z591⟩,⟨(R u32 Z1629 32),Z5356,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2836 u117 117),(R (R Z6782 u77 77) u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3821,(R Z7303 u77 77),Z3821,Z3821⟩⟩,⟨⟨Z990,Z4829,(R Z7806 u116 116),Z990⟩,⟨(R Z1920 u117 117),Z5511,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3108,(R (R Z6949 u82 82) u98 98),Z3108,Z3108⟩,⟨Z4064,Z7395,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R (R Z7421 u77 77) u83 83),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4912,(R Z7842 u116 116),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1990,Z5576,Z1990,Z1990⟩,⟨Z3182,(R Z6994 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z282,Z4310,(R (R Z7522 u82 82) u98 98),Z282⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨(R u111 Z2232 111),Z6037,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3425,(R Z7126 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z477,Z4492,(R (R Z7606 u83 83) u116 116),Z477⟩,⟨(R (R Z1514 u85 85) u89 89),Z5238,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6629 u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3618,(R Z7219 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z671,Z4733,(R Z7744 u98 98),Z671⟩,⟨(R u50 Z1724 50),Z5402,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2959,(R Z6814 u83 83),Z2959,Z2959⟩,⟨Z3869,(R (R Z7326 u83 83) u116 116),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4190,(R (R Z7448 u77 77) u98 98),(R u1 Z101 1)⟩,⟨(R u21 Z1149 21),Z4940,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2035 48),Z5618,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3248,(R Z7053 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z320,Z4352,(R Z7538 u82 82),Z320⟩,⟨Z1363,Z5089,Z1363,Z1363⟩,⟨Z2302,(R Z6183 u83 83),Z2302,Z2302⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩,⟨⟨(R Z510 u66 66),Z4546,(R Z7629 u83 83),(R Z510 u66 66)⟩,⟨(R u96 Z1547 96),Z5292,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2749,Z6744,Z2749,Z2749⟩,⟨Z3668,(R Z7249 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R Z749 u47 47),Z4769,(R Z7763 u98 98),(R Z749 u47 47)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5440,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z3009,(R Z6843 u98 98),Z3009,Z3009⟩,⟨Z3885,(R Z7354 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4228,(R Z7472 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z4968,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2133,Z5686,Z2133,Z2133⟩,⟨Z3320,(R Z7074 u77 77),Z3320,Z3320⟩⟩,⟨⟨(R Z352 u67 67),Z4406,(R (R Z7556 u82 82) u116 116),(R Z352 u67 67)⟩,⟨(R Z1411 u83 83),Z5137,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2359 48),(R Z6317 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3510,(R Z7173 u77 77),Z3510,Z3510⟩⟩,⟨⟨Z544,Z4598,(R Z7703 u89 89),Z544⟩,⟨(R u32 Z1580 32),Z5331,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2807,(R Z6766 u83 83),Z2807,Z2807⟩,⟨Z3722,(R Z7279 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u50 Z902 50),Z4803,(R Z7785 u116 116),(R u50 Z902 50)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5473,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z3051,(R Z6903 u82 82),Z3051,Z3051⟩,⟨Z4016,(R Z7377 u116 116),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4270,(R (R Z7494 u82 82) u83 83),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z4994,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u98 98) u110 110),Z5827,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3376,(R Z7094 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z415 1),Z4448,(R (R Z7584 u83 83) u89 89),(R u1 Z415 1)⟩,⟨(R u96 Z1450 96),Z5208,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2463 48),(R Z6433 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3557,(R Z7195 u77 77),Z3557,Z3557⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4658,(R (R Z7721 u89 89) u116 116),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1637 32),Z5372,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2864,(R (R Z6795 u82 82) u89 89),Z2864,Z2864⟩,⟨Z3826,(R (R Z7307 u82 82) u83 83),Z3826,Z3826⟩⟩,⟨⟨Z999,Z4842,Z7814,Z999⟩,⟨Z1925,Z5522,Z1925,Z1925⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6954 u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4072,(R (R (R Z7401 u77 77) u82 82) u98 98),Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R (R Z7407 u77 77) u82 82),(R u1 Z5 1)⟩,⟨Z1015,Z4862,(R Z7820 u116 116),Z1015⟩,⟨Z1937,Z5543,Z1937,Z1937⟩,⟨Z3141,(R (R Z6960 u83 83) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z261,Z4280,(R (R Z7499 u82 82) u83 83),Z261⟩,⟨Z1257,Z5014,Z1257,Z1257⟩,⟨Z2204,Z5852,Z2204,Z2204⟩,⟨Z3390,(R Z7100 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z424 1),Z4462,(R (R Z7590 u83 83) u98 98),(R u1 Z424 1)⟩,⟨(R u96 Z1458 96),Z5214,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2512 113),(R Z6525 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R Z7206 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z630,Z4682,(R Z7732 u89 89),Z630⟩,⟨(R u96 Z1643 96),Z5381,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z6800 u82 82) u116 116),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,⟨Z3832,(R Z7313 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R (R Z7437 u77 77) u89 89),(R u1 Z41 1)⟩,⟨(R u21 Z1101 21),Z4922,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2015,Z5591,Z2015,Z2015⟩,⟨(R (R Z3207 u110 110) u128 128),Z7001,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z293,Z4326,(R (R Z7527 u82 82) u98 98),Z293⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨(R u48 Z2243 48),Z6105,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,(R Z7133 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z486,Z4506,(R Z7614 u83 83),Z486⟩,⟨(R u32 Z1520 32),Z5251,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2613 113),(R Z6717 u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,(R Z7225 u83 83),Z3644,Z3644⟩⟩,⟨⟨Z694,Z4738,(R Z7749 u98 98),Z694⟩,⟨(R u50 Z1729 50),Z5418,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2973,(R Z6831 u89 89),Z2973,Z2973⟩,⟨Z3874,(R Z7331 u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z154,Z4200,(R Z7453 u77 77),Z154⟩,⟨(R u21 Z1164 21),Z4950,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2045 48),Z5646,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u111 Z3253 111),Z7059,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z328,Z4370,(R Z7544 u82 82),Z328⟩,⟨Z1375,Z5108,Z1375,Z1375⟩,⟨(R Z2318 u47 47),Z6227,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3463,Z7157,Z3463,Z3463⟩⟩,⟨⟨Z524,Z4564,(R (R (R Z7691 u89 89) u98 98) u116 116),Z524⟩,⟨(R u96 Z1558 96),Z5308,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2775,(R Z6751 u83 83),Z2775,Z2775⟩,⟨Z3683,(R Z7255 u98 98),Z3683,Z3683⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4777,Z7769,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u67 67),Z5447,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z3029,Z6856,Z3029,Z3029⟩,⟨Z3982,(R Z7360 u98 98),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4238,(R (R Z7478 u77 77) u116 116),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z4973,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,Z5724,Z2144,Z2144⟩,⟨Z3326,(R Z7081 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z379,Z4424,(R Z7562 u82 82),Z379⟩,⟨(R u32 Z1419 32),Z5173,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2364 48),(R (R Z6361 u82 82) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3521,Z7179,Z3521,Z3521⟩⟩,⟨⟨(R Z560 u67 67),Z4622,(R Z7710 u89 89),(R Z560 u67 67)⟩,⟨(R u96 Z1601 96),Z5342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2819,Z6772,Z2819,Z2819⟩,⟨Z3759,(R (R Z7294 u77 77) u83 83),Z3759,Z3759⟩⟩,⟨⟨Z944,Z4814,Z7796,Z944⟩,⟨Z1873,Z5480,Z1873,Z1873⟩,⟨Z3082,Z6930,Z3082,Z3082⟩,⟨Z4050,(R Z7386 u116 116),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4094,(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4876,Z7831,(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z5558,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R Z3155 u117 117),(R Z6967 u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z267,Z4290,(R (R Z7514 u82 82) u89 89),Z267⟩,⟨(R (R Z1280 u17 17) u57 57),Z5034,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2214 u47 47),(R Z5975 u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3395,(R Z7106 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z447 65),Z4474,(R (R Z7595 u83 83) u98 98),(R u65 Z447 65)⟩,⟨(R u21 Z1480 21),Z5224,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u113 Z2519 113),(R (R Z6547 u98 98) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,(R Z7210 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z634,Z4702,(R Z7736 u98 98),Z634⟩,⟨(R u96 Z1649 96),Z5385,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2924 113),(R Z6804 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3856,(R Z7318 u82 82),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4158,(R (R Z7441 u77 77) u89 89),(R u1 Z45 1)⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨Z2019,Z5601,Z2019,Z2019⟩,⟨Z3222,Z7037,Z3222,Z3222⟩⟩,⟨⟨(R Z298 u66 66),Z4334,(R Z7531 u82 82),(R Z298 u66 66)⟩,⟨Z1333,Z5069,Z1333,Z1333⟩,⟨(R u48 Z2253 48),(R Z6125 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3439,Z7138,Z3439,Z3439⟩⟩,⟨⟨Z497,Z4522,(R (R Z7619 u83 83) u116 116),Z497⟩,⟨(R u32 Z1530 32),Z5259,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2646,(R Z6733 u77 77),Z2646,Z2646⟩,⟨Z3654,(R Z7241 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z4742,(R Z7753 u98 98),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨(R Z1734 u33 33),Z5424,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2993 u114 114),(R Z6836 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3878,(R Z7346 u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z160,Z4210,(R Z7460 u77 77),Z160⟩,⟨Z1194,Z4954,Z1194,Z1194⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R Z3259 u128 128),Z7066,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z336,Z4384,(R Z7549 u82 82),Z336⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨(R u111 Z2335 111),Z6261,(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3488,(R Z7161 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z531,Z4574,(R (R Z7696 u89 89) u98 98),Z531⟩,⟨Z1572,Z5317,Z1572,Z1572⟩,⟨(R (R Z2782 u114 114) u117 117),Z6757,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3703,Z7262,Z3703,Z3703⟩⟩,⟨⟨Z895,Z4789,Z7775,Z895⟩,⟨Z1822,Z5457,Z1822,Z1822⟩,⟨Z3033,(R Z6870 u116 116),Z3033,Z3033⟩,⟨Z3994,Z7368,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4254,(R Z7485 u77 77),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4981,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,Z5767,Z2156,Z2156⟩,⟨Z3333,(R Z7086 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4432,(R Z7566 u82 82),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1426 32),Z5194,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z6393 u82 82),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3527,Z7184,Z3527,Z3527⟩⟩,⟨⟨Z586,Z4638,(R Z7714 u89 89),Z586⟩,⟨(R u96 Z1605 96),Z5351,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2833,Z6778,Z2833,Z2833⟩,⟨Z3763,(R Z7299 u77 77),Z3763,Z3763⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4825,Z7801,(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5493,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6945 u77 77),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨Z4058,Z7392,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R (R (R Z7417 u77 77) u83 83) u116 116),(R u65 Z31 65)⟩,⟨(R u21 Z1056 21),Z4906,(R Z7838 u116 116),(R u21 Z1056 21)⟩,⟨Z1977,Z5570,Z1977,Z1977⟩,⟨Z3179,(R Z6991 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z276,Z4298,(R (R Z7519 u82 82) u89 89),Z276⟩,⟨Z1312,Z5053,Z1312,Z1312⟩,⟨Z2229,(R Z6005 u116 116),Z2229,Z2229⟩,⟨Z3417,(R Z7121 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z471,Z4484,(R Z7601 u83 83),Z471⟩,⟨(R u21 Z1486 21),Z5234,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z6561 u98 98),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,⟨Z3615,(R Z7214 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z640,Z4718,(R Z7740 u98 98),Z640⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5396,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2936 113),(R Z6809 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3863,(R Z7323 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4174,(R (R Z7445 u77 77) u98 98),(R u1 Z92 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4935,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u111 Z2023 111),Z5610,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z3234 u47 47),(R Z7047 u116 116),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z309,Z4344,(R Z7535 u82 82),Z309⟩,⟨(R (R Z1358 u82 82) u89 89),Z5075,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2261 48),Z6137,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3449,(R Z7146 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z506 u66 66),Z4536,(R Z7625 u83 83),(R Z506 u66 66)⟩,⟨(R u32 Z1534 32),Z5271,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u50 Z2746 50),(R Z6738 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3663,(R Z7246 u89 89),Z3663,Z3663⟩⟩,⟨⟨Z735,Z4762,(R (R Z7757 u98 98) u116 116),Z735⟩,⟨Z1774,Z5434,Z1774,Z1774⟩,⟨Z2999,(R Z6840 u98 98),Z2999,Z2999⟩,⟨Z3882,(R Z7350 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z185,Z4218,(R Z7467 u77 77),Z185⟩,⟨(R Z1198 u85 85),Z4965,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5679,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7071 u77 77) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z348 u67 67),Z4398,(R (R Z7553 u82 82) u116 116),(R Z348 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5126,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2350 48),(R (R Z6309 u77 77) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3503,Z7168,Z3503,Z3503⟩⟩,⟨⟨Z537,Z4588,(R Z7700 u89 89),Z537⟩,⟨(R u32 Z1577 32),Z5326,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2795,Z6763,Z2795,Z2795⟩,⟨Z3710,Z7270,Z3710,Z3710⟩⟩,⟨⟨(R u50 Z899 50),Z4798,(R Z7782 u116 116),(R u50 Z899 50)⟩,⟨Z1843,Z5466,Z1843,Z1843⟩,⟨Z3046,(R Z6887 u82 82),Z3046,Z3046⟩,⟨Z4010,Z7374,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4264,(R (R (R Z7491 u82 82) u83 83) u98 98),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z4990,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),Z5797,(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,⟨Z3352,(R Z7091 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z408 1),Z4442,(R (R Z7581 u83 83) u89 89),(R u1 Z408 1)⟩,⟨(R u96 Z1444 96),Z5201,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6413 u83 83),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3533,(R (R Z7192 u77 77) u98 98),Z3533,Z3533⟩⟩,⟨⟨Z593,Z4652,(R (R Z7718 u89 89) u116 116),Z593⟩,⟨(R u32 Z1630 32),Z5357,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2839 u117 117),(R (R Z6783 u77 77) u98 98),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3823,(R Z7304 u77 77),Z3823,Z3823⟩⟩,⟨⟨Z991,Z4837,Z7810,Z991⟩,⟨(R Z1922 u117 117),Z5512,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3109,(R Z6950 u82 82),Z3109,Z3109⟩,⟨Z4066,Z7397,Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4126,(R (R Z7422 u77 77) u83 83),(R u1 Z37 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4913,Z7851,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1993,Z5583,Z1993,Z1993⟩,⟨Z3184,(R (R Z6995 u98 98) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z283,Z4312,(R (R Z7523 u82 82) u98 98),Z283⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨(R u111 Z2233 111),(R Z6041 u77 77),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3427,(R Z7128 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z478,Z4494,(R Z7608 u83 83),Z478⟩,⟨(R (R Z1516 u77 77) u85 85),Z5241,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6631 u116 116),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3619,(R Z7220 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z676,Z4734,(R Z7745 u98 98),Z676⟩,⟨Z1725,Z5406,Z1725,Z1725⟩,⟨Z2962,(R Z6815 u83 83),Z2962,Z2962⟩,⟨Z3870,(R Z7327 u83 83),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4192,(R (R Z7449 u77 77) u98 98),(R u1 Z102 1)⟩,⟨(R u21 Z1151 21),Z4942,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2038 48),Z5620,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u111 Z3249 111),(R Z7054 u82 82),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨Z321,Z4354,(R Z7539 u82 82),Z321⟩,⟨Z1369,Z5093,Z1369,Z1369⟩,⟨Z2312,(R Z6193 u98 98),Z2312,Z2312⟩,⟨Z3455,(R Z7152 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z512,Z4550,(R Z7630 u83 83),Z512⟩,⟨(R u96 Z1548 96),Z5294,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2750,Z6747,Z2750,Z2750⟩,⟨Z3670,(R Z7250 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u111 Z768 111),Z4770,(R Z7764 u98 98),(R u111 Z768 111)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5441,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z3018,(R Z6844 u98 98),Z3018,Z3018⟩,⟨Z3886,(R Z7355 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4230,(R Z7473 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4969,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2134,Z5687,Z2134,Z2134⟩,⟨Z3321,(R Z7075 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z353,Z4410,(R Z7557 u82 82),Z353⟩,⟨(R (R Z1412 u83 83) u89 89),Z5158,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3512,(R Z7174 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z545,Z4600,(R Z7704 u89 89),Z545⟩,⟨(R u32 Z1581 32),Z5333,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6768 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3735,(R Z7280 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u50 Z903 50),Z4804,Z7791,(R u50 Z903 50)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5474,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z3052,(R Z6907 u98 98),Z3052,Z3052⟩,⟨Z4018,Z7381,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4272,(R (R (R Z7495 u82 82) u83 83) u116 116),(R u65 Z233 65)⟩,⟨(R u96 Z1244 96),Z4996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u110 110),Z5837,(R (R (R Z2188 u98 98) u108 108) u110 110),(R (R (R Z2188 u98 98) u108 108) u110 110)⟩,⟨Z3384,(R (R Z7096 u83 83) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z417 1),Z4450,(R (R Z7585 u83 83) u89 89),(R u1 Z417 1)⟩,⟨(R u96 Z1451 96),Z5209,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2464 48),(R Z6441 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3559,(R Z7199 u77 77),Z3559,Z3559⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4670,(R (R Z7722 u89 89) u116 116),(R (R Z617 u80 80) u108 108)⟩,⟨(R u32 Z1638 32),Z5373,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2865,(R (R Z6796 u82 82) u98 98),Z2865,Z2865⟩,⟨Z3828,(R (R Z7309 u82 82) u89 89),Z3828,Z3828⟩⟩,⟨⟨Z1005,Z4848,Z7815,Z1005⟩,⟨Z1929,Z5523,Z1929,Z1929⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6955 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4074,(R (R Z7402 u77 77) u82 82),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4084,(R (R Z7408 u77 77) u82 82),(R u1 Z8 1)⟩,⟨(R (R Z1036 u82 82) u83 83),Z4864,(R Z7821 u116 116),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1948,Z5544,Z1948,Z1948⟩,⟨Z3147,(R (R Z6961 u83 83) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z262,Z4282,(R (R Z7500 u82 82) u83 83),Z262⟩,⟨(R Z1275 u17 17),Z5015,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2205,Z5862,Z2205,Z2205⟩,⟨Z3392,(R (R Z7101 u83 83) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R (R (R Z7591 u83 83) u98 98) u116 116),(R u1 Z426 1)⟩,⟨Z1466,Z5215,Z1466,Z1466⟩,⟨(R u113 Z2513 113),(R Z6535 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,(R Z7207 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z631,Z4686,(R Z7733 u98 98),Z631⟩,⟨(R u96 Z1644 96),Z5382,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),(R Z6801 u82 82),(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩,⟨Z3852,(R (R Z7314 u82 82) u116 116),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R (R (R Z7438 u77 77) u89 89) u116 116),(R u1 Z42 1)⟩,⟨(R u21 Z1102 21),Z4923,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2016,Z5592,Z2016,Z2016⟩,⟨(R (R Z3208 u110 110) u128 128),Z7018,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z294 u66 66),Z4328,(R (R Z7528 u82 82) u98 98),(R Z294 u66 66)⟩,⟨Z1328,Z5065,Z1328,Z1328⟩,⟨(R u48 Z2247 48),(R Z6109 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,(R Z7134 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z488,Z4510,(R Z7615 u83 83),Z488⟩,⟨(R u32 Z1521 32),Z5253,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2615 113),(R Z6721 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,(R (R Z7238 u89 89) u98 98),Z3645,Z3645⟩⟩,⟨⟨Z697,Z4739,(R Z7750 u98 98),Z697⟩,⟨Z1730,Z5419,Z1730,Z1730⟩,⟨Z2984,(R Z6832 u89 89),Z2984,Z2984⟩,⟨Z3875,(R (R Z7343 u89 89) u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z157,Z4202,(R Z7454 u77 77),Z157⟩,⟨Z1167,Z4951,Z1167,Z1167⟩,⟨(R u48 Z2047 48),Z5658,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u111 Z3254 111),Z7060,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z329,Z4374,(R Z7545 u82 82),Z329⟩,⟨Z1376,Z5113,Z1376,Z1376⟩,⟨(R Z2319 u47 47),(R Z6237 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3464,(R Z7158 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z525,Z4566,(R (R Z7693 u89 89) u98 98),Z525⟩,⟨(R u96 Z1559 96),Z5309,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2776,(R Z6753 u89 89),Z2776,Z2776⟩,⟨Z3684,(R Z7256 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4780,(R Z7770 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨Z3030,(R Z6857 u116 116),Z3030,Z3030⟩,⟨Z3984,(R Z7361 u98 98),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4242,(R Z7482 u77 77),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z4975,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z3327,(R (R Z7082 u82 82) u83 83),Z3327,Z3327⟩⟩,⟨⟨Z380,Z4426,(R Z7563 u82 82),Z380⟩,⟨(R u32 Z1420 32),Z5177,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z6363 u82 82) u98 98),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3522,Z7180,Z3522,Z3522⟩⟩,⟨⟨(R Z562 u67 67),Z4626,(R Z7711 u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1602 96),Z5343,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2820,(R Z6773 u116 116),Z2820,Z2820⟩,⟨Z3760,(R (R Z7296 u77 77) u89 89),Z3760,Z3760⟩⟩,⟨⟨Z953,Z4816,(R Z7797 u116 116),Z953⟩,⟨Z1880,Z5487,Z1880,Z1880⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R Z6932 u77 77) u82 82),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨Z4052,(R Z7387 u116 116),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4098,(R (R (R Z7413 u77 77) u83 83) u98 98),(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z4888,Z7832,(R u21 Z1044 21)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5564,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R Z3156 u117 117),(R (R Z6982 u89 89) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z268,Z4292,(R (R Z7515 u82 82) u89 89),Z268⟩,⟨Z1307,Z5035,Z1307,Z1307⟩,⟨(R u111 Z2226 111),(R Z5977 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3397,(R (R Z7118 u89 89) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4476,(R (R Z7596 u83 83) u98 98),(R (R Z455 u77 77) u89 89)⟩,⟨(R u21 Z1483 21),Z5225,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),(R Z6553 u98 98),(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,⟨Z3591,(R Z7211 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z637,Z4706,(R Z7737 u98 98),Z637⟩,⟨(R u96 Z1652 96),Z5389,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2927 113),(R Z6805 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3860,(R Z7319 u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R (R Z7442 u77 77) u89 89),(R u1 Z89 1)⟩,⟨Z1121,Z4930,Z1121,Z1121⟩,⟨(R u111 Z2020 111),Z5603,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3226,(R Z7039 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R Z299 u66 66),Z4336,(R Z7532 u82 82),(R Z299 u66 66)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5070,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6129 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3445,Z7141,Z3445,Z3445⟩⟩,⟨⟨Z498,Z4526,(R (R Z7620 u83 83) u116 116),Z498⟩,⟨(R u32 Z1531 32),Z5265,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2647,(R Z6734 u82 82),Z2647,Z2647⟩,⟨Z3656,(R (R Z7242 u89 89) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z4743,(R (R Z7754 u98 98) u116 116),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R Z2994 u114 114),(R Z6837 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3879,(R (R Z7347 u89 89) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z161,Z4212,(R (R Z7462 u77 77) u116 116),Z161⟩,⟨(R (R Z1195 u83 83) u85 85),Z4956,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,Z5666,Z2084,Z2084⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7067,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z340,Z4386,(R Z7550 u82 82),Z340⟩,⟨Z1385,Z5119,Z1385,Z1385⟩,⟨Z2338,Z6285,Z2338,Z2338⟩,⟨Z3495,(R Z7162 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z533,Z4578,(R Z7697 u89 89),Z533⟩,⟨(R u32 Z1573 32),Z5318,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6758 u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3704,Z7265,Z3704,Z3704⟩⟩,⟨⟨(R u50 Z896 50),Z4790,(R Z7776 u116 116),(R u50 Z896 50)⟩,⟨Z1828,Z5459,Z1828,Z1828⟩,⟨Z3034,(R Z6871 u116 116),Z3034,Z3034⟩,⟨Z3998,Z7370,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4256,(R Z7487 u77 77),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z4982,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2159,Z5768,Z2159,Z2159⟩,⟨Z3335,(R Z7087 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4434,(R (R (R Z7578 u83 83) u89 89) u98 98),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1430 32),Z5195,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z6397 u82 82),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3528,Z7186,Z3528,Z3528⟩⟩,⟨⟨Z588,Z4642,(R Z7715 u89 89),Z588⟩,⟨(R u96 Z1606 96),Z5353,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2834 u117 117),(R (R Z6779 u77 77) u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3764,(R Z7300 u77 77),Z3764,Z3764⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4826,(R Z7804 u116 116),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5498,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R Z6946 u82 82) u83 83),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩,⟨Z4060,Z7393,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R (R Z7419 u77 77) u83 83),(R u65 Z32 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4907,(R Z7839 u116 116),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1984,Z5571,Z1984,Z1984⟩,⟨Z3180,(R Z6992 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z277,Z4302,(R (R Z7520 u82 82) u89 89),Z277⟩,⟨Z1313,Z5056,Z1313,Z1313⟩,⟨Z2230,Z6029,Z2230,Z2230⟩,⟨Z3418,(R (R Z7122 u89 89) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z472,Z4486,(R Z7603 u83 83),Z472⟩,⟨Z1489,Z5235,Z1489,Z1489⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6569,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3616,(R (R Z7216 u83 83) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z643,Z4726,(R Z7741 u98 98),Z643⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5397,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2946,(R Z6811 u83 83),Z2946,Z2946⟩,⟨Z3866,(R Z7324 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,(R (R Z7446 u77 77) u98 98),(R u1 Z99 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4937,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2026 u104 104),Z5611,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z3235 u47 47),Z7049,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z310,Z4346,(R Z7536 u82 82),Z310⟩,⟨Z1360,Z5087,Z1360,Z1360⟩,⟨Z2295,(R Z6145 u116 116),Z2295,Z2295⟩,⟨Z3451,Z7148,Z3451,Z3451⟩⟩,⟨⟨(R Z507 u66 66),Z4538,(R Z7627 u83 83),(R Z507 u66 66)⟩,⟨(R u32 Z1535 32),Z5277,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u50 Z2747 50),Z6741,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3665,(R Z7247 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R Z747 u47 47),Z4767,(R (R Z7758 u98 98) u116 116),(R Z747 u47 47)⟩,⟨Z1783,Z5435,Z1783,Z1783⟩,⟨Z3005,(R Z6841 u98 98),Z3005,Z3005⟩,⟨Z3883,(R Z7351 u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z186,Z4222,(R Z7470 u77 77),Z186⟩,⟨(R (R Z1200 u83 83) u85 85),Z4966,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2121,Z5680,Z2121,Z2121⟩,⟨Z3317,(R (R Z7072 u77 77) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z349 u67 67),Z4402,(R (R Z7554 u82 82) u116 116),(R Z349 u67 67)⟩,⟨(R Z1409 u89 89),Z5131,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z6311 u77 77) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3505,Z7169,Z3505,Z3505⟩⟩,⟨⟨Z538,Z4590,(R Z7701 u89 89),Z538⟩,⟨(R u32 Z1578 32),Z5328,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2796,(R Z6764 u77 77),Z2796,Z2796⟩,⟨Z3716,(R Z7272 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z900,Z4799,(R Z7783 u116 116),Z900⟩,⟨Z1844,Z5467,Z1844,Z1844⟩,⟨Z3047,(R Z6891 u98 98),Z3047,Z3047⟩,⟨Z4012,Z7375,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4266,(R (R Z7492 u82 82) u83 83),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1238 96),Z4992,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2184 u98 98) u108 108) u110 110),Z5817,(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R (R Z2184 u98 98) u108 108) u110 110)⟩,⟨Z3372,(R Z7092 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z411 1),Z4444,(R (R (R Z7582 u83 83) u89 89) u116 116),(R u1 Z411 1)⟩,⟨(R u96 Z1445 96),Z5202,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6417 u83 83),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3536,(R Z7193 u77 77),Z3536,Z3536⟩⟩,⟨⟨Z599,Z4654,(R (R Z7719 u89 89) u116 116),Z599⟩,⟨(R u32 Z1634 32),Z5361,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2840,(R (R Z6787 u77 77) u116 116),Z2840,Z2840⟩,⟨Z3824,(R Z7305 u77 77),Z3824,Z3824⟩⟩,⟨⟨Z992,Z4839,Z7812,Z992⟩,⟨(R Z1923 u117 117),Z5514,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3115,(R Z6951 u82 82),Z3115,Z3115⟩,⟨Z4068,(R (R (R Z7398 u77 77) u82 82) u83 83),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4130,(R (R (R Z7434 u77 77) u89 89) u98 98),(R u1 Z38 1)⟩,⟨Z1095,Z4916,Z1095,Z1095⟩,⟨Z1996,Z5586,Z1996,Z1996⟩,⟨Z3189,(R Z6998 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z287,Z4314,(R (R Z7524 u82 82) u98 98),Z287⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨(R u111 Z2234 111),(R Z6049 u83 83),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3428,(R Z7129 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z479,Z4496,(R Z7610 u83 83),Z479⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5242,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6641,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3620,(R (R Z7221 u83 83) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z677,Z4735,(R Z7746 u98 98),Z677⟩,⟨(R u50 Z1726 50),Z5407,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 Z2964 50),(R Z6817 u83 83),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3871,(R Z7328 u83 83),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R (R Z7450 u77 77) u98 98),(R u1 Z103 1)⟩,⟨(R u21 Z1159 21),Z4943,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2039 48),Z5624,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3250,(R Z7055 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z322,Z4358,(R (R Z7540 u82 82) u116 116),Z322⟩,⟨Z1371,Z5095,Z1371,Z1371⟩,⟨Z2313,Z6197,Z2313,Z2313⟩,⟨Z3456,Z7154,Z3456,Z3456⟩⟩,⟨⟨Z518,Z4554,(R (R Z7688 u89 89) u98 98),Z518⟩,⟨(R u96 Z1549 96),Z5296,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u50 Z2753 50),Z6748,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3672,(R (R Z7251 u98 98) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u111 Z769 111),Z4771,(R Z7765 u98 98),(R u111 Z769 111)⟩,⟨(R Z1813 u67 67),Z5442,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6846 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3974,(R (R Z7356 u98 98) u116 116),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4232,(R (R Z7474 u77 77) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z4970,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2135,Z5691,Z2135,Z2135⟩,⟨Z3323,(R Z7078 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z374,Z4414,(R Z7559 u82 82),Z374⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R u48 Z2361 48),(R (R Z6351 u82 82) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3515,(R Z7175 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z548,Z4602,(R Z7705 u89 89),Z548⟩,⟨(R u32 Z1582 32),Z5338,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6769 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3741,(R Z7281 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z904 u17 17),Z4806,Z7792,(R Z904 u17 17)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5475,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3054,(R Z6918 u82 82),Z3054,Z3054⟩,⟨Z4026,Z7382,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4274,(R (R Z7496 u82 82) u83 83),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1245 96),Z5001,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨Z3385,(R (R Z7097 u83 83) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z420 1),Z4452,(R (R Z7586 u83 83) u89 89),(R u1 Z420 1)⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2467 48),(R Z6497 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3560,(R (R Z7202 u82 82) u83 83),Z3560,Z3560⟩⟩,⟨⟨Z621,Z4674,(R Z7726 u89 89),Z621⟩,⟨(R u32 Z1639 32),Z5374,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2866,(R Z6797 u82 82),Z2866,Z2866⟩,⟨Z3829,(R (R Z7310 u82 82) u98 98),Z3829,Z3829⟩⟩,⟨⟨Z1008,Z4859,Z7816,Z1008⟩,⟨Z1930,Z5525,Z1930,Z1930⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6956 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4076,(R (R Z7403 u77 77) u82 82),Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32384 ok32384)
