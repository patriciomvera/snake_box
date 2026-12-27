import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s43142 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3162411) (lf 882795694166409252) (lf 1335435)) (node (lf 8560118009301034123400) (lf 1117009266760155220) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 8855419042361449857082) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 7231862342004387381256) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3162467) (lf 1044943972181000234) (lf 113809185431691)) (node (lf 7717953587) (lf 6420178589958019465240) (lf 7717953587) (lf 7717953587)) (node (lf 13893165199) (lf 141303619682337) (lf 13893165199) (lf 13893165199)) (node (lf 17114685615) (lf 738667308058443788) (lf 17114685615) (lf 17114685615))) (node (node (lf 1269787) (lf 927831143100301328) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 9297996769550045495326) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384967) (lf 891801247240732698) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968363702) (lf 7453223274187839537166) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1319065) (lf 981879287706239020) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 111055640870945) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 9002758790178584969242) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92369178460297) (lf 3350935) (lf 882796790993469478) (lf 92369178460297)) (node (lf 59926672416781) (lf 6346364587667236257808) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398212746) (lf 9150539933640156676168) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528037642281) (lf 909801896485928968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 3441009) (lf 1044942872669356082) (lf 44531361898509)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 738667307118895116) (lf 16174948559) (lf 16174948559)) (node (lf 16175145169) (lf 882782497342308364) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073885339) (lf 734173611149213724) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 8043555127638289121320) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 90162772344865) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 891790796242894862) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526040113757855906) (lf 927840490224205876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468220762757857351) (lf 8043591159733843034158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 141300532609094) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 1107970178647736346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217805837) (lf 3227975) (lf 8560172046994641551398) (lf 42334217805837)) (node (lf 34637770711055) (lf 8043555114444149587984) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 9371927886321861476428) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 891787500258377736) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 134148204101682) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 8043618171436002656284) (lf 3825655861) (lf 3825655861)) (node (lf 16242131156) (lf 1157560353560641548) (lf 16242131156) (lf 16242131156)) (node (lf 68727597867061) (lf 8560172032700990390284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537361549) (lf 774708756708950046) (lf 10537361549) (lf 10537361549)) (node (lf 8523341855) (lf 9298140890235679752232) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 141298384584742) (lf 16711884953) (lf 16711884953)) (node (lf 8523767867) (lf 9002893891570336563214) (lf 8523767867) (lf 8523767867))) (node (node (lf 1035927981531652258) (lf 900822190994817082) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 9371864822732938641460) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 630578717441228808) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490065) (lf 1044919783193903130) (lf 3490065) (lf 3490065)))) (node (node (node (lf 918820095555379338) (lf 3391829) (lf 1107976775717978150) (lf 918820095555379338)) (node (lf 7583703081) (lf 9298239956233342550032) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720623630) (lf 9372081014206750490710) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930637) (lf 8559928838321111941132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429905055) (lf 3408255) (lf 909835983628353606) (lf 14429905055)) (node (lf 12416524441) (lf 9371927859933582409756) (lf 12416524441) (lf 12416524441)) (node (lf 2007253) (lf 1157559254183215118) (lf 2007253) (lf 2007253)) (node (lf 9298262528114529304756) (lf 6051225688587089690638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12819095707) (lf 927833893154439208) (lf 12819095707) (lf 12819095707)) (node (lf 96718788214909369626001440) (lf 9150395803058917769260) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999920078253801626) (lf 127550328487969) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140754468896956) (lf 738675004102967322) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 128104447402149) (lf 1117002669690388552) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9372062982216054931510) (lf 114912455614601) (lf 114912455614601)) (node (lf 942187) (lf 639585921125171208) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 891802890870800420) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 40133852274697) (lf 3309867) (lf 891802893421166628) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 1135024764781297750) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 58829979639883) (lf 9150666026733141884986) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908967) (lf 738665112927502344) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911371) (lf 3309923) (lf 1044946171204288554) (lf 96217938911371)) (node (lf 7718002739) (lf 8043492068447412797464) (lf 7718002739) (lf 7718002739)) (node (lf 5436465229) (lf 74769609531400) (lf 5436465229) (lf 5436465229)) (node (lf 17114456239) (lf 8560027917512914272268) (lf 17114456239) (lf 17114456239))) (node (node (lf 3959660571) (lf 734172511369134104) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 9298086841542593069086) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 909811795781828634) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 9076536752677232869390) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 9371864818334892130348) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832738461) (lf 141303619682354) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 891797393312661530) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652559497) (lf 3473729) (lf 91266713206822) (lf 900812294652559497)) (node (lf 103915460010125) (lf 6346382602065745772560) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 9298239987019668127816) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621357445551554600) (lf 1107960283043020808) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 909835981346619442) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 6862963500321660567580) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 76968632786956) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 76973062045708) (lf 1990771) (lf 1990771))) (node (node (lf 120409073868939) (lf 810737553593761820) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 9371756729744811786280) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 141298250432548) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 1107963581577904142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1368103) (lf 1080962877555081268) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 8855274920576303972398) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 1157559258209747018) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 882790196608270362) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1207006484530167821) (lf 3457353) (lf 7453376409769309945894) (lf 1207006484530167821)) (node (lf 12819226791) (lf 8043591143241168617488) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9298276018015710412876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 9076707886164538376200) (lf 1925227) (lf 1925227))) (node (node (lf 12147990681) (lf 3539321) (lf 8560181070686570725444) (lf 12147990681)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045637) (lf 1157515273717448718) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681396) (lf 8560181039900245147660) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12684861581) (lf 900809546275553310) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 6241869851) (lf 141298385125414) (lf 6241869851) (lf 6241869851)) (node (lf 7718264891) (lf 891790798793261070) (lf 7718264891) (lf 7718264891))) (node (node (lf 57727112241189) (lf 963872585778118714) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 9372026952319524274228) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105567) (lf 8559919828922833928200) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 1107970178648211482) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171471) (lf 3359063) (lf 111055640870954) (lf 1171471)) (node (lf 11879702673) (lf 6346382606463792283672) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 9298276025712291807322) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 6125012663782550487052) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14362787992) (lf 3539327) (lf 9076843028238220197958) (lf 14362787992)) (node (lf 4094124083) (lf 6420241643651337650206) (lf 4094124083) (lf 4094124083)) (node (lf 16443416773) (lf 1157515274522755098) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511223) (lf 7231817309306648477710) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122608365592731) (lf 1080956280485314600) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564833) (lf 7379535393577343860780) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 8657928234) (lf 8389369947) (lf 8389369947)) (node (lf 8523800671) (lf 7453223280784909303834) (lf 8523800671) (lf 8523800671))) (node (node (lf 128105521160359) (lf 954875282128011340) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 8855337977568157040698) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 693629112224530440) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1098968476816850980) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1188989885655154697) (lf 3522863) (lf 909817291930681380) (lf 1188989885655154697)) (node (lf 1342130966965370923) (lf 1117024659922944112) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410416455883) (lf 9372062984415078187066) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 7305658325498614562824) (lf 2023655) (lf 2023655))) (node (node (lf 783713206245908618) (lf 3309929) (lf 127550597431338) (lf 783713206245908618)) (node (lf 64324987412517) (lf 9371765728147973521432) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 1157536164036034568) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262452601006) (lf 747674507313201164) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 6107160603) (lf 783715955561054232) (lf 6107160603) (lf 6107160603)) (node (lf 4094074925) (lf 9371927861033094037534) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 88521021685786) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 7305658328797149446158) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 160532187643941) (lf 927837191689322542) (lf 160532187643941) (lf 160532187643941)) (node (lf 125907840344261) (lf 9371873825534146887724) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 1044942872669356065) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1098962979258712090) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403045515) (lf 3178821) (lf 891803990382493734) (lf 10403045515)) (node (lf 103365905588364) (lf 9371648630159615164432) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551710733) (lf 9372081006510169096264) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 1044909887320375304) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316511015049) (lf 3309941) (lf 1107994367903711282) (lf 97316511015049)) (node (lf 11437512784544570728498) (lf 6715398554930970476572) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8855378520966094717072) (lf 882794047046451212) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974963) (lf 891789696731332620) (lf 974963) (lf 974963))) (node (node (lf 981886983818403978) (lf 918823944650850332) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 1157552658589745188) (lf 14564384969) (lf 14564384969)) (node (lf 8523849819) (lf 1044913185855258638) (lf 8523849819) (lf 8523849819))) (node (node (lf 161631833489447) (lf 837769597188259894) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661570236615) (lf 9298239972726016966702) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 1157560359734657128) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 8560181047596826542106) (lf 3211535) (lf 3211535)))) (node (node (node (lf 95118293049483) (lf 3244363) (lf 8560199068592405823526) (lf 95118293049483)) (node (lf 1450033) (lf 7600896307069098344464) (lf 1450033) (lf 1450033)) (node (lf 990906280989720716) (lf 9372081009808703979598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 876619) (lf 5682236762817187397644) (lf 876619) (lf 876619))) (node (node (lf 12080873624) (lf 3244411) (lf 8560199085085080240196) (lf 12080873624)) (node (lf 8120639513) (lf 9371864809538799108124) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 78073983025166) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028053) (lf 8560199054298754662412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 981874339568369694) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8043564137036567134252) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955624935450) (lf 107756703268897) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 13946297028757492023354) (lf 9002920913168100835342) (lf 13946297028757492023354) (lf 13946297028757492023354))) (node (node (lf 26940786647049) (lf 1135009371618508858) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 9371783759039157452854) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105565) (lf 6051171642093026263048) (lf 2105565) (lf 2105565)) (node (lf 3375389) (lf 7231871364596804927524) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43433863667727) (lf 3318163) (lf 135247849472042) (lf 43433863667727)) (node (lf 16174686381) (lf 7526974227183351070744) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 9372063014101892137072) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114734827) (lf 7305604284502109274124) (lf 17114734827) (lf 17114734827))) (node (node (lf 10330573028833030774792) (lf 756694357259911184) (lf 1044946171472969802) (lf 10330573028833030774792)) (node (lf 4228341803) (lf 8043564129339985739806) (lf 4228341803) (lf 4228341803)) (node (lf 12618104422856315822150) (lf 88521021145114) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13798732086666477846582) (lf 693632415188598798) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 8191210140627843104910) (lf 810742501865848876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 7896044227642150830124) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 135247849406497) (lf 6241820701) (lf 6241820701)) (node (lf 17114783935) (lf 9076536759274302636058) (lf 17114783935) (lf 17114783935))) (node (node (lf 101716168319113) (lf 1135019267223158860) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 8043699252721969889338) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892515) (lf 7453178234893030866952) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 909817289648783396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 92919001391241) (lf 3391797) (lf 9076843009546522525732) (lf 92919001391241)) (node (lf 24741897609229) (lf 1144050655733727352) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 8855355999663247949896) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781927) (lf 9002758780282980319240) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837191354310794) (lf 3309933) (lf 135247849947178) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 9372080980121890029592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 1157560353292206088) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188991536) (lf 8560036924712169029644) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 102815008792731) (lf 900809545872900120) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107757) (lf 9298275992726942973982) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 1157559254988521498) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 9002758783581515202574) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554284229) (lf 9298239971626505338924) (lf 125358554284229) (lf 125358554284229)) (node (lf 6376054863) (lf 1157560357318737988) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 909811792090644506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3293509) (lf 1098969576328544294) (lf 1155085)) (node (lf 26941189349391) (lf 9297870661063897497616) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082885) (lf 8855401037858544992332) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 8560172030501967134728) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559497) (lf 3277175) (lf 1107996566926999602) (lf 114910844559497)) (node (lf 16577454263) (lf 8043591149838238384156) (lf 16577454263) (lf 16577454263)) (node (lf 16309248215) (lf 1157552656979132428) (lf 16309248215) (lf 16309248215)) (node (lf 2007283) (lf 1098955282677383180) (lf 2007283) (lf 2007283))) (node (node (lf 10478020867438799962124) (lf 981874339434151964) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228309023) (lf 8043699242826365239336) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 1157560355171254308) (lf 16711885013) (lf 16711885013)) (node (lf 8389484635) (lf 7305793436785970806798) (lf 8389484635) (lf 8389484635))) (node (node (lf 819750800968704162) (lf 963870386754863158) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1646665) (lf 7600896326860307644468) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 5239505895649074839560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375377) (lf 8560199061995336056858) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112710479126669) (lf 3490125) (lf 1044926380263669798) (lf 112710479126669)) (node (lf 3288703017) (lf 8043699229632225706000) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 9372081013107238862932) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 639588116256112652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14228553884) (lf 3416479) (lf 1044942872938086468) (lf 14228553884)) (node (lf 16711622839) (lf 8855401011470265925660) (lf 16711622839) (lf 16711622839)) (node (lf 16443482325) (lf 1157552657113350158) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 1044912086612508684) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960982613844549658) (lf 819747502097350696) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 516153) (lf 6862999537914772619308) (lf 516153) (lf 516153)) (node (lf 14967070923) (lf 141300532297770) (lf 14967070923) (lf 14967070923)) (node (lf 8389501021) (lf 1098956382189486094) (lf 8389501021) (lf 8389501021))) (node (node (lf 89464347826477860678565896) (lf 954873083104755784) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 9371900852629469298742) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 7231763262812585050120) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 747687705345048612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9961593105864873607183) (lf 3473761) (lf 107759387836458) (lf 9961593105864873607183)) (node (lf 32439284441139) (lf 9150287705672744402968) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 141300398063649) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734799) (lf 9002704739286475030540) (lf 17114734799) (lf 17114734799))) (node (node (lf 1777817) (lf 819744752043212816) (lf 1107996566927278154) (lf 1777817)) (node (lf 3959840795) (lf 7600896314765679738910) (lf 3959840795) (lf 3959840795)) (node (lf 14564384967) (lf 84671052791834) (lf 14564384967) (lf 14564384967)) (node (lf 136905775308983) (lf 738668407033200654) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270361) (lf 918828892922937388) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9371783753541599313964) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 141300398063666) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 7305658335394219212826) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 1080977171206242382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 9371864826031473524794) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1089999768121016482) (lf 9076491713382424199176) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3309863) (lf 1107975676205875236) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1327242) (lf 3195179) (lf 9002893903664964468772) (lf 1327242)) (node (lf 8560118009301034107016) (lf 1135023665269669972) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 7305649318299359805448) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938927759) (lf 3195235) (lf 108858899480618) (lf 96217938927759)) (node (lf 3959873587) (lf 6641539518842936737816) (lf 3959873587) (lf 3959873587)) (node (lf 14966972559) (lf 1157502079175065608) (lf 14966972559) (lf 14966972559)) (node (lf 17114652879) (lf 7231862344203410636812) (lf 17114652879) (lf 17114652879))) (node (node (lf 2080612379) (lf 963859940119330832) (lf 2080612379) (lf 2080612379)) (node (lf 104466222637210) (lf 9371783745845017919518) (lf 104466222637210) (lf 104466222637210)) (node (lf 16577667287) (lf 1157533966220705818) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957968232630) (lf 8560027918612425900046) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1319057) (lf 1080958479508570156) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 8855355984270085161004) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 141300800766002) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 9076545766473557393434) (lf 2105593) (lf 2105593)))) (node (node (node (lf 109961364504713) (lf 3375425) (lf 891803990382428198) (lf 109961364504713)) (node (lf 59926403915789) (lf 6420151563962208682000) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1044909887320309768) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854089) (lf 3457393) (lf 107759387836466) (lf 26939175854089)) (node (lf 16443220149) (lf 9297870667660967264284) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 738678858970333196) (lf 14027448465) (lf 14027448465)) (node (lf 16175145137) (lf 891789696731267084) (lf 16175145137) (lf 16175145137))) (node (node (lf 102815008776331) (lf 756694358065217564) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 9371720700947792756776) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 141298250367012) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 909805195020812302) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1026915284316102818) (lf 954862087988478004) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1468220762757857351) (lf 9371756733043346669614) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157559257941311558) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 7305793443383040573466) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1206988891270283277) (lf 3260743) (lf 882796793678037030) (lf 1206988891270283277)) (node (lf 11142112670088899641358) (lf 9297933711458680799248) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 8560199052099731406856) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 135247849947186) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 8855274910680699322396) (lf 3825655849) (lf 3825655849)) (node (lf 16242131158) (lf 725164211931660302) (lf 16242131158) (lf 16242131158)) (node (lf 66528305913909) (lf 882782500026875916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12684861595) (lf 783715955963707422) (lf 12684861595) (lf 12684861595)) (node (lf 12819325111) (lf 9371927866530652176424) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1157532867514368038) (lf 1794139) (lf 1794139)) (node (lf 8523702363) (lf 9076680867865308987406) (lf 8523702363) (lf 8523702363))) (node (node (lf 1384489) (lf 918836589504331834) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 8043708256622689763380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827037) (lf 630578717978099720) (lf 1827037) (lf 1827037)) (node (lf 3358995) (lf 9003056027753991962650) (lf 3358995) (lf 3358995)))) (node (node (node (lf 918828891648401546) (lf 3424597) (lf 9076897053841562697766) (lf 918828891648401546)) (node (lf 7583703057) (lf 9372026932528314974224) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 9150666044325327929434) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 639588120148426764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12215107736) (lf 3441023) (lf 9002920943954426413126) (lf 12215107736)) (node (lf 16711622825) (lf 9150666010240467468316) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1157560353694859278) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040562678857908) (lf 6125012664882062114830) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579355) (lf 954855490918711336) (lf 14966579355) (lf 14966579355)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 141302814277674) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 738675004639838234) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 97318121824393) (lf 1135017068199903304) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 9372080996614564446262) (lf 128107668906183) (lf 128107668906183)) (node (lf 23757471850) (lf 9002650693891923230728) (lf 23757471850) (lf 23757471850)) (node (lf 3473695) (lf 909817289648717860) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 40134926016521) (lf 3326251) (lf 9002902910864219226148) (lf 40134926016521)) (node (lf 10994736881380318609451) (lf 1144031964036055126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1486246156383649867) (lf 9298239979323086733370) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577798375) (lf 747672307753074696) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 3342691) (lf 111057922768938) (lf 113810124955787)) (node (lf 11289920815357227335731) (lf 9150296712871999160344) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465225) (lf 141296371384328) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262452797646) (lf 738667311950757900) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 6107144219) (lf 734173610880778264) (lf 6107144219) (lf 6107144219)) (node (lf 4094124085) (lf 8855419026968287068190) (lf 4094124085) (lf 4094124085)) (node (lf 16577650887) (lf 1157536165243994138) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 747675606287958030) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 837765199141748782) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 8043708252224643252268) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353181) (lf 141303753916466) (lf 16980353181) (lf 16980353181)) (node (lf 3252619) (lf 909811792090578970) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 3506497) (lf 1098969576328478758) (lf 9597722763)) (node (lf 846773498580074636) (lf 6862891436130552741904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 9372026963314640552008) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361843598065704) (lf 882780298319118344) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 1044943972181000242) (lf 82209907429036952849055752)) (node (lf 31339772796967) (lf 7527046286976412385308) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 141296639754252) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 1098955282677317644) (lf 7986913395) (lf 7986913395))) (node (node (lf 837756402579759242) (lf 819744752848519196) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12684992669) (lf 9371765736944066543656) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 1157532867380150308) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 882783596854001678) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 30239724216359) (lf 1116991674574110772) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 9297996778346138517550) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1157560357721391178) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 9002893898167406329882) (lf 3293453) (lf 3293453)))) (node (node (node (lf 86321394720907) (lf 3539273) (lf 891803992932794406) (lf 86321394720907)) (node (lf 11745419407) (lf 9371765723749927010320) (lf 11745419407) (lf 11745419407)) (node (lf 936861435992506508) (lf 9372062994310682837068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893035) (lf 1044909887589253128) (lf 893035) (lf 893035))) (node (node (lf 14295474329) (lf 3187075) (lf 891820485607211076) (lf 14295474329)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 1531274456747122756) (lf 78068144414734) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 13724918087124272185396) (lf 891789699281633292) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14832345229) (lf 918823944785068062) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 9372080988917983051816) (lf 12819292335) (lf 12819292335)) (node (lf 6376087627) (lf 1157559255793827878) (lf 6376087627) (lf 6376087627)) (node (lf 7181393979) (lf 9076689875064563744782) (lf 7181393979) (lf 7181393979))) (node (node (lf 26940786663433) (lf 981886984287633466) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745221) (lf 9372080995515052818484) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 630578721870413832) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 9076897047244492931098) (lf 3473689) (lf 3473689)))) (node (node (node (lf 25840603766799) (lf 3424599) (lf 127550328553514) (lf 25840603766799)) (node (lf 16174686383) (lf 6420169582758764707864) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 9372063002007264231514) (lf 14027448519) (lf 14027448519)) (node (lf 13429788193594314407980) (lf 693631311247785996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14362787998) (lf 734170311808974864) (lf 1098987168515063878) (lf 14362787998)) (node (lf 4094124075) (lf 6862963501421172195358) (lf 4094124075) (lf 4094124075)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 7305604285601620901902) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12819095695) (lf 1116985077504344104) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 7527109346167288709164) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 17247862826) (lf 6241869853) (lf 6241869853)) (node (lf 8523800639) (lf 8560027925209495666714) (lf 8523800639) (lf 8523800639))) (node (node (lf 128104447402121) (lf 981896879892283468) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 9150485882748046737466) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876131) (lf 693629112761401352) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1107975676205809700) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1188989886728896521) (lf 3277107) (lf 9002920925262728740900) (lf 1188989886728896521)) (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 9372080998813587701818) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892551) (lf 7453232278088559411208) (lf 1892551) (lf 1892551))) (node (node (lf 927828394321764490) (lf 3342697) (lf 1099005860212703274) (lf 927828394321764490)) (node (lf 64325255864357) (lf 8043618169236979400728) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 1157552656710696968) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262184165550) (lf 7231871351402665394188) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 50031738740763) (lf 810737553325326360) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 9150666011339979096094) (lf 4094074909) (lf 4094074909)) (node (lf 14967038151) (lf 84671053266970) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445145505848) (lf 7453232281387094294542) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160532187676709) (lf 954858789453594670) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276964864197) (lf 9150539918246993887276) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376087631) (lf 1157552660737228868) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 1107970178647670810) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 3195205) (lf 909818389160411174) (lf 13624270987)) (node (lf 103365704188044) (lf 6346391609265000529936) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928820162573) (lf 9298086866831360507980) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 74774038855688) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 3342709) (lf 1044946171204288562) (lf 114908697059465)) (node (lf 12416639143) (lf 6862972507520915324956) (lf 12416639143) (lf 12416639143)) (node (lf 14698602709) (lf 1157532865769537548) (lf 14698602709) (lf 14698602709)) (node (lf 7986896947) (lf 909804095509250060) (lf 7986896947) (lf 7986896947))) (node (node (lf 981886983952621706) (lf 927831143905607708) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341791) (lf 9297996775047603634216) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 90167201529889) (lf 16711885015) (lf 16711885015)) (node (lf 8523849787) (lf 78072573739022) (lf 8523849787) (lf 8523849787))) (node (node (lf 161631833538599) (lf 900819991971561526) (lf 161631833538599) (lf 161631833538599)) (node (lf 126457663258823) (lf 9372080992216517935150) (lf 126457663258823) (lf 126457663258823)) (node (lf 17114587343) (lf 141303619682412) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 891797395863027738) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112710479093899) (lf 3293515) (lf 909818391442309158) (lf 112710479093899)) (node (lf 3288719401) (lf 8043618164838932889616) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 876587) (lf 6051171644292049518604) (lf 876587) (lf 876587))) (node (node (lf 14228357272) (lf 3277179) (lf 909834884116725828) (lf 14228357272)) (node (lf 12416639157) (lf 8043708243428550230044) (lf 12416639157) (lf 12416639157)) (node (lf 16443449557) (lf 882794047180668942) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 909804097791148044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 34636696870927) (lf 774711505823563816) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 8855220876281263800364) (lf 17114325167) (lf 17114325167)) (node (lf 14832853195) (lf 141300398063658) (lf 14832853195) (lf 14832853195)) (node (lf 2072701) (lf 9076707889463073259534) (lf 2072701) (lf 2072701))) (node (node (lf 31338833158153) (lf 1144016570873266234) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 9371846809433940754486) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 6124958618387998687240) (lf 1810593) (lf 1810593)) (node (lf 3391773) (lf 7305658340891777351716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1215997190170869775) (lf 3375457) (lf 891820483057057834) (lf 1215997190170869775)) (node (lf 11879653521) (lf 7600761203478323494936) (lf 11879653521) (lf 11879653521)) (node (lf 13893198023) (lf 9372081028500401651824) (lf 13893198023) (lf 13893198023)) (node (lf 16175161551) (lf 7453178237092054122508) (lf 16175161551) (lf 16175161551))) (node (node (lf 10330573028833030774792) (lf 774708755769425936) (lf 9003056054142271029322) (lf 10330573028833030774792)) (node (lf 4228341787) (lf 9297942726354516951070) (lf 4228341787) (lf 4228341787)) (node (lf 1540282755513507910) (lf 141297579278362) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 13798705064518622036022) (lf 9002704740385986658318) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1318945) (lf 819749701120606252) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 8043618180232095678508) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 141303753916458) (lf 8389369933) (lf 8389369933)) (node (lf 1153061708849987774) (lf 747682203357724698) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 128105521160357) (lf 1144026466477916236) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 8855355991966666555450) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 8559982879317617229832) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1044925280483164196) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 110511187435657) (lf 3424565) (lf 1098968476817391652) (lf 110511187435657)) (node (lf 59926403964965) (lf 1144052854756982908) (lf 59926403964965) (lf 59926403964965)) (node (lf 981897982156300426) (lf 9150503904843137646664) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15503777959) (lf 74770146476040) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3342701) (lf 1108019656671526954) (lf 1187857)) (node (lf 11363716799950966136882) (lf 6641539521041959993372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965201) (lf 1157503178955145228) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132188794928) (lf 747674511205515276) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 120407194837147) (lf 918823944382414872) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107741) (lf 9372080983420424912926) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 1107974029354909722) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456473) (lf 9076545759876487626766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229469349) (lf 837768497676632116) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554316997) (lf 9372026947921477763116) (lf 125358554316997) (lf 125358554316997)) (node (lf 8523604055) (lf 909835981346619425) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1044919782925025306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3342661) (lf 1107976775717503014) (lf 24740957921293)) (node (lf 34637770743847) (lf 8043537100045640073232) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 8855419052257054507084) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 882780301003620360) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6493974569610265067656) (lf 3309943) (lf 127550597431346) (lf 6493974569610265067656)) (node (lf 16577388711) (lf 9371765730346996776988) (lf 16577388711) (lf 16577388711)) (node (lf 133055538446548) (lf 76973061971980) (lf 133055538446548) (lf 133055538446548)) (node (lf 2023667) (lf 1107962482066341900) (lf 2023667) (lf 2023667))) (node (node (lf 10478164998020239958042) (lf 1134996726765027356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 91262283989025) (lf 14564368537) (lf 14564368537)) (node (lf 8389484603) (lf 7453367389375915655182) (lf 8389484603) (lf 8389484603))) (node (node (lf 8486322024707362447522) (lf 981884785264377910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 7527172400960118521908) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 5682227753418909384712) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 909811794372542490) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112711552868493) (lf 3359055) (lf 9003056034351061729318) (lf 112711552868493)) (node (lf 3288702993) (lf 9371864802941729341456) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534087) (lf 9298239994716249522262) (lf 52232104534087) (lf 52232104534087)) (node (lf 68726792478797) (lf 7231763265011608305676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282224793) (lf 3506557) (lf 9076843027138708570180) (lf 12282224793)) (node (lf 12416622761) (lf 8855419025868775440412) (lf 12416622761) (lf 12416622761)) (node (lf 1810645) (lf 141296774512654) (lf 1810645) (lf 1810645)) (node (lf 9298276040563618513076) (lf 1098955282677858316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86441664369572614550798350) (lf 837761900606865448) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 7527082324569524437036) (lf 516145) (lf 516145)) (node (lf 14967070875) (lf 111055640805409) (lf 14967070875) (lf 14967070875)) (node (lf 8389500989) (lf 1107963581578444814) (lf 8389500989) (lf 8389500989))) (node (node (lf 97318121824421) (lf 963880282359513160) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 9371927874227233570870) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 7305550239107557474312) (lf 2105553) (lf 2105553)) (node (lf 3522845) (lf 9002758795676143108132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1216014783430770703) (lf 3490145) (lf 1098986069003108394) (lf 1216014783430770703)) (node (lf 3691421747) (lf 9297861658262689251352) (lf 3691421747) (lf 3691421747)) (node (lf 13893197967) (lf 141300800765985) (lf 13893197967) (lf 13893197967)) (node (lf 17114734767) (lf 9076491715581447454732) (lf 17114734767) (lf 17114734767))) (node (node (lf 14563877001) (lf 837759150552727568) (lf 9076897073632771997770) (lf 14563877001)) (node (lf 3959775259) (lf 8043618172535514284062) (lf 3959775259) (lf 3959775259)) (node (lf 16577667287) (lf 141297579343898) (lf 16577667287) (lf 16577667287)) (node (lf 140204310421687) (lf 738668407570071566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270353) (lf 927836092177694764) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 7527172396562072010796) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 108856349179937) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 7453232287984164061210) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123428) (lf 1117005968225271886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 8043708259921224646714) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 7305793448880598712356) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1122313) (lf 3244331) (lf 7453376408669798318116) (lf 1122313)) (node (lf 32438747504683) (lf 1080981569252753494) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 9298140900131284402234) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 7453223270889304653832) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 3228003) (lf 1098987168514752554) (lf 113810124972175)) (node (lf 63225878470707) (lf 6862900447727854010392) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191291231262545068174) (lf 639585916092006408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114652847) (lf 7305649320498383061004) (lf 17114652847) (lf 17114652847))) (node (node (lf 32437673631771) (lf 981874338628845584) (lf 32437673631771) (lf 32437673631771)) (node (lf 12617998490) (lf 9371864810638310735902) (lf 12617998490) (lf 12617998490)) (node (lf 14967038151) (lf 909811792090505242) (lf 14967038151) (lf 14967038151)) (node (lf 9150697582724241866934) (lf 738668411462385678) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 1459212463857270853) (lf 9150503889449974857772) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 141302814277682) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 84665751126042) (lf 2105585) (lf 2105585)))) (node (node (node (lf 109962438246537) (lf 3408193) (lf 909818389160345638) (lf 109962438246537)) (node (lf 90673421238059478307602444) (lf 6862873421732043227152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 9298140907827865796680) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 74774038790152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 3482023) (lf 1098986069003108402) (lf 44531361898505)) (node (lf 16443154597) (lf 9371657643955939688476) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 1157515273583230988) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 909804095509184524) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194820747) (lf 774708756574732316) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 8043564134837543878696) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 90163309215777) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 78072573673486) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026919682362613922) (lf 963869287243235380) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 179225630408775) (lf 9371765740242601426990) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 1157552661139882058) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 7453367395972985421850) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1207006483456327693) (lf 3293511) (lf 9002893904764476096550) (lf 1207006483456327693)) (node (lf 11879702695) (lf 9371720687753653223440) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 9298239989218691383372) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 909801898767892488) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 417819) (lf 3473785) (lf 1108019656671526962) (lf 417819)) (node (lf 3825655833) (lf 9150422815860589019164) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 693632416597884942) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 9002893890470824935436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345243) (lf 810737553727979550) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9298239969427482083368) (lf 12819325103) (lf 12819325103)) (node (lf 6241869899) (lf 1157536166049300518) (lf 6241869899) (lf 6241869899)) (node (lf 8523702331) (lf 7453376396575170412558) (lf 8523702331) (lf 8523702331))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 9371873829932193398836) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827033) (lf 7231754255613330292744) (lf 1827033) (lf 1827033)) (node (lf 3391763) (lf 9076843004048964386842) (lf 3391763) (lf 3391763)))) (node (node (node (lf 918828892453707914) (lf 3473749) (lf 107756703334442) (lf 918828892453707914)) (node (lf 11879702701) (lf 9372080975723843518480) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 9298239996915272777818) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 9002650696090946486284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14362591384) (lf 3473791) (lf 9076707920249398837318) (lf 14362591384)) (node (lf 16711622809) (lf 9372026939125384740892) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 738675003700289562) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 693632410759413774) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 963862690173468712) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 6863008545114027376684) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 7248101409) (lf 6241869909) (lf 6241869909)) (node (lf 140754468700348) (lf 7231862351899992031258) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 128104984289447) (lf 1144024267454660680) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 7527172404258653405242) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 6051225685288554807304) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1044925280483098660) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 40134926082057) (lf 3391789) (lf 9076689887159191650340) (lf 40134926082057)) (node (lf 1342130966160048171) (lf 1080983768276009050) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246157188956235) (lf 9372026955618059157562) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638257863) (lf 747672308289945608) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198697611) (lf 3178857) (lf 1098989367538040874) (lf 113811198697611)) (node (lf 1482805) (lf 9297870665461944008728) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1157532865501102088) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262452797614) (lf 9002749775282748817420) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 50031738724379) (lf 756694357796782104) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 9150566932148176764958) (lf 4094124061) (lf 4094124061)) (node (lf 1761479) (lf 1157552657918656538) (lf 1761479) (lf 1761479)) (node (lf 66528440393833) (lf 747675606824828942) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1315079681447624741) (lf 900815593925050414) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521466949) (lf 8855364991469339918380) (lf 178126521466949) (lf 178126521466949)) (node (lf 9298154428528259072156) (lf 1157533969039278148) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3318163) (lf 1044919782924959770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 3522881) (lf 1107976775717437478) (lf 10403029131)) (node (lf 103365905588388) (lf 7526974222785304559632) (lf 103365905588388) (lf 103365905588388)) (node (lf 42336231399437) (lf 9298276015816687157320) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 891787497708077064) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 3195253) (lf 108858899480626) (lf 79724190736521)) (node (lf 34638307680295) (lf 8043555121041219354652) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 76969169657868) (lf 14027399313) (lf 14027399313)) (node (lf 958579) (lf 1107962482066276364) (lf 958579) (lf 958579))) (node (node (lf 981871590655615114) (lf 837759151358033948) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091037) (lf 7527109343968265453608) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 1157533966891794468) (lf 8120901657) (lf 8120901657)) (node (lf 8523849843) (lf 891790796242960398) (lf 8523849843) (lf 8523849843))) (node (node (lf 1324087980348211239) (lf 1135006073083625524) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007486189767) (lf 9298077843139431333934) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 141302814310504) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 9076680874462378754074) (lf 3326221) (lf 3326221)))) (node (node (node (lf 95117487743115) (lf 3162443) (lf 9002902911963730853926) (lf 95117487743115)) (node (lf 12819226767) (lf 7379535378184181071888) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989769868) (lf 9372081008709192351820) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315742795) (lf 9003056017858387312648) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295670937) (lf 3195259) (lf 9002902928456405270596) (lf 14295670937)) (node (lf 8120639541) (lf 7822338307344378200092) (lf 8120639541) (lf 8120639541)) (node (lf 1531287651155116117) (lf 141296773971982) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13724936101522781667380) (lf 9002902897670079692812) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14832607389) (lf 927831144039825438) (lf 14832607389) (lf 14832607389)) (node (lf 12819292319) (lf 6862972516317008347180) (lf 12819292319) (lf 12819292319)) (node (lf 6376087579) (lf 3355787297) (lf 6376087579) (lf 6376087579)) (node (lf 13946306041454841905242) (lf 8560199055398266290190) (lf 13946306041454841905242) (lf 13946306041454841905242))) (node (node (lf 31338833174537) (lf 1080966176089964602) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 7527109351664846848054) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810649) (lf 9002641686692668473352) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 747687700915863588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43432789811215) (lf 3473751) (lf 7248166954) (lf 43432789811215)) (node (lf 11879686313) (lf 6862891440528599253016) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 9372081016405773746266) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749316948012) (lf 693631311784656908) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1253401) (lf 734172510832263184) (lf 1107994367904022598) (lf 1253401)) (node (lf 4094124059) (lf 8043555122140730982430) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254343) (lf 1157516374034399258) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 7453178238191565750286) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579343) (lf 1134999476013858856) (lf 14966579343) (lf 14966579343)) (node (lf 1548473) (lf 7600896322462261133356) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 134148203560993) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893308837950) (lf 738675008532152346) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 97318121808009) (lf 1080976071694614604) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 9298059835337991585850) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 7231817306008113594376) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 882795691481907236) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1188989886728962057) (lf 3309875) (lf 9076707901557701165092) (lf 1188989886728962057)) (node (lf 26941055131685) (lf 1144046257687216240) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221707) (lf 7600977402648716738632) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892519) (lf 8560036922513145774088) (lf 1892519) (lf 1892519))) (node (node (lf 927837190414786698) (lf 3178861) (lf 1108013059601661994) (lf 927837190414786698)) (node (lf 64325524299813) (lf 9371864807339775852568) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 141296371859464) (lf 5436448785) (lf 5436448785)) (node (lf 1144042963649282222) (lf 7305658327697637818380) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 6107389979) (lf 819744752580083736) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 9298239963929923944478) (lf 8389107765) (lf 8389107765)) (node (lf 16577716439) (lf 141297579819034) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955257345633878072) (lf 8560036925811680657422) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315079681447624741) (lf 981880387217866798) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561924391109) (lf 9298113870836938735660) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604059) (lf 141300398391364) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 882790193923768346) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624369291) (lf 3227973) (lf 1044926379994791974) (lf 13624369291)) (node (lf 846773498580074636) (lf 6862900443329807499280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551661581) (lf 8043735291414593568844) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 1098953083654127624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114910844559503) (lf 3211639) (lf 111057922768946) (lf 114910844559503)) (node (lf 16577405111) (lf 8043564128240474112028) (lf 16577405111) (lf 16577405111)) (node (lf 16309215445) (lf 1157533965281181708) (lf 16309215445) (lf 16309215445)) (node (lf 942131) (lf 1044912086343630860) (lf 942131) (lf 942131))) (node (node (lf 1286173) (lf 954852741669879836) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9371783751342576058408) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 141298250907684) (lf 14564384921) (lf 14564384921)) (node (lf 8389550171) (lf 1098956382189010958) (lf 8389550171) (lf 8389550171))) (node (node (lf 100617059377319) (lf 918834390481076278) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200129735) (lf 9371765743541136310324) (lf 126458200129735) (lf 126458200129735)) (node (lf 14966972575) (lf 141303753916524) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 9002902905366661087258) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112711552835723) (lf 3342667) (lf 9002920926362240368678) (lf 112711552835723)) (node (lf 3288719377) (lf 9297996761853464100880) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139655) (lf 9372026969911710318676) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 6124958620587021942796) (lf 7181262891) (lf 7181262891))) (node (node (lf 116560313417880) (lf 3342715) (lf 9002920942854914785348) (lf 116560313417880)) (node (lf 12416639145) (lf 8043735265026314502172) (lf 12416639145) (lf 12416639145)) (node (lf 1777877) (lf 1157532865903755278) (lf 1777877) (lf 1777877)) (node (lf 136905641205973) (lf 9002920912068589207564) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 52228882915343) (lf 783718705078321192) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9297942734051098345516) (lf 17114325151) (lf 17114325151)) (node (lf 14832853147) (lf 108856349114401) (lf 14832853147) (lf 14832853147)) (node (lf 8389566573) (lf 9003056021156922195982) (lf 8389566573) (lf 8389566573))) (node (node (lf 57727112224777) (lf 918844286085726280) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 9371864823832450269238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 639585916695986184) (lf 1777873) (lf 1777873)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1216014782356914191) (lf 3408225) (lf 909834881834975274) (lf 1216014782356914191)) (node (lf 16174686377) (lf 7895909108658213191704) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 9372081032898448162936) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175161519) (lf 8559982881516640485388) (lf 16175161519) (lf 16175161519))) (node (node (lf 1253513) (lf 783715955024183312) (lf 9076843030437243453514) (lf 1253513)) (node (lf 32439015923739) (lf 9297978755151535980574) (lf 32439015923739) (lf 32439015923739)) (node (lf 1540295950055702615) (lf 84665751052314) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 140204444672215) (lf 9076491716680959082510) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 837764099630121004) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 8855274919476792344620) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 107756703334433) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 747682203894595610) (lf 2105473) (lf 2105473))) (node (node (lf 128104447385737) (lf 963883580894396494) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 9150503897146556252218) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925283) (lf 693629116653715464) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 90167201644580) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 110512261177481) (lf 3473717) (lf 9076897052742051069988) (lf 110512261177481)) (node (lf 59926403964941) (lf 5756068777307456864272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053955576194228362) (lf 9298077857433082495048) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1908841) (lf 882780298319052808) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3285391) (lf 891820483057057842) (lf 9346855575561)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 725164211797442572) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 9002758782482003574796) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102814874558603) (lf 927831143637172248) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 6862963506918730334248) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 1157560354500165658) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456441) (lf 78068681359374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125906229502117) (lf 900818892459933748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1157536168196784198) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 84669643505690) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3162439) (lf 7305793449980110340134) (lf 42333143965709)) (node (lf 25841409253391) (lf 6862963493724590800912) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 9150566957436944203852) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 7453376393276635529224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 1099005860212703282) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 7527109337371195686940) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14631485652) (lf 141296640294924) (lf 14631485652) (lf 14631485652)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 1144003926019784732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9371864816135868874792) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 91270269976614) (lf 16711885001) (lf 16711885001)) (node (lf 8389353531) (lf 8560172033800502018062) (lf 8389353531) (lf 8389353531))) (node (node (lf 1035923583082487970) (lf 1116992774085738550) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933166964805) (lf 9150485879449511854132) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 6051162634893771505672) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 9002920919765170602010) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552966797) (lf 3457359) (lf 9076843010646034153510) (lf 112711552966797)) (node (lf 7583703085) (lf 8043708236831480463376) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 9372026971011221946454) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 7305550241306580729868) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429708441) (lf 3359103) (lf 9076897070334237114436) (lf 14429708441)) (node (lf 12416622745) (lf 9150566931048665137180) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 1098956382188871694) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618382004) (lf 1107962482066817036) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613844549646) (lf 900812295390167080) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1056831) (lf 7822230229749414133804) (lf 1056831) (lf 1056831)) (node (lf 122610245001371) (lf 111059332055082) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792886373586534460) (lf 9076897040647423164430) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335525) (lf 981894680869027912) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 9298239977124063477814) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 7453124191697502322696) (lf 1712289) (lf 1712289)) (node (lf 3359007) (lf 90163309264932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 87420906365067) (lf 3514795) (lf 1107993268392067114) (lf 87420906365067)) (node (lf 3959857203) (lf 6198817661073102192664) (lf 3959857203) (lf 3959857203)) (node (lf 14966972615) (lf 141302814277665) (lf 14966972615) (lf 14966972615)) (node (lf 16174932143) (lf 6125057699778824273932) (lf 16174932143) (lf 16174932143))) (node (node (lf 14564139161) (lf 900809545336029200) (lf 1099005860212736104) (lf 14564139161)) (node (lf 104466222637210) (lf 8855274911780210950174) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777879) (lf 882794047985975322) (lf 1777879) (lf 1777879)) (node (lf 140204310192311) (lf 7231862345302922264590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319071) (lf 954857689941966892) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9371846803936382615596) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 108860308766770) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 8560036932408750424090) (lf 1056881) (lf 1056881))) (node (node (lf 8560081976655523119240) (lf 1135020366734786638) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 8855392020763685584954) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 738665108498317320) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 7453367401470543560740) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 22541666230281) (lf 3260715) (lf 8560181053094384680996) (lf 22541666230281)) (node (lf 58827831877675) (lf 1117010366271782998) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 9371927876426256826426) (lf 58829174317131) (lf 58829174317131)) (node (lf 1099005867796758692) (lf 8560027915313891016712) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 113811198713999) (lf 3260771) (lf 1107994367903711274) (lf 113811198713999)) (node (lf 7717969971) (lf 7379409281792660979736) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 725164211529007112) (lf 1712209) (lf 1712209)) (node (lf 15503843503) (lf 7453223273088327909388) (lf 15503843503) (lf 15503843503))) (node (node (lf 50029859676187) (lf 1144003925214478352) (lf 50029859676187) (lf 50029859676187)) (node (lf 12752216218) (lf 8043708244528061857822) (lf 12752216218) (lf 12752216218)) (node (lf 16577716439) (lf 909815645750247450) (lf 16577716439) (lf 16577716439)) (node (lf 9372063017957162926262) (lf 9002749776382260445198) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 1459212463857270853) (lf 9298077842039919706156) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 17247862834) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 882790193923702810) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109962438312073) (lf 3440961) (lf 1044926379994726438) (lf 109962438312073)) (node (lf 97318390243469) (lf 9150269686876188377104) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 9371927884122838220872) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361844068098120) (lf 1098953083654062088) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 1107993268392067122) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 8043537106642709839900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 1157516373094875148) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011328954544) (lf 1044912086343565324) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120409073901723) (lf 783715955829489692) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 9371729708147047514152) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 90168610930724) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 1098956382188945422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1026919682631049378) (lf 981883685752750132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 179226167279687) (lf 8043618181331607306286) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 141300801044554) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 8560172040397571784730) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1207006484530069517) (lf 3342663) (lf 9076680881059448520742) (lf 1207006484530069517)) (node (lf 11879702671) (lf 6862972500923845558288) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769924) (lf 9372026965513663807564) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052578913616040) (lf 9002920909869565952008) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 18388238362) (lf 3506553) (lf 7453376426261984362564) (lf 18388238362)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610181) (lf 1157509776159227918) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681428) (lf 7453376395475658784780) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 103914386186381) (lf 837759151492251678) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 1157552658723962918) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523571259) (lf 8560181040999756775438) (lf 8523571259) (lf 8523571259))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 9371927873127721943092) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 7305541231908302716936) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 1098962979259252762) (lf 3408153) (lf 3408153)))) (node (node (node (lf 918828892453732493) (lf 3539285) (lf 108856349179946) (lf 918828892453732493)) (node (lf 11879702697) (lf 5829873772398985314328) (lf 11879702697) (lf 11879702697)) (node (lf 14027448523) (lf 9372026973210245202010) (lf 14027448523) (lf 14027448523)) (node (lf 68726792233005) (lf 6051225687487578062860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117659959279768) (lf 3506559) (lf 1044943972449714246) (lf 117659959279768)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 16443482325) (lf 738678859909857306) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511255) (lf 693632411296284686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076303) (lf 981877088682983464) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 9371765739143089799212) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 10805411882) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 7305649328194964455450) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335497) (lf 927853684363739212) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 8043681238323460374586) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925349) (lf 6125012661583527231496) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 90167201579044) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1188972293469110281) (lf 3457327) (lf 8560199067492894195748) (lf 1188972293469110281)) (node (lf 1342130966965354539) (lf 1135026963804553306) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188972619) (lf 9298276008120105762874) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15638257831) (lf 7231871349203642138632) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198828687) (lf 3211625) (lf 1107996566926999594) (lf 113811198828687)) (node (lf 64325524299827) (lf 7527046284777389129752) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465169) (lf 1157533965012746248) (lf 5436465169) (lf 5436465169)) (node (lf 1080992568866095278) (lf 747674506776330252) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 3959676955) (lf 774708756306296856) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 9298140884738121613342) (lf 8389107771) (lf 8389107771)) (node (lf 2023639) (lf 84669643366426) (lf 2023639) (lf 2023639)) (node (lf 113643749955258445950943288) (lf 7231871352502177021966) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 160531650773029) (lf 918829992434565166) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747322053) (lf 9298086849239174463532) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1157536168062566468) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 84669643440154) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 882796790993535014) (lf 13624254603)) (node (lf 96768634421388) (lf 8043483056850111528976) (lf 96768634421388) (lf 96768634421388)) (node (lf 59929625469003) (lf 9372062992111659581512) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789388489) (lf 909801896485994504) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059469) (lf 3277173) (lf 1098987168514752562) (lf 114908697059469)) (node (lf 65424633258023) (lf 9371720694350722990108) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 76974471397388) (lf 16174948497) (lf 16174948497)) (node (lf 7852679219) (lf 882782497342373900) (lf 7852679219) (lf 7852679219))) (node (node (lf 981886983952629915) (lf 900809546141335580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298010295745849426076) (lf 7600896320263237877800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384981) (lf 1157536165915082788) (lf 14564384981) (lf 14564384981)) (node (lf 8523849835) (lf 909805195020877838) (lf 8523849835) (lf 8523849835))) (node (node (lf 161631296618535) (lf 1144013272338382900) (lf 161631296618535) (lf 161631296618535)) (node (lf 1035945575865450695) (lf 9371864819434403758126) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 17114587351) (lf 1157559260223012968) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 7453376403172240179226) (lf 3162383) (lf 3162383)))) (node (node (node (lf 112709673787531) (lf 3195211) (lf 9076689888258703278118) (lf 112709673787531)) (node (lf 855780697969049742) (lf 7527109330774125920272) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990904631520952460) (lf 9372026966613175435342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742763) (lf 9076842994153359736840) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295670941) (lf 3219847) (lf 9076689904751377694788) (lf 14295670941)) (node (lf 8120639529) (lf 8043699236229295472668) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 78068681285646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028069) (lf 9076689873965052117004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414157133615939724) (lf 963859941058854942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 7527055302971760164908) (lf 17114325175) (lf 17114325175)) (node (lf 6107521051) (lf 17247387690) (lf 6107521051) (lf 6107521051)) (node (lf 13946306041454841905210) (lf 909805197302775822) (lf 13946306041454841905210) (lf 13946306041454841905210))) (node (node (lf 57727112241161) (lf 1116994973108994106) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9297996782744185028662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 5682236760618164142088) (lf 1810641) (lf 1810641)) (node (lf 3522841) (lf 747687701452734500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43433863553039) (lf 3359067) (lf 134148203626538) (lf 43433863553039)) (node (lf 11879686289) (lf 7379400274593406222360) (lf 11879686289) (lf 11879686289)) (node (lf 14027448463) (lf 9298276037806919712880) (lf 14027448463) (lf 14027448463)) (node (lf 13429788191944845393964) (lf 7231817308207136849932) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1261056277933719577) (lf 734173610343907344) (lf 9076897071433748742214) (lf 1261056277933719577)) (node (lf 4228341811) (lf 6862972508620426952734) (lf 4228341811) (lf 4228341811)) (node (lf 65427317907527) (lf 84665214181402) (lf 65427317907527) (lf 65427317907527)) (node (lf 13798732086666477846614) (lf 8559982882616152113166) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14966841503) (lf 1144006675268616232) (lf 14966841503) (lf 14966841503)) (node (lf 1548465) (lf 7822257251347178405932) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 141303619682346) (lf 8389369941) (lf 8389369941)) (node (lf 17114783967) (lf 9002749782979330211866) (lf 17114783967) (lf 17114783967))) (node (node (lf 128104984289445) (lf 1117004868713644108) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502109321) (lf 9371846811632964010042) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990887) (lf 7305604282303086018568) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 891802890870865956) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9740205152083657228297) (lf 3326259) (lf 1044925280752042020) (lf 9740205152083657228297)) (node (lf 33538124898341) (lf 1135043456478969976) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439435) (lf 8043699260418551283784) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 747672312182259720) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354318991) (lf 3244397) (lf 134148204101674) (lf 927837191354318991)) (node (lf 11363464596172608782372) (lf 9372026936926361485336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965257) (lf 1157559253780561928) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769739) (lf 837759151089598488) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094009373) (lf 9372026940224896368670) (lf 4094009373) (lf 4094009373)) (node (lf 16577650887) (lf 1098966830100152346) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 747675610717143054) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413531813) (lf 1116988376039227438) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 9298140892434703007788) (lf 125358017413317) (lf 125358017413317)) (node (lf 6376087583) (lf 1157559257807093828) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 891797393312727066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 909811796654784651) (lf 3260741) (lf 91266713272358) (lf 909811796654784651)) (node (lf 1433647) (lf 8043492064049366286352) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9371900864724097204300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 1107960283043086344) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316510998665) (lf 3252619) (lf 1098989367538040882) (lf 97316510998665)) (node (lf 12819292327) (lf 9371729701549977747484) (lf 12819292327) (lf 12819292327)) (node (lf 16309248213) (lf 1157536164304470028) (lf 16309248213) (lf 16309248213)) (node (lf 16577896691) (lf 76973062111244) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237069837) (lf 963859940924637212) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 7527172394363048755240) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 1157559255659610148) (lf 14564368585) (lf 14564368585)) (node (lf 8389550139) (lf 1107963581577969678) (lf 8389550139) (lf 8389550139))) (node (node (lf 127005875364007) (lf 927841589735833654) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200178887) (lf 7527109350565335220276) (lf 126458200178887) (lf 126458200178887)) (node (lf 17114587295) (lf 1157560360539963508) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 9076689881661633511450) (lf 3326223) (lf 3326223)))) (node (node (node (lf 95118293082253) (lf 3391821) (lf 9076707902657212792870) (lf 95118293082253)) (node (lf 7583703087) (lf 9371783738148436525072) (lf 7583703087) (lf 7583703087)) (node (lf 44535523139599) (lf 9298276022413756923988) (lf 44535523139599) (lf 44535523139599)) (node (lf 1925323) (lf 639588115719241740) (lf 1925323) (lf 1925323))) (node (node (lf 14228553880) (lf 3391869) (lf 9076707919149887209540) (lf 14228553880)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 1157536164438687758) (lf 14832804037) (lf 14832804037)) (node (lf 139104664330421) (lf 9076707888363561631756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960966121102983182) (lf 810740302842593320) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 516157) (lf 9371729710346070769708) (lf 516157) (lf 516157)) (node (lf 121510733373595) (lf 108860308766762) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389566525) (lf 9076842997451894620174) (lf 8389566525) (lf 8389566525))) (node (node (lf 89464347826477860678582308) (lf 927851485340483656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912455614661) (lf 9371873831031705026614) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 639585917232857096) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 8560036937906308562980) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1216014783430656015) (lf 3440993) (lf 1044942872669356074) (lf 1216014783430656015)) (node (lf 16174686353) (lf 8043483061248158040088) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 88521021857818) (lf 14966972619) (lf 14966972619)) (node (lf 16175128751) (lf 693631315676971020) (lf 16175128751) (lf 16175128751))) (node (node (lf 1515673) (lf 810737552788455440) (lf 1098989367538319434) (lf 1515673)) (node (lf 3959840811) (lf 9371765731446508404766) (lf 3959840811) (lf 3959840811)) (node (lf 12618104422856315822150) (lf 88521021210650) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 900814494413422636) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9297996777246626889772) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 107760797122610) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 7231871359099246788634) (lf 1056895) (lf 1056895))) (node (node (lf 128105521160329) (lf 981897979403911246) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 9298077849736501100602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 9002704737087451774984) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1098968476816916516) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 110512261243017) (lf 3359031) (lf 91262820892710) (lf 110512261243017)) (node (lf 59926672416805) (lf 5829855753602429288464) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173263995018) (lf 9371864833728054919240) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 66528037642313) (lf 891787497708011528) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854093) (lf 3408241) (lf 909834881834975282) (lf 26939175854093)) (node (lf 12416622757) (lf 8043492070646436053020) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 1157509776025010188) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279994892218925104) (lf 76969169731596) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603019) (lf 981874339165716504) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 7527046293573482151976) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 1157516374705487908) (lf 8120901719) (lf 8120901719)) (node (lf 136905775325369) (lf 882783596853936142) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810742502202319010) (lf 918833290969448500) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 1157552660871446598) (lf 8523604047) (lf 8523604047)) (node (lf 3227913) (lf 1098962979258777626) (lf 3227913) (lf 3227913)))) (node (node (node (lf 42334217707533) (lf 3211591) (lf 7453367402570055188518) (lf 42334217707533)) (node (lf 34637770743823) (lf 7527046280379342618640) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 8560181037701221892104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 1108013059601662002) (lf 7674638256168252850316)) (node (lf 1515577) (lf 7600896313666168111132) (lf 1515577) (lf 1515577)) (node (lf 16242098388) (lf 1157559254048997388) (lf 16242098388) (lf 16242098388)) (node (lf 68727597867093) (lf 7453367388276404027404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958028) (lf 756694358199435294) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 8043708250025619996712) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 91268122492966) (lf 14564270233) (lf 14564270233)) (node (lf 8523767899) (lf 882783599538503694) (lf 8523767899) (lf 8523767899))) (node (node (lf 1035927981128999074) (lf 1144014371850010678) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 8043699249423435006004) (lf 57729259987013) (lf 57729259987013)) (node (lf 729169) (lf 6124949611188743929864) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 9076707896060143026202) (lf 3457297) (lf 3457297)))) (node (node (node (lf 774704907479523466) (lf 3375445) (lf 1098969576329019430) (lf 774704907479523466)) (node (lf 3288670225) (lf 9298086833846011674640) (lf 3288670225) (lf 3288670225)) (node (lf 52232104501263) (lf 9298276023513268551766) (lf 52232104501263) (lf 52232104501263)) (node (lf 59930564993069) (lf 7453124193896525578252) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14429905049) (lf 3383707) (lf 8560199086184591867974) (lf 14429905049)) (node (lf 16711622837) (lf 9298140883638609985564) (lf 16711622837) (lf 16711622837)) (node (lf 1745093) (lf 1098956383061966862) (lf 1745093) (lf 1745093)) (node (lf 9150688575524852891828) (lf 9076897039547911536652) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671579279) (lf 918826693899681832) (lf 10671579279) (lf 10671579279)) (node (lf 466993) (lf 8043591158634331406380) (lf 466993) (lf 466993)) (node (lf 14698504347) (lf 141300800765994) (lf 14698504347) (lf 14698504347)) (node (lf 140754468896988) (lf 6125057707475405668378) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 92919941079177) (lf 1080973872671359048) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 9372026953419035902006) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 8559928836122088685576) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408159) (lf 882795691481841700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 96216999387275) (lf 3539297) (lf 909835981346619434) (lf 96216999387275)) (node (lf 63225878454323) (lf 6346391613663047041048) (lf 63225878454323) (lf 63225878454323)) (node (lf 122609439662223) (lf 17247862817) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114685647) (lf 738667307521572876) (lf 17114685647) (lf 17114685647))) (node (node (lf 14563877001) (lf 918823943845543952) (lf 14563877001) (lf 14563877001)) (node (lf 12752224443) (lf 9150422816960100646942) (lf 12752224443) (lf 12752224443)) (node (lf 135804250415303) (lf 1157532866709061658) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957968363734) (lf 7305649321597894688782) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1319069) (lf 963864889196724268) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 7600977387255553949740) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 141300532297778) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 747682207786909722) (lf 2105599) (lf 2105599))) (node (node (lf 8560118005452542083208) (lf 1144027565989544014) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 8855401027962940342330) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 738665109035188232) (lf 15638241445) (lf 15638241445)) (node (lf 3522857) (lf 8560172045895129923620) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p43142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1745258abb02f6098c2bb831b24761eec3c887d3027d49363bf878517be1e045f1866117aa198c5b3878317c226fc1bd8373059e0b345958bb5032e08d4925c055000549063bf878317c22f64292878117c61afc3c28bdf0d3219845ea866316ce1dd41bd83730e2a23043c987bd2482324c9178c97149617ec13186e30db248ec2f78235032e18fa920c77f0f062f845ec85250f022f8c35f87750e2a23143ca87fd11821e4c3de878517be1a643308bd50cc62d9c2ed85d106f60dcc91f923b08a208d41c883f1031236bc0ec86e3032e2caa91dc03900b6292c0bd923a8d331dfc3c18be10f0a2f7c3c08be30eea325491f869911421e4c460924324822f6435f85250e2949063bf878317c232549218dad07ce0fc46ca8da107721314920851f24930e9c923c38b248b44d441e5243859e0b44595801f1521490664a877f0f0a2f7c91f869911421e4c46087c918fe1e0c5f0878117c61dd438a86c1176a03c491846998efe1e145ef87750d3148fe130826316560074525523d8efe1e145ef878117c60e3c5ea8661192a0fc46d6523b893602aa91cc7c701dd48de131849b0d3d48d618d85770e2a1d7445f88d911ad48ce889820ea4630334548522f8bb60df41bd805b018548b6913838ca457182431f52298f0e1fa40c95227907648968b18192a4471ae48a4517da30606c241cc7f10fe721c441c418d9a62364c0c687f322fa0e328ddc77f0f062f843c28bdf0c3e2f4c3108b2b003e46ec06b52218f321f3a90fc577027d48761c4921b8bc620c490cc8cb11011a4e6b58cbd043234d2348c6930bda1a4261ec7850f0630f43308c62a42f00c409952158c221a2a909c613076d47763c287830efe18448ee868aa42300b4001520fa3ee34528a1c42d228548360d7917180261fd43cdc8cb0f351fee3fd9171074d482e28683b6a41300c40015207854a1b6a902c77f0b66177a901c57f023e053a900c347024605c28ffc56b0b2247f28ecd1d523b1209e136819703f10cde28f877b058e0cdc37583610e26473441351eb894a47aa8fed1cb027d1c1e2e4877f0e0d47ee1b585c902e1047608e8002a3f317f41cd51f7805a018a8fac5c1233e237443951e982fe15fc8f451f390320a728e2d1c5234147c60bf832106860dfa881c37506ca440a8f7c5ff034947b61328230a3d70e3c1fc51e98b4e177a8f3c49f0b4e47848e985df082214dc1cd46a78f0a12ac3534cb1996232cc1bf51e58b92172c1bf51e38f0a1a9a8f0c5790af60e6a8efc411090944462f19111041947762f986fea3a7127c8e985dea3b7158425e51d983f2080c30781c0a38b47141b051d7832e080a8eac185030e07e28e9c3d909091c1e24286570d191c0e38185ef0e0d4746016805ea39f1e6443f51cd8f2623028e5c5c10fa6236443a429786620a5a8e4c17f0b1201740a7487b91b221823cbc79710f617028e3c5c50909216643e8858a38b208c46ec8df11b90a5e18582c104f20d8414b881911b220928e1c2f920c947062fe8398a37f149426751bd89d20a9a545ca8d0d822a2a651c26d064a065c6528ca306fd46ee13683252373065c11551b7827e0a743ea88c3103546d60cb8325054d46ce30284469a8334f46a0837ea3630d0c17e51af830a0a7c0ee81a4a35b102c89fd13f041d46ae32790108f631ec4467884ea2b3178c8ac81aea35301ec8d3c7b310814696883884ea34718442fc47b3916e1eca3b6c7770b361db28d0c7770b3e1db28cfc7770ed9467646c87d2a3371df434e836111462294414519989be13028cbc8d9113d465645b88d0875f0f6c1d7486991be21a28c9c8df10b546464008895919622528c7d13f081946364008787112a19ba8c5c2a5034d45a63088704a25f1ab42f147398f021dfc39c873b0e8a1d2c63647438d7644ba39cc7810efe1d0c603873918251d0e3a1872f1809447e8b483a4908b21c4422478b8f16447a8c4c2370421461e11e8210a30b18941d35183a2a61fd28c0c0f501a5202e26f84be8f1f1e3c405517f90160e248bec78f107545ee32a9179881e44fc1085177a2760e928bac78f0ff545ce3fd83a922e31e3c423516f919e1ec28b6c50d01d5459622e9164a2d71e143c1863d0c7e0ee40e183a5035e45a642288710ff1459e304863ca2cb19348a2d1450bc5214645b8850a2c71e3c3f95161887e0e6a8afc19322bb454c400515b8bc645663fb88cf1105455e0e48190a25f1e0c3bf912ea2ab10c48a6515391961fa28a8c8cb0f49453e26f80d8a29b19348a5c78d0819443e8878850a2931e0c3c084e10db1204e44e8812a28f02b40158094a28b22245d8c853081d2d4e3c2878117622d4a8a1c40d228344dc1c4513f9012214e43888528f1b214c2f1878d111106b63c487f7035944f61d4913ba242213a89cc40d071a44de4269135919620c2899c7830efe142c37f5131838606ba5d8c7850f0219943338bb0a25f143c37f4b558d66360a5a9cb550cc22d4a896c8030f121fdc0d7512b8bea44a60158002a24f10ac1c651258d56178a891c8832243233c41f511f900a083a88ec5e32222084288dc8b7100944663c59117910a178a88ac50d0985444e2f19111900a443e45b8884a21b02b4226510b836644264019107919e1fda882cd630392348a881c187049d44060da81faa1ff176c2eb83ab07ed) (q (ReplayFast.packedGroup 6 0x2cac3c08c4d0f0a311c2ed837d06f6065c0fa8b8901861b7452d462d8bfe1e143c1860f03c218fa14ccb2b0bfe1e0c3bf8c4b0f0231343c2837706d60a3436082991b661b6c6c385ef0d6e18fc6da81e1066f1e246a442998f061dfc3c08c4d051a2cac2ff8785188e0ddc1b5865905321b6c2f786a90d6e18fc31e81e1057a01742f183b9051a1e043c1818d098a22043c38831070a09ec2748d7885331dfc3c28c470f02313432c878318960b3418a86c1051a2cac2ff818913e61dd45ec829910321e4445f87150e1e14a460f86b10bc60694316833697b32cac3c1877f18961e0462686c10f0a311c32c87f7066e178c35987431b6d1fde1bb836b0c1e182c6a58db70f130af4157805c866f220c3c4883f0fee22043c388310f061dfc6258781189a1b046408315165617fc3c28c470bb60df41bd863f0c7a070c0fa81e10772030c6a58a5b035e06c41318389066e365c1d383db1b452cae3c1877f18961e046268785188e36b43318b891656180c0ce8daf17a71b045e04b2b8efe1e046268dad16561d546d74b2b8f021e0c35c920695ef178c887840a95770e24548c839031d292e3e988d90f8d23063ca88a291431dfc3c08c4d0ba217241b9836b060615845fc873d1881209e1bd837300061b8c0cb8025009a08c2371c37b06e608b236ec1350426198c01d80671979191e3c287830c7e007c31e46458c8e17943224391991e32341df8c92831b1b8c2f486dc80bb1dfc3c28bdf07222f4c24b878317c2187c3c08be300ba2d9c331877504ba1a7c45087930f92063454882d102f214a4077405d8efe1e145ef878317c20e445e9861f0f022f8c1bd837300ba1b045da882717aa19846d6822d0f0a1e0c0ce81970c8d209e3bf8c948d331e643ff405d8efe1e0c5f0818d15220b4402e878517be0e445e9861f0a52125c3c08be30eea176c2e88db30e2a19844628bd50f2a212434c83d511820e0422846998efe0634548839117a60014004922f1495063634c877f0f0a2f7c3c18be107222f4c30f85290f022f8c3ba837b06e62bdc41380cd01962ed455d8315059a1c540c688bf046a1e440c491f2904f1a643bf878317c21e044138be295ef017434c877f0f0a2f7c3c18be10f022f8c5b386631b66209e36080cd1769017634c877f0f0a2f7c3c18be107222f4c30f84970f022f8c3ba86bd00ba17ec31e85ef0db6209c5b3825d0cc60c6434f889f0f22235c3ae8577019e2aea413c05d0bf61e0c3c08785072218f42f786db0c1e191c35e86990efe0dec1bb8373104e065c00282352462230601c877f0f0a2f7c3c18be107222f4c30f8529092e1dd4168871511821e4c0c681790f7a2aec02b8a4b04c602aa0c6c0390efe1e145ef878317c20e445e9861f0a521e045f18775246a48fc3308a4b00b62f5202ec6bd0d3213143bf878517be1e0c5f0839117a6187c294878117c6176c2e88dad0cc619845b38bd515ee114401c805b00ba292c55d923f059e0b345958bb5032e063257bc4e90d331dfc3c28bdf0f062f841c88bd30c3e1e045f18bd90d7e1a641cc91c10c0236ba34cc77f17b217442ed877f0f022f8c3c28bdf07222f4c34c8bd508a2111c017924090af1e143c187810bf61b642f7863c8d3319841c18d948c6718041cd43918bb61a6400285d70c660ffc30e8af707021dfc3c28bdf07222f54249878117c619842b989bf0eea0df41bd91b9007210dc42b8791113e1a7c1318a4b22520302319c63323731dfc1c88bd50d3200142ed837d06f646e257bc77f07222f5434c80050bb60df41bd8af72373030c8dd8a4a95ef1a6400285d70bb60fe4319d2430efe1e145ef878117c60e445ea86610d3200142ed837d06f600b401591fb0182336c57b8a4b00da2f5c1d580ea87231dfc4df85db0ba2494c3bf878517be1e0c5f0839116561884167878117c626fc3ba85db0ba22f6435f85250ade1c5445f879110c2133c1c0924c87231a6400287830f02176c2eb837b06ee46e492a8db30c6618742008203071e0e4415286e28c6746e492a8db30bb617446d6863324b60e3c92b8450a4b71e0c3c092598d721b6292bc5db0ba20e3c223802f248549563bf878317c21e045f189bf0bb6174435f8bd924a70e3c926c44708a2492e0178002a4871dfc920c9bf000548fe3c0877f17c60c6c2bb878517be126c131817b0f062f843ba837d0e2a22fc46087910f261f4c3de8877027a029c2e0810102aa01a48fd8af6a3731e043bf8be30f0a2f7c3318b67192b26fc1bd8373249608c234cc77f0f062f843c28bdf0f022f8c2ed85d706f60ddc34c861d0c422cac8dc8c950802080c33186610c0a2d9c5ea8197071e2ed437186c1192d46e63bf878517be1e0c5f086990c422cac91f9243003e00745488a4b02f214b424d91b917aa49048ddc77f0f0a2f7c3c08be30cc20dec1b98cbd007e08c45b351b98efe1e145ef878317c21a643108b2b003a292c00f8a91248648fc4df85db0ba20df41b9924d08a211341c78391237246ec5b3803b157649460a7924f806a000a8dcc7810efe2f8c3c18be117b21afc3c28bdf06f60dcc65e8cbf0cc61b8c8dc8b66a49b1dfc3c28bdf09361e0c5f0852d02f2490601c923d815648ee3de87930f9203c234cc77f0f0a2f7c3c08be30bb6174434c86630cc22d9c5ea924d248248f4228803900b6) (ReplayFast.packedGroup 6 0x30ac28f8c5d0b761f1c91c8a97059a20943ef878118e60c6c0bb8c670eea037406f8b1700ba0ce41b0815d04be028c5a3801f190548fe43a87df0f021dfc3c28c730aee05dc633878318e21dd42ed837d06f61bac02e80db162e16742e0815700d2028405f8a62989f1dfc3c1878518e20b343c08c730d821dd445f87150f8e48e454b923f0efe1e14146813518ce28542ed837d06f603d40618a63007a0a6406c800309be313a91fc61d0efe1e0c3c28c71059a1e0463986c1063615dc633837b06ee1e4c07a81891906080c0ea8b46a4730b340bb852d01dd48d60828c0c8ffb1f2c45287fc989705e462552318f061e0426e9258a45f230c3e4521f8006307e1be802b183d319e3c2877f142a000c3c0877f0f0a31cc2e885c906e60dac016802f06061584606873d18cd481e2fe863ca3e7120434851d78f0a1dfc2ed87070d2146f60bc923ca3771f2446187bca37331540678bc8a36f1e043bf878518e61e0c63886bf0d8231540668bc8903f237c40f519782ee041c2cb91cb0279313e3c2877f0bb617441be837b06e6112420a8033006a104c63380bf029e47ec6278a6315ca2c5c0368107198d462e01980029657188c59551498f0a1dfc30a824b0d19443e0c28002992b0aec3804857863604fa1c8c857072236341e38d92991f0dec1bb91d6991b17040ad8c818f4a21ca611c5d106fa0dcc92880d297c31f24461887696fb131406947958f2a1efa3d2c8df0fb91e1e42687870f4a012246bc0f51531227e0a987850f061e043bf87750bb6175c35e863309c2063415292230bf62f846ca8dad190236841fb83bf184630ac618856d0926227c3718b7c913f097418c875d11ae1e4444f869a9903488c2f484e10a1a12fa5f0c4e10f021e0c0c682a517c2054a625c0f3149604fa45ac8cf116931061be81c101c602246204c4786fa0edc072808b1883045c8fd4c3783be2f6260fc02d23f52f86371883097bf03d40744a5b809a000a42bc391079e215a418c7850f021dfc4188a5b18e520e641c838a866f361c6da837706d60cda5ecc1850c0606925e9cd99085636aa595c00b19252c163c0877f0f0631d43c28c730bb6175c2008c310c3e00246494ad18f061e043bf8c750dd6318254ac6db019e1b6252dc665173d22863c0877f0f0a31cc2ed837d06f60dcc061823514ca2e7c01f8665197920c63c2877f1061215e1e08d9e906319843338b9a901b1e143c185db0bae0dec1bb81f907f2183c31e463389d218ca0cec2bb0e05054e3bf8781189a054c3c28c47033a198c3718b88833b054c3c1877f18961e04626837706e606741538bd31b65067640681c3033a1e143c185fb0c7e17bc8a4480d82a634d40ce877f0f06312c3c08c4d101a30dc35f8db3031a18cc42b828d1b2a0ee440dc69f071120360a98d350efe1e0c6258781189a13144068d950f121b042708db2901b054c3c1877f18961e04626880d17821b042748db2901b0ddc1b991bc8f770fc41cb4789871a1a7e41c8190862b1e143c1860f03d618fa14cc1530efe1e046268785188e0dec1b982351712198c349419d82a61b8c0a9877f0f06312c3c08c4d0f0a311c1bd83771712198c6d6861f0c42307c59e8203003a1a4c031802f005a22820a9c77f13e61e0c6258781189a1e146238153167a18840ce8b890346198c2ff8dac844b448c2f1419d844a0a943c1877f18961e146238153167a18843c08c4d053206743aa8dac833b1e0c112819d0f0a054c9154299844a06743c1877f18961e146238153167a18849158dae844b1e0c3bf8c4b0f0a311c0a98b3d0c4227cc3c08c4d1782069436086030bfe36ba0a9c299007206243bf878318961e046268785188e1dd40a98c1f0a52125c30f82251712065c5e086c1062a0b3438a88bf0f2247ca112c25d0cc60c64112869f232e20320a9c299007206243bf8781189a1e146238153000a007452d817b04c6126c05587bb0f2220343c48bc1032e2e24331831904491e263bf8153003e2a5400e8a5b0f06312c3c08c4d0d8220c20a9c2990efe1e0c6258781189a054c36086bf178230dc0cb80cf0bb60df41bd806700ca00ac0604153853200e40c487830efe312c3c08c4d0bb60df41bd815314b60304015878915a201942bb831b032e2f04166879382ee46da3c4c2990efe27cc3c08c4d0f0a311c02b878882a71dfc3c08c4d0f0a311c0a981971712198c1528db282a71e143bf8c470936098c0bd8299007206243c18c4b0f0231343ba8bc1062a0b344188a95053a206440d87910f261eec41287d5014e0d840a9921f15a1054e03487830f021dfc1be8141019647ec0c68b0502a63462418c7830efe312c29682cd0f02313418a817b03120a7440c879124710a661bd837304620a623fbc52d01e50a6614c877f0f0a311c4f98781189a1e265c486631b661c3e301918a85331dfc3c18c4b0f0a311c14c861f183e188459e865914b61e0462686c10d7e2f0461b819717121b740678ad08cb3176c1be837b003a030a14cc7830efe312c3c08c4d0f0a311c14c8bc10e1e1e240cb865917122b443318db3019e1afc61b4789965618b43bf85ff0f061e0462687850c7e182c3c4837706d60af402e87f70eaa35241578db48fef1d546c3478996561e142ff87830c7e1c3c3fb8d888e1f1dfc14c82a5178119663bf82991782))) (q (ReplayFast.packedGroup 6 0x308c0a78485022e2b8462843d380721e043bf837b06e60e3c3e740f18f021dfc3c18c7501e2227c078815507a60fc42de877f0f020f54532817b000a16fc43e87c1015622fc454882f0ffe1f343c18c7510962d2c00f87f7153122fe01487750d39212e01c87810efe176c2e8837b06e607640c484510f9f08d4626803f173d16fe07885bd02aa00a43ba8ae487ab03c400287810efe1e0c63a837d0bb60dec05f801d00362d2c54c82cf0efe1e042df8c4d0f0631d429680391436000c025804d15ce2e7c2ba83d48b7f1e043bf8a1b117d16f600287810efe1e0c63a802906fa176c1bd85bf0b7a126c2498a65189a02fc00e801b00b6016401c8b4b15322e7c57382cf07ab0c5c62543d381e2055401487810efe1dd41be85db0bae17241bd83f707a61a7424d848d092629946288c4d017e10fc24243d3800a1e043bf88a3114a235c3e58c7d0f021dfc3c18c7504c30b443fb415580521e043bf826104c62d2c00e8a6481e31e043bf88d70f021dfc3c18a1b0f0a03b4078864503d6319a078c7810efe1e0c63a877505a230c4294800502f203c401484970f9e20bc42583d310fe286c1be85db0b920dac66c83d50b82055422f8b1b18a205c4927848482ab33643c0877f0bb617242d0859702aa31446368d0d0abe12121eac0290f021dfc6188497000a1e0c63a852902f20b4407887cf105e212c1ea80ed14360df42ed837b0046000c05f804f005e31342148da498cf008c00185db06f60df405f87850efe17241b5802f18bb1214127869098ab33243c0877f0dc62e7c66d821b1999313e21f806298571dfc3c28690981b229c5e4c87d0f812e6e131849b014d2d1e0bc80f096571e0c3bf860b0dfd22fe0278002913f0b3c1688b4b003e2a6242dc7810efe286c2ed85d1113e488c2f285e70bd2180445f924b088d1f7635b85fb0f7f182c2fc435791be216c230413982f601b42d080a70f721efc46f88a50fba1f5c0ad835702712c5e43e8ae5914e1a72570c06d16352b2601487810efe176c2eb837b06ee080c1ff8b4b165630c2557c21b1a61133e2678152954b00a43c0877f0cc600ec5734a9787ba0e5a531c6012461292e2bb831b0eba04ec46d87d990fa1f62522c6b70bf128c63068400942b1e143c1860d0c7d22fe2ed85d1117e17e240cc81915c22b240898aa4903320645818107180d22fe300845090c31ae488a47e790c20be417d8d4e8f331e643f3486199e60bdc67d48578066176c2e8837d06f611340a987c71062030c0408da7197a0ecc21683dd1b291f1e0a988310f8d209601487830efe30443108b34903304340828b108fbf0dec1b982308fa70bec10747c78efe0dec1b98cbd04621e463c88a31008229123c8c03d007e2aba2ddc3dd004500a61b98c670ba20df43bf878500522b942dd889f029e28542ed8003006a11322ddc37318ce17441be877f0f0a00a457285bb029e285400180a11b6516ee3bf878500522b943c08c730f0631c435f86c12371133e4188cbc86bf342c2188c9e859b14940bb82d101e6292c09d429d80da336a02ec37306f608ac0a988310d2500a602e87910fa60d7c14e877f0f0a319c1b9837b005208d45cd821d0446348a14ec77f0f0a319c1b9837b005208d43498b9a805300a402e879110c21e043bf878518e615dc633878318e2176c2e8829d08a20e041c78c550d7e46fa14ec77f0f0a1e04639805d0f22054c3e9857702ee319c1bd837310ae01041188b9a805301743c888610f021dfc3c28c730aee319c3c18c710bb6174461585290052315435f829908a2054c1c184ce853318141cc40a18bb617441bd8373006a08c4226883102a500a6050818900ba1e4440c87d30f021dfc3c28c73063615dc0bb8c67142a1e0c63885db06fa0dec1b9836b10ae04ec0808299179200a453180bf000601f417e9235162d00a63c2877f013600ec0148b9a85331b04166829c8053065c066802881431e143bf805d0f22028462a87d30efe1e142ed837b06fa319c0618a630f0231cc2bb81770ba2215c01e829909be1142050c77f0f0a176c1bd837d18ce030c53188610fa61e04639857702ee1e0c63885d10d7e149442b84cf007a0e04050435f8efe1e143c08c7301470c6c2bb809e8143114414c409f82ee04fa02ec77f0f0a05dc3c18c710f8e017454b852d05a203ba02ecc670efe1e142ed837d06f6017453180f5018501763bf87830f0a31c42dd8c5d0a3e21d43ef878118e615dc0bb8c670eea027c1ac82c700ba036c07a8b170b3a17040ae80a50142320a04fc8bf0efe1e1404f8bc90f0631c42dd8c5d0a3e028c43a88250fbe1e04639831b0aee05dc633877506e60dac1b091b701ea1c44375805d01b62c5c2ce83330b82303417e8101247e055c0528c8284b7049400140a38f0a1dfc1af825f04b62d1c5cd877f0f061e146388775236e03d405187148b771dfc3c2809f179222fc412878118e60c6c0bb8c670f0631c43ba85db06fa0dec06e80df162e0174163833906c246dc07a80cd01863154531852504be096c38a8b471736028e30e8c8e813f20943ef87c70f021dfc3c28c73063605dc633878318e21dd42ed837d06f60b3491c8a97189e16ec28f8c5d01ba037c58b805d06720d840ae8069017e298c05187850efe0d6c04f815d01ba2c5a051c77f0f0a1e0c6388c4f0a52) (q (ReplayFast.packedGroup 6 0x137c2658c5884c301743c0877f0f0631d450d802906fa17441bd837706e60f7413086211696080430d9129000600c40a7823110ad09863c0877f1436000c0cecd8500ba1e043bf837306d600c417e8d0d1ac60bd460941398f0a1e0c30680f387b6481a078c61701e1017602e819d18a90286548838a80bb01743c0877f14361e0c1be85db0b920dec1b5813901420f9c0608a6501e609840b880dd01b62f8c3818ad1193202749088cc084c3017409c80a107ce0df43bf87810bb60dec0608a6506d62c6c0358bb3049e1e043bf8b1b027201742ed837b06fa02841f380c114ca01b462883ab18c216743c18c750a3e06741ed837701e603ac0358bb30052126c0bd885b14361dd42e88373036a0a9c50a8bcb0bd212fc06580030dc62b9c2618b9f0626105c01d91fd088e15d462640f38f021dfc3c18c75153214b4168805d027202841f380290bb60dec1be80c114ca126c131817b0c3a1dd40778b170f99028609c87810efe1e0c63a802904c218845a58029033a0dec1bb820300ba0f743bf8781003a29940aa85bd000a1e0c63a801f153214b416891bd01421dd40bd80f30b7e1f32130c19d10b636bc69887810efe0ddc1b982a71b0a0a445e541d98a1a0ed20cec13907aa03b40ce805d10b61e043bf878318ea1e141dc87c10f9218342ff83db0c7e070c0ec8ce119aa00543d1882110760e241c586c31796065c286826110620cda0ecc7850f9217fc3c1805d0c1a18fc1ed87c107720f5407687810efe286c001819d0bb60dec1be81d9018229940c4836b013a1f3c60f8b1b049e01ac5d947cf8386216c3c0877f0f0631d41bb836b196632fc00a87a3104220ec1c4838b08461b0c2678ca317951f263e083d50f021dfc50d8003033a176c1bd837d03b20304532878318ea00a42eb8377080208043028b4b034a068c31080cd19b20e6c04e805519711f061ea87810efe286c001819d0052176c1bd837d03b20304532849b02f6017442d878318ea1dd42eb85c906d618b420087c90756318428f87cf02e2045c09180db024a2b9c609870318da0c343e0809d23fd1f3e302862d07aa1e043bf8a1b000606742ed837b06fa07640608a6510b61e0c63a8029163603ac15d87c1013a01ac5d981b5169606940d18621019a32e402a839a8f9318b402e861b07aa1dfc3c085db06f60df40ec80c114ca216c3c18c7518a20edc06e8517163601b43e0cce119b21c3467143d58f021dfc50d8003033a176c1bd837d03b20304532805d153200240038c3116960f5430d81e1160a1f241d58c2b036a038c62087c08f93176c1bd837d0182039462387c1983e034c068838f191e1f1a1eac77f0f02176c1bd837d03b20304532817b0f0631d429682d101de1f3443e88a7033a001c5a580290936098c3ba83770402187434e419d83b201740ce862d033a14343c0877f06ee0dac1308c9915a20af45f142618d762caa0cec85b192e1e043bf878318ea00a41bd8377192618843868b4b1932080428b819c83b306243c0877f0f0631d4014800502720554130801d00362d2c54c8621059e07640bc852d0ffa03ca130c13900ba0f742de8155000a1e043bf878318ea00a43ba8a6502f609843108b4b003e2a64168852d07a916fe43e88a70d350f5607991bd0f9a21f4453869b014300e43c0877f1436176c2e880a108a22b9c01e8c4c84c31dfc3c08a6502f604e42de8155000a06243c18c7500521dd434e88a31152229441787cb0ffe07645a5801f04c22a620ecc2cf03b104e602e8139053b184c1da41398a1a0172078c6bb2265017614e877f0f02176c1bd837d01e2030453287850f060f5456485fd0b7e183c31e87850efe1e042ed837b06fa03c40608a6507aa2b2414e85fd0f0616fc307863f0c3a0e0409c80290936098c0bd8c750eea175c1b991d70d3a06d411588a317c62e7c45282c700ba23143e5886523d6316429287150d862f2c07784cb153215c40648ae68b7f0a743bf87810bb60dec1be80f10182299456485fd0f0a1e0c1bb81f924550f562ed837b01e2175c1b583d507fe18b4304824f23ad0f5609c877f0f02176c1bd837d01e20304532878318ea00a4618861f07aa3364649809d19710f5614e86050f0a1e0c8b3429d82721dfc3c085db01e21e143c185d707f20a7461883910bfe459a14ec5db0f021dfc2e884511142313209cc7810efe286c09c921f163504e63c0877f1436492c3c0877f053a2b9c01c80290bb60dec1be80f10182299424d82630ba217242428c5102720404083856118d90f4e21f802f00c10a763c0877f14360f4c58d829d00050f4e3c0877f1436487a14ec77f0f02176c1bd837d01e2030453280290b9200bc0288053090a2e7c6268c510cca0a72078c7810efe1e0c63a8029000a03c430f862118622d2c0aa801f003a2a64532817905a214b424d923d0efe1e04014878318ea03c430f8c310c422d2c00e8a65003e176c2eb861d07ee055400283d3007200a424d87810efe1e0c63a8a990a5a0b440bc8a1b0eea03cc3e6887d114e1a6c0508ae7154a00f45cf8c4d032e0e3c06b40a186fa17441b9814f0142000a1e9c03900521dfc3c0878318ea03c430f8c310c422d2c00e8a650936007c54c852d05a205e42ed85d70c3a0fdc0aa800514360df42e885c906e603cc3e488c30f7a02a41e9800301a6) (ReplayFast.packedGroup 6 0x20b61b085c1239e20b2659c21b18cd328e10d91109047208c1b04c9f86c220bc4164c9b82be024a649c61309020eda647c02b015a018a641c20f04fa064a640c1c9036131f632886530c96422a552c031154931ce215838898e313141c5480d8c5a022c3c287830c7e0c544064c6d8d7217e2635d1210fd5319e3f4818e910322042f14c618a86451262cd245074d315689d840e98a30efc626d2470749312e9228388988f1d543344c4189661b62619c15f242d1d0e04587429863054403d4c2b877e0e12611c08b0f061dfc38086ff055213ac54c47b790421eda3dac8710f69307e6ac8d63077e354a60bc70d0de521b642e88a510d9304e0e781b097e3157c21048b9913a22e2469c89d11a52f8e1b9836b05fd2f860e1915897970dcc1b583029767444c8c34bada242200a5d5c21b041d2ea6215914c973f064c3f4c5e324321fa25a1c7830efe00a4635862116852e5e3c28781005231943998c009107178c6cb8883077e1b7646786dc96a7447c0d94b51a20e20ca5a5d21b07192d162a79144965734346d28b178ca2153c20748d1a2322342442c885225d06560e48194960b114c574c2370d21235e3c287830f02235a573c84507512b960af80ea8e8b1cec3a2805c910f221c2f14ae1803a024a568d15b03612b26399873122f1022e04585f100052a960af8098953345cc0d94a919b6e298c6cc4a47a2b606ca445c88b0bc5285644185e291af31bc5a28625185122fe6a48db5055e361a41fc6b10d6a362a402c7470e7a01723ffc7410e6e01723fbc42322951f3e3c0815317ee1cc45f84739885633fa36ec83f07491a1e32a91ac86fb1ac488b408b811601a43fb85ed0f0a1e041be85db0ba20dec1b9836b0c2a1ffc3e78687005e00d42098417017e053c11883030f8e1ce43ef823d100a2ea45598bab0dba291a402c08b00d21ffc01a87e68fbf329c10e8d488e730df403491fb0e7208f45a78b5115d22d345a981131a291ce63c088bf19d9022e3fb87810efe0df42e885c906e60dac39c880511ae00ac01880330116053c65b8d0b060615843ef881905f6369c10e889e8fbf235c01587de91af1ce440287f70f020df42ed85d106f60dcc1b58cd7005e00d42098417017e326c0a78cc70462336c18187c7043a22fe17d889f914220c63988b76900b100c3ff802b0062020404687f70fbe0f4620185d106e60df40a783d10bb611343c287810b920dac1818561113e2014418835f149e2af45f986dd17ed0d7e201854f06bd20c63c287811061201644f85db080617442268781040a20143998bac913f100c2e885c90ac21e0444f835f0a9e228244fc4030ba217242b085db089a215a402c40305f60d7a39cc7f7100a227c0158031006632dc6d3821d0fee1e143bf85d10b920dcc1b586150c221a446a28dab046e0c0c2b087390f92360a44fc5ed0f9d216e1df8388900b216c44f803100561e143fb877f0c221a4411b807f1009228e8c78210900b100c2e8837306fa053c1e885db089a1e042e4836b06061584402885711461cc43a38bf691471e143c08c3b159e30fc36e8a5890af2dac3a38b80900b100c2e885c90ac20dcc1be814f0bb611343c28781100a0d7c17d854f106330045608c050dba294a1afc35f1a29201620185d10b92158432a8781041a201445b888511421014418854f10ad22865b98733172d227e20187fe90b7100c1bd83730ffe00ac11848579a3a44945318d189063153c64f87810bb617442248cff085a054c3988c328fef35ac4188cab0f0a1e042ed85d10b920dec1b982310fee357c22687ff086200c467985610a9e212e61f8c3b0cc62e023fbc6131ab218446b987f70bda179401987cf08a6104c1cb86b10c960ee4424c5e322460e92418c02f00561ffe2f685db0b921ffa3fbc5ed0bb617243fb802f00561ffe3e7861309091fde3048d530bb617441bd837319561fdc6af8449085a35ac11886131ac6354c3c287810bb6175c6ac83f7077e1ff660e8b7b0cc630623fbc5ed00661f3c1b980350bb632ac3048d631aa61e042eb836b0826105c6b58303086a11cc6ac83f7077e305c60e873d17c91f3e3c2877f06f60dac348868b0c2a093a3e6c26f017d1f2615782f70366442410543fd895e09dc06043fb87f617541fe47c1865a1d923ddc49d23bd1c0e252857b0bbd1a763be869c8dc712b405f46d784ae1a6a2dfc6d70b061d8a2dec5fd0f7514862e185c70899133e29885ad093e177a21bc383092210da1eac5c11902057219bc52101dd04fe0bb8317007604fa0aac6b909c2130209bc2d10a5a17045f080ee80bb04dc02e802b02a904de2e885db026e0cdc224805d0066055219bc05d0f021dfc50d837d0ba20dec1b98c4d04622e7c267804115ce48240a741378ba201740aa803106e60df4015814f0bb60dec09b8033066e030c1e8c5db0ba20dec1b98231089a1f1a11dc23b23350cde2fe83f1089a0e5a0cec7fb036104de09b81558f021dfc50d8002826f04dc02e80690f021dfc3c18c7500520df42ed85d70ba20dcc0158031029e2b9c0bb819d0c3e18846188b4b07fe00740028155003e299454c849b05a214b491d80a884c311341ca4137870201743c0877f0f0631d450d802906fa17441b9839d04c230c424b861f0a520f4442488a510ca44a40018cb9006234340a78ae7026e)))) (q (q (ReplayFast.packedGroup 6 0x4d46402820ea64b102c4299324a69f145c1db534d8826000a9a5c8dd233d4d2632a8af6a68f45f40c75345942a21fc315534381c2025a8bbd17708154d066b786ad10914cfe3d18846a67b061c894533b83be06f23dec0a905a214b43de922f168d04a60948002a6731cb43989144a66f108c57b53359b4a36741df8d8ea66721443969116a6631cd439f805ca65f13ac948532d86f60ddc1b9836b197232d41df8cb0a6570efc55d532990ba2392993c21918cd49de93b81ae98970efc6255245a48a0e92625cc4b07494c9635485e2a647054c398840ca6430b64394531f829e0c9c06b531d8b0a0c840a7531b8af2158298cd18b02e14c5e195823099ab0d440b84cd399a633542ef531586964c4e16b82bca6230264049930f84d2030a986c09b008d4c2e428840aa6130ee41da53078f5a21525f0c23d17c14c1610e9232a6070abc0d8530189d64bfe26284bea5fb030403152fb8a860552959c42b25654be677780c51e614bde192826506fd4bd630983b2a5e71c34315470f830a1c3a978c70d0d914bb689881a297c32f8497652ef894e478a976c1a304264442975c43108563aba974c43108563a4a973d1170bc6214442288aea5a7183c96952e59dd20f046e752e39e560f046eb52e181ea035a96fc2a903614b7622e840aa5b7084c0d152d981ea008a96bc3c11be54a3e2a1928ea5ab12841d952d383c206f2968c3cf18e54b3e10e8046a59b17fc0fa83e70c814b2e10e91fea5034a0442a52c98bca0eca963c3f1238146fe8df840ea58b03147f752c38a1a49ca960c2d90e4d4afe23583df07654af630a81bd0c721a3a457c45d115d1e2e3c587eca3d7086c8f548af915e0e9295dc5eb2573137c1cc52b788564ad688b85e310a21fcc959c40d255b150c95652b189be4702957c4eb074d4ab626084c507194aae26e8398a55317f41ed8396a54f114c90552a589b61302461c3b911854a8e320863d25430b8c393529f89be0e6a94ec89511014a6e29884bea533137425f5297a26a0e220f4c60f03d14a5610e8e80a527178c22e8ae683d307a415981bea52321141d351cb879a472a0f2c60f048a07940de528f85ce2292946c7b510114a2e393863ea3d7445c8f58880a5130e2402392878f5a20ea942c3b7076a4a0e22983b9231d4a063c7820ca4ff071c0c7527d893a0e5a939c60d24e549ee3f28360a4f3150c2075277a212083293ac23d036521d642e8874a4e70f6c1da5271844a0e9a937c4c5073549b62158af6a4d7486c63952698a661c9a933c2910325499615e82d701c9498e0e79158a4c30ee42628398a4bf445c11e911b041949761df83a6a4b708f4106525781ea009a92ac3c7074d49363028213249a494e0e181a2a4a3070c0df524d884619941cb83b90c51490e1e78deea483077c0cf523f8e1a1b2a89ec45d227a102a91ec3b9074d48ee018815f012148de460869ca46b114c57b52318c0a069a90fc43115ed48662a080d6a40f185412281db0379480e222839aa40310c48ffc09d008d47be10d91eea3fb0f041d351fb894247ea461c8c3076547ee13a91e2a3df07540c751eba236454c89951df838606f28ebc7ab1011473e12581bca37307040df8237038646e28e4c237041946fe22983b2a37308348dbd15d031d46d611b86970d1d46b63f888092265465e215918fa282102a8b5c835111219ba8b3c78f2267063c106912f838608dc0de4bf18e1a285445a86f294971d4c34b866891bf1a5c34548d98c0a0e6a467c21d086219ba465c1852421230e229840a916f11741d3913b081522be20583b91157108c1cb48a5805a0504098489d8862102a44bc45d0751223e0bb91fc826f05e409b479386261e4a43ec56b232d0b362b882cc90e305dc525470781161c1a417c08b22d5208601a8bf08daf1df436b433782f20cda21bc56d086d1c563bd87148e271dec389413d82ee04f209dc17702751c463bd8710815705ec05540a782f6029a077c17901dd1d763bc875c8d371df434d4811905e20423edc82f0fb51f9643e87e4902f208440b47ad90421eb23d1c8210f451eae43887aa8f4321c43d0485d914a2172407c8a5101d21ae461886a90c7230c43147c591b21f12063c8df018d21be46f886e911b22744574889916e225a3d4c8b70f5121fe467888e8f3b233c3ce4879919622aa43bc8cb1119178e44485e28b8321fc2e0487590f21702439c8770b8120ae43a85c0905321cc2e0436190560d823e1c82906c1031e3e180c68f8b1f1406351258f0a022c3bf868a82af05d40ab415982ea05620adc17502b502a60bd80a882bb05d40ae47bb8b4e1eea2dfc7810b7d1f063c087c08f9b060c3e646e383061b8a891c18523dd447e18f91ec973705ec5cd51198efa48da323c08b0c8d362e04591d69a9f022c8994d318a6e47aa68ec17f240533fe0be920099f70b6c8da40c38306030a05ec183017902ee0c180ba8183060c06040bf830602fa0a7c17f029d338e32a840c8373061c0dc41bd830e06f2395c7830e5506fe0c381be8383061c0e041bb830e06ea394c7830e511c9e3c187268e4b1e0c39247238f061c8a0d1c185034506960c281a4833f06140cf41a1830a06820d3c185034d05c60be81708ee71dfc3b947658f021d923b1c7810ec51d863c087608ebf1e043af43fd83060ff2663c32b2391) (q (ReplayFast.packedGroup 6 0x77c013425d9116178c3c78853160905661dc87830f02097401485730c96209c39987310e5a1d643ad875502b210dc24887d1229649646d447d18f0a176c2e88447110244d461d802901161e0c3bf84c5096e12cc37f8c390dce0e346cc4491873213a48a58da8886f00a43c287830bb617442e48c631812310c2b08121024e11340808ae3162600e41a085a3060304f446b87d082b3209c12e80290e661e143c1815917c630220acc82704ba00a439885d10b920dcc1b58159020215841808b9682b30ee412e8423104e15cc1cb87550c9600a43c1878102b2167c3b48bd313de10ac24884371b5127be01493391b1d12462b983b904ba108c4138667072e00a439c872d0c9610ac21a8cb7173e00b48878d2e82b315cc1dc8423104e0e5c39c8a610a5212443ac8775105605648ce89ee94c331e42158c7a8e731ce468549ef877209742b98029104e1cc43ac875b13de1d5430e808b0f061e04530842b266a36a435c86d909660ed2530c02901161e143c187810efe363c6cb84310d721b6409e84b30dfe2b643738bd293df108c3c28adb072e04f421a84311b1d05662b988270eb214a43ba849110521e943cb875504ba27bc413825d00521cc43c28a6102320484585834102b129862118573104e1d5412e80290e621ccc1dc87850f061e045cb839717a61b9c5ff84b909661b645fe83831b2d27be46388e700521b943888359233d235e3d28158904f1e043c2825d142618742b983b911ae209c2ed85d106f60dcc1b58a6118160c0c5989211046211345cc89ef18892cc61dc808b03b129863c0878504ba022c30e85730772209c32585d10b921ffc402888118ca22542b086690cd607641dc88d713df1e143c08a13242248243c087830f0a31bc01485db06f60dac6c580bf049e29840da803f17ba1ba466048278f021e14509864b0772022c3c1877f0bb6175c2e885c901e21aec37f85f917c6302c3ff88051102319444a84b30cd20e646298383266a36342189165265a44ac669457384ba1e143c08573104e31944028be31815209e3c087830f0a09742b98c6f0052209c6da870d0dce36cc62d86b91881209e1dc808b0f061dfc07886bb1b421bfc1df84b3073236522b9cda704ba00a41e58d6a886f0a3435b86da87971cb439986510f0a1dfc99c888b08a61e3c4f7425d904e10dc598825d0d6a361a12ec827077210dc5988d6b18fe194424b808b0eea178c4298c11084615cc9a8825d0d36229c8c48da1072e36541e587970a9646fa8c4c3b9077e4dea608c65117eb178c429888b0f1e31d2598c61f0cc61d543308b3118221ccc5a4837306d60bfc3c185db0ba22fd453184469823176c2e88153088e298c5a4d3511add2cc63c1877f06e60dac3ff872d05fe304242cc6b101e236d221bc8270c3e0ee43c187810bb617445a48b31086e19946248447073213142ed85d10f021e0c62484470702194453188591522222c440911710f21e3c42886c71ade31d632887850efe102c6718453100a27be8c4869090b3022c3c187810efe0dcc1b586bb13de1bfa21bc7830f02187c50b88270ca20ee4045877f26fa10dc6da80f10d7636842fc86ff077e13ac6ca83972256108c89e8cda886f0ee430f882716924df401c8b3104ba1e0c3c0877f18ea194424b85db0ba21ac43b488870d36223445384371892111c1cc8a63098a1b1c6d9443790b231fc3ba84370d8e36cc5318d95079610a43cb537d8f061e042ed85d1089a32f49be8c48a6f70e5c6ca4b318f061e045ce8b3126f54df61cb842d1b294dee3c1878106f60dcc1168d6b032e4d4435486ad0db636ca598c7830f021944045877f0bb617445988c490cde111c44483810732445c3549331152231a425986fe9663108c21583970f021e0c5ce837b06e62cc41168d5326a2065c356818d1b2d4d463288c579116445c3c7885126a22c163c2877f041a2c142074b318ca213145988d970d5a1b1c61ec87911012cc63c08783173a0dec1b98b3118d212dc36d8c0f832e08b2598c65126622014445878f041e354a413c61f0772187404587830f02176c2e8837306d62cc499a8d8f088e0f3c64883b5104e31241c18c5713df12cc634880505fe303a413cda70f061e0433187550cc22e146d489ef02a61cc461e84b3104e0632598d37b1662369c325861f0772221c4468399098a1b1c2748da896631ab4598537b9b4e1d54598537985ee08426c4c6ad1b114dde0e481ae96930ee43c1878111ae188c30f8b48a6eb077c0d1537390820e929b8c6ab0bc54a0689a8800a22319548885183a4360e12599c65516652d0e0e4818f230606ba5a0d17511252cce940840a9663298c6d44825966220944028b4296631e143c18781166220143988c0b181e18845994b318f022e5c9b8862116821ccc59853718f061e04634873318052a463568a90a6df194457b536d874a35629b5c7810efe2f9c613873318492a463588a90a6d3022c3c2877f06f60dac127847b0d154d9e04587830efe4abc37f5365877e2122377c70d0ddd489e9138388a6c7022c3c2877f08e61a2a9b0c8d3100d362635a8d88982f1aac60b51b7a36e083a9a9c18f0fe24d4c3f6535f980e4ce4602535d90a610329adc01d0181446688c8c0d17354d662629357a4360e2a5d8cbb110114d5637888b9110d4d4e429911b081e) (ReplayFast.packedGroup 6 0x18041168d6f0eaa2cec2b0830319e6153c632866511412cee1b9837b0c0a08b45a448ab8ca2153c356914a90971e143c0884a846b2cec11a8c0f0c0222ac6d98431197d22ae35688ab1ad612449a848ab981e17f421888ab197108d659d86930bb617442268c1106e60dec11a878109222e1a608c6510d26176c2e8844d02a61cb460d4b3b8d26176c2e8844d0bce1e143bf808b0d16114c30286030bfe303c0a98c11183236cc6d7864d167630763968af69833306460886930bb617442268605181e2cec0a9872d183930a63268af6983b1dfc2f3808b0f0a1a2c229936e9833181460785ff0efe179c04587850d16114c6d6864d0d5a2bda608c605181e17fc30186930bb617442268781033230446d68daf19721d545c3821d1ac530463028c0f0d26304463e86ad1835303e1bd837706e60dac6078431183232c260dc77f0bce022c3c292350d1530662158c0e9823070c30186050bce1e143bf808b0d1a08dc34584531b66365c326842b0816213c4269107226a4b4464b81df035e352a607cd95085a32f2604c42b15752ffe3f4819097fb10b457b4bf79b66086c6b74715859e1c525f4d12919712f768e68872977747ac6a94b9981e236aa5bdd2a7081d2d5643b888096771e143c18781188a2cec3108c48969300b40a08064966f10ac1c487f30c9a178a598d29d0cdd2c4e311818e955f2abc6d64b059b6a086c69c4ad9911219b2418c78106f60dcc1b5841f006a00bc1818231114220144184a618052198402e49ef838e067246bc5eb000522de01a855f083d227e108928d00f5209e17d8d15043633a2349c5e70d264492383c02f087e1072349c5eb0f0a1e042ed85d106f60dcc1b586930a1a0bfc0018035006600bc20984170fce1c1c05f91ed029e1f1c44f84910c0a1f9c1b9836b05fe1e143c0882718161cc460048278fce0dcc1b582ff0f02124445185ff1b5a36846ca90ff077e209a451c6650cc62fda413c7e706e60dac17f87850f022fa45f68be50cc234540628d868d2717ac2f484c3082e000a1c2c4e1097d09760ac861d0bb6175c1c288d704ba209c34988a314c222dc211839713de0ffc3c2877f0d220dec1b5824f0c9a1ab456c845d10912b6666693510426086c9ba8cc8916f1dfc3c28691046e193456c8ae3116e3332571c45d22ed2b663bf87850d2208dc326861d049622dc1bd837706e60dac6a086ad0eaa445c8ac88890386441496d866e94c3228c349825d070a235c32681590c3a176c2e48453090a27bc211917693df00ac2ed85d706f60dcc1cb83ff015a018c887822c9147097441388d7070a228c6ac864d0d5a28549a8887f0436493469648a39ab2209c1c288d70c9a1ab45fa4693904e097446b838502b2176c2e8844d0d26114c451864d22ee22ae2188cab0c9a22aa349c64d0f0a1dfc34882370d2610c465588ab8d5a28549a8887f249a1242349c64d0c3a176c2eb869307fe22ac65588b78d5a445c8a5911b100a0842455c64d0eaa0dec1b982310f0a1e0c3c0837706d631245c38c450c42087424893750d5a45646a048a386f60dcc11887811ab232d410e84310eaa2e1a413c38511ae19349118159104e18742ed85d711460ffc1c2922304ba235c3268423086232fc6d18d89222e28544289121115e338401580ad00c6084c5a448a3a44609741c288d70c9a056445588279ade2fd46b78da3104e114c8bb48278f0a1dfc34882370ffe4cc4451425d870a235c326922302b2187404587830efe176c2eb85d1088e0fdc12e84eb104e365c215815318361b9c6db91dd0dfe114c99248278bb6174422385d70c3a0fdc04587830efe1a4c21588271aa622dc35486ab0dfe2f4a45bc64d18ad09760ac88d70bb6174422385d70c3a0fdc9118385116e1a4c2158d8d1aa6209c4f7825c904f1e143c0882693df1abc6bc425d8c9a285412e9121080a0e82349c7850f061e041bd83731832307460d87d10d8218845bd8693177522de2eb85db0c3a0fdc326837b06e6368c6cb842b13aa1f4445b8b7b19c244a411848d7a4460e140ac8db311ae35ac32a8da1074e448450a86af1b0d235e2eb85db0c3a235c1fb92231b660e146b5815901161e0c3c0877f09d627bc37f8db50e1a30bc1e58c2c93df35ac3c1837306d61aec6da82ff1b0e1c3417b8bea91af488c6d9838502b2361c35788d709d6176c2e885c909be12fc1cd91db0bee484422648d79ad619549388da0904f19943338c288fa31e143c08c190cc63072349cc0f166d0e163e88dab16aa05646af8da70c9e1f446d587830f020dec1b98a15110e21fc44683851b521d5438686c90c560a340e181a5045a34bc10d8b9c870b05646ce87d11b56369c6af864f142a448443f869308a6209c3c2877f0d2227bc2f187f3222e446c3c187810db2131446b805d0cc20e145318d8e91af08dc6d58d9d11ae357c6d3864f0f061e042ed85d104220834399866514c6111c62449ef8052189c46bc6e7074d209e04587850efe209a3e8c69308a636740ac808b0f0a1dfc3e89367104f17cc34547d19abe369c327808b0f0a1e0c3bf8847224245d450a86a90e020aa43e88d4515d206ca3e8c78301161dfc3548c948eb71b646388d8e8d2705646af8d9d1b4e193c1d29121142a1ad46c145738116482a248c6930922348c10e8ca48923086c1118caa886f))) (q (ReplayFast.packedGroup 6 0x8d412e875b046e15a43238d631b3e36b45578b3326a210ac3548c231521191e11a808b0f0a1e0c31f882f038636846ac8d2d0c9a086c9a945698efe02341b5808b0f0a114c34585f50c9208dc11a825d0ba217241b982ff0e86191c2b492090ac1191e6b18aaf1b0a1f246d8456986e60dec116808d03521d6c11a808b0f0a1e0c3c087750bb617441bb863f0c7a0f440fc864707e2111c6478c0f092228fc5478b8102a62dac5c28b87170605ec24782630a5a0b442c98569066a0c3c41643d1846a022c3c2878306f60ddc31f863d003a07e218ac031221d02363ef82350f0a022c3c18b8d0c7a18fc2ed85c9062a12141bd8373011a061c316824b0cb208b4894923b0bb61744226875b0f0217241b9836b060615840a787c710ae0d7c450408d846a1e140458783171a18f431f85db0b920c54242875b06f60ddc1b9836b1a822b240c286592252000c118808d00620f423efcb8d0bb6172418a84850eb60dec1bb837306d62e3c6a08c570fbd2e3e0c3862d225212425c6c5db0b920c54242823504ba351c6b18dad030e2e3410e8be8971b08d412e85db0b9212143ad8d63030e114c574868705ee3612574cdad0eb610c45f44315846a097418a8d4715d230245c6823504ba36b46b1875b0bb6175c2e8837b06e6111c1fb8d9308562dfc5998c15046208dc1c891471b152e366048ae9030e08d412e8dad1ac61d6c3c287810bb617441bd8373173208b45c78b8d0cc22dfc599844d046e44a46c54c09846a09746cf875b0f0a1dfc22e8691049633625cccae9030e08d412e8d9f1ac61d6c045837b06e62e649ba933b046208dc894921119b2343422e8c38973308d412e8d9f1ac61d6c2ed85d70ba20ffc1cb8423089a44a466c8d8b08ba08dc5994ae9830e08d412e8dad1b3e358c3ad821d197244a49088cd91b16343422e823718710c563ad837b06ee0dcc1b583151a822b240c28ae90fbe44a46044ae9862a0dac1bd8b99062a1d6c6a48ae90862329c1b5837706e60dec6a08c57959230460c2912895d30c543c2875b06d60ddc1b9837b1a822b240c2877f18122ba43ad8655041a20244298ce30a9e48246764c0986d60dec5cc4ac99a9208d43c2808b0f0618f41dc863f03860dec1bb8d1f03f2086c1f88c091a850c5611a878501161e0c31e83b90c7e1d6c3bf83150c5a20343489125046e092c0da864915923564666845d14c64d02564c5db06f603041b9822d030e1d6c56484911822086c6d08cdb08ba2b8c61c8423241d30463ad8c11187248446744ac986e60dec116875b18ae1e043bf8b9115922e3a62bc75b011646e4608cd2d08ba33225ccc24f1b151d6e3ad8235182209746d2880d253e1d6c11a8c1104ba369418a8c910c5a34bc3c2808b0f0618f41dc863f0386369c6af821b031e1fac3ce80130fda222488d864f0bb61744211844d0cda00e424d82630d3a229c5e480a700d247246c5475b9822369c0458d5f0c9e315c0de81c317321d6c6d2862d196634ba3adc7850efe022c62b868d046a05645cc85f3182206f40e18da71abe193c44088770c561d6c6a78daa8eb7178c3f9823502b21e0c3c0870d1b521b642748783046a1e043ad4c579abe2e6411b8da70c9e360c617c2f7223930466178c11090215ca5ccc6b1173130be61782371822351411a808b0f0a1e0c2e885c91b3a09746d2863f0c7a20bc0e183b908a606bc89287f90be617d442283a709d6130c32c8561188300c464d4c2f9a8a369c11a808b0f0a1e0c3bf8c2f1b3a09746af8da50c9e18fc31e81c307721a3434885f308a60e94423884522ea06c415487011b5630ee35885e2985f30443c2877f23e519668948658982335146d38cd71abe193c6c182f70d6a2eca349cc05020a2b7a11ac2350d2617a46088dab1a9e1a4c11a8c111b56179c3c2877f01161a3411b868b08a617a42ed85c9090a36748a48c231a89304634982351b4e192c35891130d2608d43bf85e701161e146af8da70c961a3411b8211041a0bec10e8d0b183632da59dd11b06f908d62f387850efe022c34682370d16114c6088655046a108c59d4235982219542f3877f01161e1434584530d1a08dc11a8b3b881621543c78211100a1ffc8a54235982208d42f387850efe022c34682370d16114c3498c3916761804617877f0bce022c3c2868b08a61a3411b8c11187208d460d8d1496771dfc2f3808b0f0a1a2c229868d046e304461c82350bd62cec2fe8c530efe179c04587850d16114c3468237182230e411a8693185f17ac61d4b3b8efe179c04587850d16114c3468237182230e461782350c0e2cec68a8ce91a32086c35693509873153c17d917a985f304432a85e70efe022c3c2868b08a61a3411b82350bd618143018c2f1872310462191790a9e314e9088d1498870bdc6c34c418bce1dfc04587850d16114c3468237182208d461786550f0210ac5308d9715921ab46208c650cca4d42620c2350d2617ac2a78c3ba4221ce261cc6550bce1dfc04587850d16114c3468237081621543c7821105ce201460c4c2f8d2617ac2e885c924221582608c2351822306e01688d6982330446b586930bb617442e4837306d633cc2b083030a9e306422386011ade1ab48a64c198f02054c61f87330f9d30466b582350d261e143c085d10b920dec1b9836b084610ac5308d530c0a) (q (ReplayFast.packedGroup 6 0x176c1bd935a8e87041c5634739811a08d404587850efe195c34685f9030e4da234fc64722391a1e3f988b08cb31b3491288b28c8f1d0c41f45c98d3e0e2a2b9c1b523710e1e9538af686ef25b44b4866312a50d7e10e8686860701b40358b3284bb02b401141598cc2198c5ad4153827a2e6c09cc7950fad03c65308152811b1d6c12e838708560ddc18185db0ba202340ac8139088e1e041bd8373045a0d7c5c3857301e22c122b9c377011a03c46b9438786ee056404681390b910dde3c18785011608d40ac863f06f618f404683e706ee0c0c0fc825d02721d6c32886b1070e2eec695438782b21d6c323825c86bf056418187830f0a022c11a837b0c7a02343ad825d08561d541af85db0ba204e422381530e620ee4328878106e608b442586b90db213142598387076e20d4229930a86bf08d43c2808b0f0618f41dc863f038634dc5fb8aba860709740ac862d060615cc1af81590eb6191e35882350f0a022c3c1863d07722cda1afc6b10f061e14045823502b218fc0e1863d011a04e43ad86510f021dfc6cb8d430eaa017450a9159220e08dc0d886910dda1ba41af457382b2023409c85730b9303c46cc45738eb6056430e808d027208d43c2808b0f0618f431f81c30772176c2e8844704ba15cc0468159046a1e1404587830c7a0f9c0788c988ae710ac3288c73106620d43ce8851002a004c99187850f061e046228573189115a6168852d0ad115ce168852d0936098c2b4c71306fb1a7446088c4860708d4911425d8eb60564046813910b208d43c2808b0f0618f40788d6b1b6a365463f83b90c7e070c30e86510f02445c2f18a1511024d4488d88510fe6441c8a98c7507161094262825d0c5a34d410a821703220a340c68db30d8a1b0c149805d18de1dac8cd425d8386352445f81b082b30c0c6b58303011a03c46b9837d0606097411a81590eb619443c187810d6235bc53186b90db2354c262842b23050f460e781ae86fb0c0c04680f104ba08d40ac875b0ca21ab43aa8d730e1a2854443887f111a18ac97881c3051a06943c1878106f60dcc1168d2303162e721afc3ab18bd0c0e12e875b06be150c1be9331100a153c11a81590ca20f4488b8a152236214443f820f0ad20c0c41281c30c52314c3328c748ad30d7c2ed85d1089a023411a8a970ad20dec0618373046212440d3839b0ae6033c3e3457386e6176c2e8844d100a0dac39882ff0f0a1e0452a8c0b007e228c65e456986e620142a1836b05fe1f3a1e8c35f26621d6c32883d1181e2fd21e8c5db0ba2111c12e835f0a860df4402875b0a9e0c0c3e792110e723452181c37306d60c0a1bec37b06ee0dcc1b58185030e0bfc0fd882486bf09743ad8651011a022c2e885c906be1584078837d07a21ac488b885116f50f46211875b0ca2023411a8db5086210ac5e98cc115222a5c9088881193206148a991ef1a710df604680f10eb6194441f914a86bf1d6c32887810bb617441be844706be10340a99333187d0d7e12e875b06fa303c11a815917c620949b585d70bb6100400e8b97011a03c42e8844707a20614908857306be10ac3328a9126a10d7e046875b10b215a41af45738efe2984603856985f634521e8cc0f046a1dfc1bd8373045a47dc9118d8926a2209c1af8c0686fb08d41be83cb88464a7a1bec37b06e60dac1e8837d0796212c60c89eb060608c21e5c25d07a215a41c783ca8ad308d40ac875b0ca202340458781076630942298c1c87971d6c32883cb22950c0e9088302879708d43c1878107950f4611a825d02b21d6c32887830f021dfc0a98c27071e452c1e5c6a90db236221bec08d0eb62164621835f8ca2445c1e591950ea10c5688b91952236083c333875084bb09742298573011909766d6875b0ca21e041b9836b04ba102c2078b2b14c210c440287311972484417f89d084bb21443ad8651011a03c41be408d8eb608d404587850f061dfc12e83151ac6367c32a808d046e1a3434885f308a60d7c427885122420ea427586ff06fb0df46d8435f8f0a023411b877f046a097418a8d630d22114c3ad86550ad20f440c28ae908150236046823504ba0c543ad8d630caa0d7c3c786470d52222a1afc23504ba0c543ad8d630caa08441af87ff0f19191e04587830efe200c3c7910703660aa43808db10d62222a1afc75b046a097418a8d630ad20f440c28ae918e90c562b483d1011a1d6c11a808b0f0a1e0c3bf85d10b9218fc31e831503860ee45e585610c8e08dc1af84530d1619242f98659035e1fe442283a70fbf13ac26147c985f6084232cc7811b42356468182fb0a9e30141088b97101219849ae46478f0a1dfc32c835f8eb615a41e88315046a1e1404587830c7a0ee432385d10b9215841af88410caa2f2c3c0877f0f920bec2a7935e8f930e94681435f8eb615a41e88315046a1e1404587830c7a0ee43238655030a2144205840f22520d7a323cd591ad633cc1d2864d0a9e31522b4c08d03521e143bf85db0b920dec1b58c5c87a30dcc1bd822d011a06a411a825d0eb6022c3c287830bb617441bb80690ad2191c31f863d07a207e400283f1088e323c6078491169e28fc5c1825709361dd634e8c0d0151191e2b4823504ba1e143bf8d63155e191c32cc4530d21191e11a825d1ac61d6c04587850efe1a349a885f50ffe2ba43434569811a) (ReplayFast.packedGroup 6 0x30de68083c1190d309e38b86da984b1d543568b309847338c32a913e983f05f40c080e4983b1c5c3214c198426064a60ac2db05a606fa5f4c3cf0e1a0e2c5f4862a981f0f9c1d942338042009c25687cc845f08bc1b78232981710b49444c0986ea0db41698231033d301e01380210a6212b4045469d84c6126c34e4bf7968e46ec0544bf5884a10a44394bf385aa099c0da820097df14dc29783b497db14141db4227844e08a402e45bf865216fa5f4c7f311212f96019847508392f8e35392d523c52f4e30a91ce9797195c23d841c97770adc0e04bad8176076c13781a2889f18540ef93752676481c0d28249089e00a25ccc4ad01812e5e30781be971f077c2ff860f25a606949ba8b8d837e0d2c1698028970b18140d24b838f664dca227cb7b05ba0b5c22781a496f70084371843696f310041da4b778b0e1d925bac3550b6e05c25a0c57d0ec92cae92082d3107d2c1658281bc8e8b18543a24b058bca068a574c1e10bfe0b7c0d24ac98c062912437c5a90ee51546414886f0aa12b1e1a78772955f1a2c34a826b23c52a5e2d2808b0a6214bc14c4a918c0a236420f83970a6e169c2bc849f01151f9e2d287e6951f12a40614a63885a0e22530c5b119a928fe3aa86cc91ab1e74419838a8f5f45443d748cd83e2069245fc3cf0711228e04e80129143077c42548838c2a092c0e04859a1560f0485048578b02022a425c1a3064a069241fd37503be113e2f281be8897113c2e7844a90634bac759482f8f4620ea413c3c10711209630d81c0901b169c2d684c2900b07ac0de47e78a620dca3e8c5b50b6e1a523e7c1e10c1e190a3c2c3ab09091e0e0c1818103be00823c0c617269d1dfe1df8629074a2114448475b8b5a022a3a2c68d0d2a47ec0de47398856102a381d10722420e9c37581b08d3f1a2c043868c8d331be496046778a661ca2323c50f0d7612fa0ebc699193e0ab40eb462f8b5e0d3c37e87728c5b193c10645df84ee030a2edc1cf0c562d040d845d78a6214fc07445d18ba219d433b85f88ba318bc8f1457382920342267c21d259e475c10644918a821caa1c8c5f10bd618fa1bfc57b0b0213021bdc06500c209bc060402980524bda1b9c0290e050dae01484ce860f00a48f34305805247a211ac02923e1023601491d2811700a42ef405d80520dfa02dc30506c60c1a014c739011600a435d8d7280531ce42f9808d26c6022c6ac912500b600a43a2880508a6191c3c187810d7235bc3f38755142a157c02e912118d21b9c1d4408b87220dcc1bd808d0e7217cc3c2877f01161a349b4836b0c5a08b4892847b046a1e0c31e863f0eb64d8c4068029104e124401a8c4e87231ce411a878501161e0c1b5863d077202342f9877f0d1a4da431680290e8a08dc892845326c60834401912107220e9469643918e7217cc3c2877f01161a340148745011a4da43c1823506d615cc31f436b80520bdc02d8745011a1ce42f987850efe022c3469369046e449422993630c8e08d46c28d7f142a445c890911b074a08341e382130436322c9ba8d2880b71f3c014c3910c96191c1b9836b142a445c890911b05fe0e44325805b0052023439c85f30f0a1dfc045868d26d208dc89293630f020dec1b98c0b0e6230042088bf30cce2dd4105822d0ba218b44128c1e80b71ce42f987850efe022c3468237011a44942299363046a1e0c02d863d0772175c6b58da10ca608445d683a48baf192c11a878501161e0c02d863d07721ce42f9877f0d1a08dc3238a15222e448488d82110ba3023439c85f3224a114c9b1936c80b7016c04687390be6449422993630c8e08d41c8864b0ba2358c6918d59142a22048909153074a0ee460f8623072e10fc248818e8ba30e4432587390be61e143bf808b0d1a08dc34f43918e7217cc3c2877f01161a3411b86470721016e39c85f30f0a1dfc045868d046e191c02d83919ad603c6329911c80b7023439c85f30f0a1dfc045868d26d218b49b182350bb6175c07882130cc619942e883f700b61f449ba83908ba3023439c85f30f0a1dfc045868d26d218b489293630bee08d42ed85d726ea0ffc9a6839681e303c432587390be602343c0837b06e60dac41785d1104a150c418843f04620bfc5bb45d1811a1ce42f987850efe022c34693690c5a08dc892845326c6191c02d88310a861d4446688d522421e3c1058d59183e0e9202dc5d70bb6023439c85f30f0a1dfc045868d26d218b49b183f7046a1e042e8837306d6114402d839105fe2fb202dd37503be016c012482f81e2192c04687390be61e143bf808b0d1a4da43168237224a11ec9b186470bb6175c1b9836b0e6219843aa882507ee20bc17f9117107e446c3dd820b183e2f9a41fc37306d61ce417f85d70bb602342f987850efe022c34693690c5a4d8c1fb82a5186e0e445f2482f8e7217cc0469363224a114c3238da3110636ba412c08d0e7217cc89288251062105c8874825811a1ce42f9912508f64d8c3c0837b06e60dac3dd843f04620bfc45040f18c96023439c85f30f0a1dfc045868d26d218b41bd837306d601740788663104a10fc11882ff16f120962eb85db0e7217cc046936307ee1e143bf808b0d1a08dc323837306d6445c17f911b17de082c60f47ff827204f23e7cc431ad51f1e211878d88a610723b5cc3d0d911a4e3498b0e8eb7))))) (q (q (q (ReplayFast.packedGroup 6 0x33c432782b10bb217741878cc3187e340461b83f9104e2b2c41a88890cde19b42bb8153061a2f9a187c17f030201ac10688090fe62df41c640ab82fa05fc09780e71a220de41b8875704621a4c02a8039045a33c432782b106d200143c18ceb118a330c127806b24b6200444a866f0cda098c24d80ab103e2ad45d3830f0aee1ffa40fc17d02fe04bc0738d1119e2193c1bc83710eae08c4116878319d61a4c02a88c51986496c40088950cde001401c82b10e7a207a462c17f03060f4c2ec85dd030230fc12e802103ea0fda40fcceb19e2193c0bf837906d2330c127806b230e2acc400856b112a19bc336831b04c6126c09e813901551d5e349817d02fe04bc07382b1103e1d5c4ba88c5198601b49a68b6c918b25d48c5481f903e00cc4c08002903f2604661806d269a2e2a3abc17d02fe04bc0738d1119e2193c3ab8cc30e7a1d648c6820c8eb3060c0be823708f6025a3abc0e702fa05fc0978cf105623444327806b041a200444a87438e7a19ba37ec1f503451a4e073817d02fe04bc158837106f21a4c1188b8116d60dc42e987650e7a2e1a349ccf1188a00ac0178cc30606341a342c1af19d51a0e2fd87170c791a062fd87170c7d13d60e4932a86bb192c61242b182fa05fc09780e71a220ac43aa8d1706ba198c2e5837106f20da4341868115f6251c5758aef0e6213d458146818b9605f41b8837906d21cf4399895115da2bc458884f58ee61a1434084f48d0705f40bf812f01ce344415887551a2e0d7433185cb03060dc41bc83690d261cf43998a3712a22bb458885490ee61a0c583469382fa05fc09780e71a220ac43aa8d1706ba198c2e5818306e20de41b48afb146a251c57587310a922c0c57c87730d071a0c33f84f58d6e17e4301822c856305f40bf812f01ce344432585d306e21d941ae84f518ee2c3c580856b0e8e0c343a48b1b05621a4c1778cf68d2705f40c18a3904c605cc1b087d9027a00ec01e8b30856306040be8a8d058a0b4457a82b11631152611b818302fa114c2a4435d81ce05f40bf812f03060dc42e987650d261bf45878b0114721d1c58d867b0cf20d742a48af28dfb0de42ee817d0ba60dc43b280e702fe04bc34991e31a22172c1b487551a2e1d0c57d89470e621bf458147438b9605f41b4873d0e66254458886fd8ee619c43ee469395fa2c2c39e8b1486bb05f433c835d161115363ec813a8a93025c2a444f582fe05f41b885d309ea1d94551454980de330a27ac17d02fe2a7c39e8a9c86bb0dc42e9876486b3172c1b482ed8dea1dca158c5cb06d21bdc3b941079046207c15840e78b9605f41b481810d261dcc08386f70dea039a086c87310d613d2083c6930ba60dc43b2817d02fe0bb40838113021a1cf455141078b960da43b986e5030605fc462835906ba1bf40838a2b0936123c5618679157d0d761ae852d05a2174c1b887650e861de42a68549030605cc0bf85dd06f22f743cb861d118e478c3888757105a1d640838a2b04c62b0a3acc18302fa28d41318afc86b3174c1b887650e860d742e583690ee61b943ac8358918b05f40bf8aff020e2b123a1c17d02fe1d0a3acc18302fe1bf4083833d14562acc24d867b15851bf60c1817d146a126c2478afd0cf22be21aec17d02fe0604536810715090d661ad835906ba15342a4817d02e605fc2ee83790a5a2f743cb861d118e229c8f187110eaa1a6c57e810715850bb62e583690d261dcc37285d306e21d940c185dd06f2060437e91e311920bb45298c051526300c60082d10a5a098c24d875905e7488407742ed830605f40b982ed05e632e40828b0d161e28dc4628b0a9193060c0b9817f03022b0456f8add145e29dc56d82ed05e623163bc82d10a5a098c24d8c9f0eb3232445487110eaa1a6a37ec5cb06d21a4c3b986e50ba60dc43b2817d02fe18745fd82f905da0bcc3ac86fd15ba041458646fd99721b940c1817302fe1dec168852d0e2622f446288c9103e230464f8cbd17ba32fc08285a10b3a28bc5698ad70562095434486fd156132fe0c1817d146e1a7412a8b0b0cf62bc265ec18302fa32f40828a370d3a123c5858679160d32f60c1817f145e1a742478adb0cf22b4a3acc2fb0ba60dc43b2817d02fe32f456f87591acd32f60828577161d32e60be817f03022a240828a7697bb1dec168852d17ba1c4a5fdc18302fa05cc0bf818115f6294c6028ac11526300c3bc857705a214b438988c5118e230434e8c010cf22fec2d0848f0f2d206631b91e28d2705f40bf88190ba60dc43b28693197205f457d817f02062b02349c17d02fe1d1c3998692997305f40bf87310e871d0c5804cb79a0e32742188d10996b1acc357901c996708640c74b7999362de2658c3bf24e132ae2bf814e994f009c0604bab8c9e2eaa652c2bb1105326e1da849f076d326632e86cc992f1f3425184af0d21325692383a29923107c24e8420991f15ec2264c8b843a10c46114c7f90fe1faa63dc605253d31e61ee83b498eb131406c4c6f845e25e2634c5b70ee52a5e2bd8299094a2a5a632c8210abe17cc2614a318b8a171c1db8a310761318e1c484070749317e26891c098bb135462dc4fd0979315e32b842098a7161c3af4c4f8c1a0f6c2fe86409893088c0c74c45830605fc0304c438772070c3214c3f830605f423ac47501252aee1e081c71575) (q (ReplayFast.packedGroup 6 0x377a683c14101a5340e2158de09a031a1c3654cfd82e2039267bc325045933ce1538cf1864e034a676c0df01a5339e1e78ce699d7486c2ee4ce783aa172265cc327064a32e46734ce98c96486a673c36f064e0c94060805e99c3064400a87a10fe1336e0c9865f104d336618e82a699af0efc0c88c6b074d334e3aa8750999b19446584cc98a862ea2661c1930cde1fb644487ec997f32fc660c64b110132fe43c8a3e997b08948fe4cb980ca12a402f4cb786860172548c43b152132761f08022993317a42f284f917de12fa643c0f501ee037c0df81c104ce080a63bc64d078249aa637c54f22951d6e2108c910eb531a61a7869498bf079c0df4c4580c20cac0314c3f84d2030261bc3ab0cfa1912612c4f907c61d0a60fc83b0719303e2be875e9813143c3824c05911a1b2a601cf2f0caa3c72600d153226a21e40c8838b0c4a1b2a5fdd25103212f9e0f5802697bb0b8c3954bad838e00525c7c4eb18c2130a5c3c3c107152e061f1850107692df63f8819096f715e42c0841e96d714e43914b1b8caa103a58cc4fd162b135425f4b1181da035a449c7a311252c3e2f484be961b00bc233843b08392c2e41e83a6961313f425f4b07818a3c32581c3bf25e52c0626a808a95ff192c2f14afd8a7212fa57dc57901152be626d808a95eb19442f14af387ce0ed2578c29103212bbe5a8838a95db19342f18adf8fe6214c32685e92565196e148865995be19641c6883b106e458c4468c990325196632f865b0cb12b7e443888b169622348b186cd0cce064a56ec2a905152b6e326842b16952b5e2118b4895970efc9ab4ac58ca2192c7a74ab185ee2ac2561c2f7041d2ad60e483bf0b912ace95784be9563086c8af8baa953f17a42604a9d8e161c12549c3c1038e1722548c44101152996135824e94bf222441a41d78586075a52bc65517c129560ef8b7a8ba309ac2e84a418c9a49b225dc331097528be0bc8bdc889f2eb43c1844e945b2a4420e4a298d564bc2467c6ab247d232632688ce826f1dec09b48c58d724a620a9c26302a521c616a8c0890df061463747398c9a1ce240fc77910e115be369856e8d07182c34146818c161a020ffc601255507f60ff837503f91ffe1f68c5e88eb00cc23a462d843a18b23e7c5ff0f9d1f7e32a840a8f83183496647b98c264afa3acc61b076d1d5e3068c0e86ab0d5463447438c360ed2381c783171d124617284908d3314cc34c45df895e177a36ec34910dd1a6e2c587c08d270efc342c7030c5519fe2a187de8bbb0f3c1c545d9894602fa2e9c1870c3617e20a9c49b014e30340a945cb8c320aec0e045bb8a52187c389456f86520b7c3b185cd0e5515462be87628a93099412744bb86160b043e143d384ce0d2c0da824e86f3126c0a94359805e107a187d107050606ca181c6bb0a1e130a180c6bb0a16130a158c47b18ad060e3748a9882a7098c34d40e789ba02ae35c84c080ab05f40bf812f03060dc42e980e71a2233c402a80ab02a6084c10d8067061e339a0a9c30302a6108c1b88379060208b4073817d02fe04bc68880ab188a00bc683842b19fa2364302818500aa33c42e581830ba60da4202876506b213743b98d170c220ac43aa85f90cfe297a0a9c05502fe060c1e98a4f14b2054c51643d386e20de4180822d00aa060c2e9830f8eca0c0c187835986b21cf43988a5686b329543a38a64861f039c0be817f025e174c1b8876500aa33c468885cb06d21dcc18782b183061adc158430f8c220154073817d02fe04bc6788d1103060c3c158cd170eaa0ac452a430f830a17742e986030bf2195c22384dd0db20d6425d430381ce05f40bf812f00aa33c40c18a5305630bdc67b415385620ccc2cb80ab0072039c0a94301815600e402a80e702fe0ac40c18a3d148228a4199859702a715ac1868300815705f40bf812f01ce01541bc8371046234446788c9d043a060c51e8a4103060dc42e987650e7a290a02ac0e702fa05fc0978cf1056234440c1818100aa02ac6838303005e00cc0a98c9d1986321c10e843500d601b40118cfd0c5a0ee42dd88030dba3402181c4230cae107a0a9c02f0066327404e8cc28157108c6888cf10c9e060c0bf837106f2100c2158cb719fa019c109822d00c218140158397198601ac10688032236448488380ab19ee00ac661806d0772193c0a983db1a020e8c2758c1e82a7054c1058d1a8157060c0c08021038602aa0a9c5d90bba0ffc28b8c1e80ab05f40bf812f01ce3444678864f0562060c2ee85d303020154109821b043a339c64e806700be00ac0178cc31a0e46cc035806d0346102c4278851220e054c0718cf704160aec68d420b8d66445a0a9c1c30d0902ae3c1868480ab039c0be817f025e33c41588d110bba174c34980551a0e11341818039198600ac67883031986193c0c1817d0156338c42a878f041a08dc04840ab99e2193c0a983030b2e02ac33641539132226c429878f0816152410640ab97361ee43d2815680ab1a4c0be817f025e039c6888cf10c9e0ac463b818302e60dc41bc84030eae08c402a83d319fa02ac64381530b2e082c661806b014a083440488010fe622541c683890cde15bc29185508417193c3ac8c3f1a02209c41a911b11121d0c105415381ce05f40bf812f0156321c688818306f20dc43ab823107a633f434980550072) (ReplayFast.packedGroup 6 0xf1c0ea895c9a6f26744d0839f13490e862f581870742300695c90209627061c0c280cd0046009c1398d3687430e840c392f72046114c81583bf162620f41d24b13830e06147e6901f05221abc2fb92ff18010e860c392f72046114c40d81851f9a40ac80f82910d5e34f42f584eb0b5a215c81083bf074220f48909153226a28540c9885b0cbe40a242bc399072e14bc42b481ba656061c40d9027162640aa998c46708392c4e2ea85c7030e34f40c28fcd000217d42f8902916264094233841d07662a4421c90231d1e08bc8108223077e25da589c187205206147e6901f05221abc2f5864d1116178c88b91630fe62224589849d09420e5c810842b0712064431189ec9627061c81481851f9a17ac2f883b32546408c42d9021072e110c747822f16264cb61118976a657061c80f81851f9a40ac14886af000217d424f84a5095a107481290290c9a2e7c109822300c63a3a40dc1872056407c35780010bea206c1dc849f094a0fa420e9021204a2cdc814481b90361754992c6a118094a8e2f58187000217d42118397204210749964c058bd617c4951481b8bd6061c00085f50be2206c2118c05265618f41cb84a126494cb62159024a657061c40d8423000217d49954c059036108c0c380010bea3014995c49f07d24c9620e93232041301640d84230bd6061c00085f5072e4084602841d264740942159028980b061c0c28fcd1036108c2f5839720421c74385902b203e0a4435785f10946128432081c3264a06444ce87ef0706301240dc187205617c440d871d2656408c1ef83b3093a1284991532b830e40ac40d871d203e06147e682910bd617d42f886a126461294254849d0c824c944ce89a1073e269437a868aa64b0614153836f25b24752991c187203e06147e6902b0522267c4f682a7064a0ca44bc89f10cc640a240dc187030a3f3480f82910bd617c4350863d0c7e0ee41f481c310364082985c12b0b5604c297bc5f103b14bc60c3800297b30a945ec4d9f806a3d824f7c3c113dd120630984808ba312ac2e844cf8c9e133a61bc61b186d36266cf8d88952f2a5c46c46ef8d561bba613c5fb184d1f4e32987d2a47f17ec91f52d5830e48423e4c6530f912e063068b80961b195c5864af38c1a2bca966c0ad00494ace32692b2a58300d47b952bf828204aa955c2dd054d2b260c28ac896a32d442ee48a3879e0754451529f88e6484a94ec4ab0a620fe2588c28d16212e362ff8b8ca533183c0f581bea51b07d40d25289830e462a613c6b7184d4a161df90be81ff03fc04552779fc21e0c70f526d877e07240ce526b87721c2c3214b9783c22e5a113c1a5034e077411352598eee1de43a7524d8856308a923c657148b18445224b8d8c1e2e3291fc6b70e2e1b62669c64b19a548d6329864b21054896329865120fd30760e18c1ca44709cc060522185aa0af2907c027004609cc0fd51fb885a3a6a8f9c1c3036147c62168e88a3d310b410c8c22a3cf09bc67b51dd886a0e223f6c7ed031d474e17d9186a39f0a4455851c98cae41526afc28d1abd228644a866a8f071e0c45051bf8d6e46fa3ccd19f02ba1e6447451bf8e2e1b7a8ddc2a50e1e069410981c324ed46e638b86fea367153c20648a191424cec0ef9375037e0694132834b182a01725c6d2d303c206945c681a2a35b1ac483851a98d5a3cd2014cc15005111462c38450a31b1b8436c82df0ced4626326842b2509460e3588ff8a2f31ac479b514d8d6240ea8a4c6b11f4143ce32790f2a27f3dc42ff8fc4a2670acc62f4d2b886a088c695512ba32219b2892c6550fb71f6c6a748c3843608323edc42b118511fe3ed886688db11fc236808a91871fcc42988c3071144161489030a1ff0d9c11650f3843644ca69acad9071930de61b8af28903324c240824b11062f4c8798d35268543ce64984810496220c5e99343003a0eca80ec34b049d406e38587670dfd36de7d486011f8d36d6983840c9b670b643954c5588ba315444b4db183d62f4a6d7cdaf21e617f486a4daf8bf618048684dada022180c87b4dab9b5a17fc6d54dad9b5a3daa6d1cda30bfe180c8794dad8bf63dba6d5c6031f8536a687885ff2021218e43184cc9b4f43c42fd90f69b4b1eac3f84da3a02617ec8074da19f7a17ec7dc4d8d9b1a3db26cfc6030c023d926cec21d041d366680086012035365e10e8d6a9b2b39e43008e6e9b273a043028eae9b1f07246594d8d8c0a3ea26c5cff50c0a428a6c4cf6f0c0a3eaa589c2231625361e15d91b89ac7358c4404d8584961d12468c8d119a5360e01086e3004d35fe13891e29af310d442d4d73a052088c7474d6fa3520e926b5c64f041d359e100819e9ac744d442d4d41878235026afc753198535663258f8e9aa7026c0124d4f843646b23c6c4230f1a0e926a5c7730e8934d61398d349a93077c5e94d4783e20a7c0cf4d45851a06426a1c5e70bca2aba6a0d245104d34e61df8e069a6f0b6c0fd4d35837a070416a82029a5f3fcc0e78fce9a5b0f041d24d2b8bc6445c44087f31112454c58983888fdb1fb43364ad995b220d2694c3c11899348e134805c96272c4c3364d1f87720e5268dc453189934661df9153226a21dc0c7885b0cca18a268bc5a7263534560608066986f1d5c0f581bd037e1a6461b4d11877213ac3a14d0d82a618a2685c1c9038e))) (q (ReplayFast.packedGroup 6 0x9bc1154a83823e000a53ec6b90dc11f3607a87cd02ea05e4519c90b00051f363e6814502f205cc0bd8175005628cc07a8a1f016201fc5408205150a0c8465b8d3c946b086c10e8ca094671f34015817b02ea29f4519832b146929f63e6802b01624c5c0ba817901ea29fa51cc60503451f3607a87cc946f251c0014a3582f605d4655814f146e162c51c873d236228d23e6c17902f605d450f8a7d0656015c3e685cf029d29f60bd817502f2287c0a2817314fe2a24542820515020f4c1a58269049e29f4595805d064e2a0c0c5924119c92cae0ba817914fe05141698b2b1506062c672cce505ea34923e6c0570f994c8e1028a80a63b008416a8a9aa3cb046469ed31d01ad2a8e2578d3c95430d349104a9b865601741368a7a951b09b498b4a8b82322a2619091b094f709bc01046d7881a4c1c02241ed8c361e0a0a2ca7b028a353407a80d701a2137c26d84e11aa235b414886af1a4206148878a890dae0d340708a8b029e44a4025805102e200846a381ed23c92a2e0c2832b034e17a42618d650a8616ac5d493191ab51b5e06880d702f205ec0ba8a1f01ca012c34c8585065a1b5a544c17902ea047408b827d150929ee0a28d4d02f205d40628cef01ea244c0688a83022e000a0a2c17902ee05d440e80f5028a033c4848a670006048c0928a6d14ee16fc39e8a7a828b207407a82d301a60c9c069817902ea191c0a281871252242a0a2c141028a05e40ba8003023a045c68e8a851512055439e8763151920766a6877f818a33ba36bc17702ea1b5c0658a9b15461b0455046d782f205d45458a8289b31364055429b83920efc625877f26460e946268493107a211c8a9887722ea064431581b1035e0c4416386c304f60a6c40e88c10dad4c8e62586650efd32de1698cb6a5ef09245dd512ba256083295dc7a10fe600541c580ed098a035a119c0f504654a8e15d81be8b0b034406b8585029d44362fe83e90c8140b62bc85a901152dee829903f086a3a5a1d0cb7b074140a62bd84110ac1409e7b687551edd208e18582c91045204640888e89a7b09dc05f4d018d7212fc300887c8bdb0d2c135805c881317bc2f6841f0982130c2c083a18a5e1d6a07fc3a109c203fa1e6c5790a5e169404543a1830e407c20483a10abe0f321d0c1871a7a0e8481285eb0bee21f481081871a0210242a18ba9205134fe062901e9a03061c80f86b30c8e40b2600c4a3076521f643e8398962727c4437866313d91c8629987190e412be6216914a93d310b4206494582961632390c7210a8203a40728929869a0af240dc05b068f0bfc1a3812c8813055407fc1871036408420480ff1a7a17dc2f584df10fb0e6c3f384c0903703fc20485311036061c8158d3d203e17dc43e84c509821694045857d0aaa3dcc02d82f913a21d54814487d830e06147e6901f205603fc1dc84090a62206c14886af1a7a0e2c41d883722c622340c986cd10fa142457c487d881203fc0c38d3d0bee13043f389e90cce40a2204c1871036407c69e85f7097e130c26d84d50116156c1e6c0c51ee50e862fb84be86f716a426140ff9036061c0c28fcd2056407c1488d3d0bee17ac2f883a1204e10244ce80ff1c160dec1da90231a6e0f048108399072e1604589437b8812206c0c385f70be2300481183b306f6130427c830501b10dee0c380ff1c16407c0c28fcd20560a44204899d0bd634f440d85f11802408c1d985ad10ae40841e683c91a7e00042fa852f011616142c1858116f615e449489ad133e40944d3831b085a3a3c43e837b00c202144a24c01830e06147e680ff1c16407c81582910812267440d8d3d0bd60f04810850910ad03fe20481871036407c0c28fcd20560a4469e85eb000217d42f880ff20420e641cb85811802215c2d685b10b4a0ecc4d084212046409422e8f0b221a024a600c5eb030e03fc8108399072e160420483a1204e206c0c28fcd2056407c1488d3d0bee17c41da90231a6e2c4e26187ff1603169c04540ff8812206c0c381851f9a40ac80f82911a7a17dc2f880ff13462c4c1da90231a6e130c2d3857916012c4e0c3901f030a3f348158291081203fc4d180010bea12cc07a802703861e24211841f264503fe0c3901f030a3f3481582910812267440d8d3d0bee13141c1899f097e130406b837f0b4a03fa204c187103634f42f585f11626408c1da83b30b5a215c8108409030e06142f585f11626408c1da83a1204e4aec153836f23aa190c299850b0e4d2c4e0c385eb1802061c1d090270be217ac95d8b13030a0a9c1b791d50c861c2c7e68e0b064e40ac80f82910d5e0f0495180d3098a34041c552bb8bd617c416d82df0c854a8e0c281870742409c2fb85eb0be20b7406682a706de475432184bf0a6633ee32387269627061c95d9021081303d40c281870742409c80f8fcd20560a440008027038633ec0fb82a7064e034c262878908460194747843520510e860c385f70bd617c41d083b3204610241cc9021077e12fc2758b0b030e17c41d083b3204617ac2048399204244d442d92a3205110260c385f107420ecc81192f70c3a206c80f81851f9a40ac1488d3d0bd61314589899d1a6e10241df8857204110260c3901f030a3f3414889a10d5e00042fa85af0b4a26bc21089a7204a102444088790e621b3297bc61d030e06147e681fd1c16) (q (ReplayFast.packedGroup 6 0x64a964c12d06420bfa946c60d241644542868b810b4e345c64d85550115490607a80e483cf078c0f3805c9c9b393470382911c61345e25f8d17098548a635c921989ba015252dc18508c607d452d83e787ce009290bc36d05b61612273c5b5010a128c0b8836306ca0d9c1a680c1017e2f7c273802f0a1a1212902cf611f1e3e1c2158788993b08f444f44e78946030405f8c9d221e139a64ec4a3017e030407a84850cae48141e680d309fa0c12273c0f5193a052c06880d309ce0a9a902c3a1083e01640695173936e000a64ec0f50a02000c0458c018be20f846008c9c80ab015425f502da2e606ba43ec9d50bf1015602a887c805301540144b2b80aa2caa42bc05510ad138e02a84e2833f01540cf45ed80aa17b21d0c05507411d6e02a875a9a030154680440980aa102280dc05520590f3602a83cc996f015465b422780aa089a5c6c055171911b602a846c952301545484c0780aa301a3f3c0550fcd2a5e02a8a96945b0154516437380aa0dca1b5c05506d50c1e02a830699330154902408d80aa0232045c0550115017602a805c97cf03d45f34afb80aa17941db85a7193612fc64c8afa8dab179432587550d5a221c44688d30d8e406c3a646318bca0aec0df87050c620b8c36a85390e552c061eb843925920e5a158c03305610f76018816726210ec61a58096875b01541ee850d07620ed42f285ef075a0e6488a837f093a134458051e58a12156c2614da59b4a47fa1d7c60d075d46c630b86fe875b17941d68396a2e31ab466951698d6a452a5e5c033179532ce111835c8f1708643c58cb2a22748a44264d9b885a338a69ed15f24b534ce26291389a470ee42e44cff8206010a672c8550fbd32ee3aa8cc29943157c01a812c992f0ee414c489d8c9a22725d8c1c722e206c254dc1c703211fee35c84be84131fec0d941ad8432071c0d682089517210c45c8c16950f086c5984a6f94de461a1b8d1130fa505f639d828a80ab05f402a43698516204c443405586e20da417f8054950b137c3234a7f87b6470253dc43114ef08741ae4a7583c2183c0dd4a738caa08322edc70d0bb529c692d8a6fa21249d20d6c1ad100529b65d8820c830307e4320417f847a2d0a0bec17d02fe060407284b301a5139611e81ae89c7138c272808a94d7177434388ce94d317fc946426d85c60806136820094cf173c1ff4a358bfa190a519c539243128961dc864294470efc9244a21885a44e250fc1ef14f6118a50ec0330131243e3b08b4109b21d92485c5350a7612fa484c273018521c630781c0832f065c0cc86e08dfb0bec2ecc2f71ec5118e2ff86fc833f14bc2c1808a82e700b40178560828b0d34074412386521d8a08ed1690ee502c61cf8462811303d404480b102ee05e40ba8a6701c229d41a6890902f62874001811d14d209bc02680bf0bb21b8c2e384a914e60ec4537817114e20e7c01a81251b36101453b411d82f205dc044890902ea299c0a280b1000605ec50e811d095a05cc05f836f04d229ac1028a6d024646c20b9c17702f205ec0448a1d121205d453380b100060d34908804f005e05c453885ab0b6a29dc53984051a0a03146c0411d82f205dc044890902ea299c0a280b101c229d4001817b143a29bc013827307a629ac1028a6d19fe171c2d585b5017e29dc53983b1009e00bc1cf8a71080a366a058c17702f20224484817b143a05d4533807d0005022608e834d033e0224193817305a6017443880b11216045c595826f028a2a2c48781791441242e0b885c3029d21c6487811d064e05e40bd814515160d340b982d300ba28cc54d8a1e8113243c08e814502f205ec4388a23030e242c1908a2501122894485832114fd2896485832106de21c4487819f023a0d340a2817902f628d41e98a249503045c0b84a35921e067c6c14a23921e067c08e8a35144628d4438890f023a05140bc817b064229fc4758089943e02240014a7f90e2243c08e814502f2020c03e8a20946b21c4487819f023a0d340a2817902f6242c1b78321203a289650f80bf0b8e05c408b8a20921704745128871121e067c1a6814502f205cc8f2858500ba045c348890b04d228ce1338020944b243c0cf811d06ea0db416a8d831447057c2c24a218d22242e4858002943f288c5108205144921c6487819f023a0d340b9832b15360dd4438822a921f036c08e47cd946a34cc10c8cba833f047406d817902f6067c056802b11d6000a0cfc11d028a05e40cf8057009602dc545869100064bc4487901d0f99242e48787cd840a2442348c9170005067e08e834d028a05e40b9817b263a008451082d507a6288c1028a25023208d45ba817104ea16d4348411d82f203d40ba811d0f9a00b4519411d82f205d407a8a8710e205ec50f811d14fe09bc0b9832b00ba0d3c595890b0f9a482464b411d82ea05e407a890b0f9a05140cf811d150a3284991419f84262a1c0a2887102f605d40bc80f5143e242c3e68173033e0c9c5958a81040a04745424a878f9a050c5434ca19a7a0f4a543c7cd01ea05d40bc890b023a05143e680f502ea05e46508ce514fe05ec50f890b02e62a141028a8116560b546918a870dc634f654192169a470ee40134ce5865608aa650c17b02ea05e407a8a1f028a09bc1348a7f1502081454287cd02ea05e407a890b02392cae1a58d229513) (ReplayFast.packedGroup 6 0x12bc5f2cbe50b72027c634c4fd01152f962dc809f162b022c50bc5f71629283e32090948b7317d42f88a0f142e16e434a4a178bee16bc26145b9941e17d42f8868b04d614240c385b906a205b41274a0f8bea17c42d485a50b5625b434a4a0d8bd6280e271839893e714dc94d49f1813e17c41da92f50b5a27b6235808a936b19543269098935b03147c94985830e17d42f880e501d625b416b8c69057925b60c380e5262a03aa4b5c5f7097e1694260493d8bee17c428283b71277169c261463b830e06140028009000e26744ab863b03f920e641c81929273128c0304923942e280c36189ac924317ac2f884a5094e18f246dc96912d6187c4ae4145828a05c2437c32305fd20c628783549037061437e47d9844610c443747d58a9e0bec4e54475a0da0a4484b409f88ea027a3aec185063e08aa38ac001030a0c7c3eb806104de08b22c6c489080a11822abc2191d35027e04f84db01b11496107880122a6499a18cc96d103e248a04fd373013d028e000831d1035027e23a8a0d01464d9c14685cf0bd600041cd858d00ca149404f8979130e24944ba8319007a23cc2ab8661130609dc9ad455799f610b438a906d21160be42ab8f8e8e2b0bdc85a82fb0aae3e721bfd0a3085a42d218cc0a3141a027c23a852512ea4d9c4bc85eb000201942c6839b126a261409e855705ee20c209ec2fb05ee39b204fc5250bd6028c506800108ea01949b3858d0736027c49d89f113a2010449a821f0aae04f417d8984843f061410f821b1d4210ac752421f9d0610ac743413d830a2654733409f8a4a028c000847500ca0dfc35e8185013e24c44e1813d126a087c17b82191fe9087e83682f9103d04f6292809f138611d4498856326ce28341bf86bd0002028c03285eb0e2a0c643bc85f70db2173c2e181850cc627b409e89450446087447f8fdd04ee2a8c17c91e31ec21c5c09581650ee504f64e1818526d6270c3ea893102ee00040c280ff1cfe3a7c10f82f9132a04f409587d906aa0d8437b82ab1369027e2b1837f0d7a0c64333875d11b61f649b38a0d08ea000405180650bd61634292839b013e24d49ae855712420be417d906c8e2b0c6438a86670eba236c3ec8939127a274c020893492730c64399809f925a010404f471593861ccc4f94525941a11d49b3858d0aaa016a23ad3670afe479a1bfd3670bee0dfc2bf84c086ff11d49b1818526ce034c16e82a7063a0dbc50680a30bd60dfc8f09203141e26044e58939120a00ec38a893486ff17dc1bf85249273173c49c452588ea06149b380d305ba0a9c18e8a0d014600042c6806517ca14949be937b0082088c10e89f10eaa3fa29bec9d10cce270a9bdc1850e2a27c44c2936b84360bdc74049859d423a7c21582f91d4a155c73547d585e20bbc74f47158eaa3aac17b8eb88a4b2f940518a0d0002019423a818526ce034c16e82a706120dbc14685cf0ac625e44c3897d0cc2260c8f1861d26b6027c3ea91cd26d60e0c4bb801f0c6a254c4c285250d7e1c529b5c7551d894d6e4bc8185007a10d421888f3017e2f2c84f907515623ff25f2c0a30002019423a818526ce034c16e82a7063a0dbc2e78be512f225f44ba8935007a23cc061801b12ee0e0c67dd07905ee428a5f2c0a3141a0004032936708ea061406982dd054e0c741b785cd17ca270c0208edb19f64daa5f2c5cf126a00ec02088ff127303d406149359d6e0bdc7544475a6c606149b380d305ba0a9c18e836f06c6283405185eb0002249449c892d0af64784032935b08ea15544904475820211d2490c185132a3db223ac93101a6248449a892f08ea4d7417c8eb692430be48514475926217d45f280f51242173c2e6818701860fe44768475007e093c731806b124d2f962e785cd0b8605c407a8be507f14dae4e889cf0d7e271a9b1d3670a86479e2fb84c0941b15f49b14935926a0e0c4984995932a088c10c8f8e932b39dc10d8e6a803f007c8ea4945807600f44bc40a3830a028c2c3858b26d5028e9b380a30a864dcc4a287d692a317d42f8868e8147028c4a885890af624e24a8c7d70296479a051c1350146283c2bd91e70faf061411740a3826a4dec19285c30002061405187d7045e33dc3ca91e706ce09bc13282710af624144ca8a0d17360bfc034806b026205c44a8537b830a00e411748738b22146c431c86310e54dce2fb837ea6db00145a3536ba3ce08ba9b4c2ff0d21479e000818500c2479c03253678af24d8e2fb92a4a6bb06149ae821926bf422c2169078a6bb40042169010a6b724ec3338930a6a7385472782af1c614d4616786210e254d3e29c80d4a69b098c054534389be01529a0d08b267303147dd82f709d6178c44588450f1e0ea41088453046e2a947a7918720a60704317869486d3061c0628fbb04b643e435992111da631f417b8369098612f42f785e9267243849a0888b1c8a1e3c3c1820f043240421b4c0c51f76061c001825b21f21acc2aa8a83024a0394075924101f20aa4722933321c24d0406c828d06d14d0626284df21a60f049ab425b830e1aec15d850f01d6096c2615339898617bc5f78c9b076e11f426d808aa66b169c51853338c361d6464d932b8b4e022a026c0f504660134010532381ea0344028832b0b0949f62d3857909a211b4045830724f94c760af80e4a62f086493353118432)))) (q (q (ReplayFast.packedGroup 6 0xd94697827905fe23ec003869092b30b9416c82e3001212ec0c3818506da0d944d98d2f04f225624d9c5eb0be21a84320495992b2003417f89c092b300049b4490785ca0b6417180090976061c00085f5030a17c41b683650e3e1a3c69784af095609e47069368897724544d98007095a23e2176c2d905ca03a425d85c706ca0bb238fc5f50be21a8434744bb99f606142ea80090bee17ac0c380010bea17c41b6837506161c8c7268af10976072490a84af094e12ac5f1822d083a0e5c0318e051a7238045028dbc897738641488dfa861717d42f886a10d15002667d82e305be0b64172895700124c54391830b09762992283ca2f01d10c2e98a800905c633ec2f585f105b20b9448381078baa127c25086410e45002600482e305ca24340c282d9057e0db41ba871f020e241c251849f09421274243802111e225744b492670a56098c8de4107820e1c7c04f82d905ca03a437a830b0a0e022a185c5f5095e4852083c2e312c21c7c38e800905be255c67d809f0bd600042fa81850be20b6417280211c9a035c07486f5264a038c2d8808b094e12ac20e895f072e0ecc4ae8d3923c212cc1488967080a391a004c2e305ca24340bc82df12ae0b644ac82bf06da0d945328c050dca1c7400484ad095623c44b482630efa0bfc4ad827906620c2c08353258bea4852004c90d259225642f585f10766257400488f109520e5c42c827905fe256a602c2e305ca243453292c9262a0b7c4ab82d919f61c8c25dc61d121a05e44ac85f50be20db41b286a10d1e25a4602910301c61df4256815f11e20bf4131869d12b6230425d4a6585ca0b64074931505ca0b64532531585ca0b6429980e8a593128c24f88f1253700244ae526792be25a4478800100c6254c01f86651b9546f68de80390455241e04f808b0b6a038a36ec8f9120e241413c86dd11f548864eb84ad120134be69781c703aa40d248cc00b1231479e0e48e0495e3061457851e19c560efc7165099830e4d4a708c1c91c1e0efc7084d399c0634e47004af195e237fa84bc96112ba0e7c4b24e0d800e003447e4cfb85be0b9427080d696b32d6442c8af1830e2bc2628c8591c5638b41df8e3090b321645f2c3c7079e42725acc1851bfe3fbc1e38ff295e338340e48e309367256400689b294cb027c0458a2f8b62038a49bc97b073e25fa497c92f126e0e7c4994a0f810e440a506c30d062e0c4c5ac49b583161e4a4c2c275013e061c0c2853505c2022c35081fa83ef061c910416f82de120c0b785a70b6a16b44da81f7030e000407580e5141a0b5c11e82bd068604cc4c24a0d830e03944b682d7057a0d0c17b898a936b061c4da89f381d603941a1931282df05bc0b6850902de00044b68098936b000409989f286f7000402d8345259105be0fb8187000217d42f889b502de16942d885af06f61a2c135824f068a04cc3ea85131f6d27ce0fb87d51f410dee2f885f502de16bc34a416f8bee17d42f8816f06f61a524dac9f302de061c4da80010bea17c427585a50b6216bc345826b049e0d14099898508ba31544ff8747138926160fb87d51de905be0c385f50be226142db816f13f3299434549f38bee17d42f8869513e316bc1bd493b8bee27ca1efc3df011507de2f585f7268641f483886b503ee0ee44da85e30fe60e24215909883ef27c40fb85f7127617c44f883b5210e07dc229809f0bee17ac4fc808b093a12841cb907d097e13842628c0518a242524fcca1713e327e484384f913f227c484349f983ee2834275845320e206147f589b5075220f48a989f91e5231542a1815515e2426a506c5ad030a3fac07f809f0bd617c40e181c9212a190c32085330942022a4fcc1f708a603fc27583a9108e45d42d69071205a06c411b82a913f2057c4d649f9813e000404880e3094616e607c808a888f027c2f883b50a0211b20fbc5f10766421c83889b503ee117422384eb18aa0ea42a188450bc61abc0aa909a888f17c41d9908703ee11744eb85b9130a111c074809f01f22f7c0458e2907820f1c83e909503fe4c92223c1851fd603fc0c3834d01b60af416a8961004e28320fbc0011e5207dc04989f9130a275c67d823701fe17c41d99087030a3fac2758447205a02cc506c1c71c5127e60008f2903ee024c67d82370be20ecc84385f70bd617d422a845b130a27e42549097016602bc83e8e291d5a0f04502c42d10f927e62758cfb046e16e407f85f10766421c0c28feb013e022c506907d0a6a14cc223891913c20e9c41e8847226a45d41c49377085228ba223c1851fd617c41d990870b72283483e809f08060f047149099088e02b43ec8eac83ef3ca467d808313f22f942f883b3210e115467d8083049a091c11b85f70bd617d484b907d03ee28142539099085621f2502c0ff0be206147f585eb0962108c1c48833220e06bc9bb81c3141d07de07f90711ae217ac2f8839f077e0f0484a8e290d42190401181f701b6037402e89b91206281418482ad0556098c8cd50978baa03fc0c28feb0bd60e641cb8443094e3ab484c82231686425426e8c0493f317c41d99087030a3fac2f589d71202425c4fc907d072e110c756822f2132088c4bd49f989320efc1e090950d4227e41318774a12f275c2dc85f10766421c04f85f70116283483e83c11c52242c0114cfb8be200042fa868f012a) (q (ReplayFast.packedGroup 6 0x37ee57c8dfb051a0a0414890d9230b17ac2f4919909be2a0c06c50d98312193420185eb0bd2181c94690cd18363b142188af708ba3b7e9048f409bf7064c0c882130446086c6fd8ec98bd648442fe8ea09bf7062457c85e90c0e306c8cc84df1bf6191c35986af1dbd37ee0c48607038619346fd81d50a8617ac2f48c1b2412156c2aa84df097e143476480f5180d3b266e391651b7137ee2a1855b0aaa17ac2f484df241212fc27584fd0a1a022c6fd8ec918aa39826fdc4431691366661e86ca9b2b305c1418cd29a57178c8a588451a3f108c68f83a69993088c5cf4af995f236543268d2b19920e14300850d0a1e3664867815518361acc2a191111d7936661c28d951a56332457c84eb0c02055460d85430d6a193462a85eb229610c49048e5a9b2b0e146958d37199237ec57c84eb0c0618047fe8c1b0a1a143c75f90c721ae088c359864b173e22042f18a1504f6454c42288b50de646140c74d2b999237ec57c838509d6180435e85eb018a1434287815509c23e8c7d685430d6634ac7d285530c96178c42283a7078e43646f64d2b8bd619348a5916508623ba48948d94999337ec57c838509d603146cc8d2b08563164286850f1f6e05543598cc89a5736646fd8af9070a13ac30180c50a1a143c91093151a4e3d9c7db86b31a554c561c2850d1b3217ac0629315249639c298ac3851bf62be427591c0a4430e14287850d1b3237ec57c84eb018a3ebc7df86b3196248563278f8a9b3337ec57c838509d636648e0c6b50c9632c26cccd99070a34dc6fd8af90c064394359850d200a306c7638d2b8c9634aa872c50f0a1a43928dec6b515d931661df8c5910b5455689a8853256537ee1c2850d15f20e142fd8601018a37ec7d3850f1836055469b90db1d82150c86886b322a94446218914a9bf72be41c284eb0bf617ac0628dfb1f620554270850f0a863f143598ba91f72154c32585e3108a47f46f990d9800603d40178e0da63e034a6fdcaf9070a13ac2fd86010d7a34dc6cc90df1b46055427e8509183615540458ed108961ad421a82230c9622042f19151226a22544228047071219b41d4809b07721a5c22984b09b33138457c85e90982150c35a8ba8999b2a0c0694af9870a17ec30086bd018a333486c8fc102aa34dc60d85431b4e3b6435a865115f133361c2850d070a180c35e80c51bf636647b690091a6e33346d64dfb870a13ac35e80c51bf63ecc6db850f1f921acc65886531f1d37ee2f48601070a13ac27084c10a8634dc46b803118fa37ec70690e11c9b1ad46584e0d870a13ac69b860109c217a4260854311ae00c463e8dfb0b4a15540b98ccd1d96420c17b91e89bf7434c8658c551e7d33361c284eb0d6a333269bc5e90bce157c01a8d2f87421302693c3bf18b235e268cc53501a52c2e1e781d51a322c2a692c1af1a0301bc0094cfb8166024a57dc5e915f6130a5ccc5a70f760e541cd849f0bd2121425f855306d52066218835c8aa309a45cc41238aa2048c19680d8891709d440c40b1891602c2408d19f1022090a61ac2e103f13036016802b02e1301619c85a102b92fde13480be97c70d4c3b94b85827a39aa54fc4d70736135c54f4393953e0e4a578c4190bce0e6a56ac531011517662ec8f60923f1a74606891e959b178489e43858d720e121f6c3ed238129969088170911f1b44395403d807a223a19bd22f066d28c628684bc945f1b443934a2d8b5605c2502c9951cce3d8410e8f6c8aeb15d45028acd0aca2b3a502c5670ada2b522bac5710aea15ac61a45918b2204324d3c5811333129404549898a820b9439340b18b3202c24acc6f524d1247e24d934c923b247c48e908304463a8a48fd0091d0a08747f0491d84360864765491b893a0c1248cc31d068a0172489c61b037a06fc5c28a3900530d2c01449078f723094045850508fa28c2482c4d101151dd610e88c90e3b1cf410746dd8cae10fc516463b89ba340225dc4a312110b8e309920a80130b6417285070011041e29e849f011500260048cfb013e17ac2f882e305b20b9498a808b020e0bb628780e8824f383448c88ea8013299400482df05ca0bb409389130c76003447b84ad13390bb617282e305fa00242f580010bea17c416f82ed134212ec1d9899d0dba12bc25489a90c8210741cb899f0c4638e471f8e43070634dc20289a30966269a36ec2e505be0b8c17e82ed122612ec4ce852b05b226642438009057e23dc36e825f220601a45fb44bb85ca0b7c17182fd05da0b644cc85d5090e002467d85f50be212b425588f71352097c36e84bb0d16187439186f501d11b7647b89a1030e00044c48095035601bc6e944bba20601a43ba42fd804212b40134127801233ec00085f5030a17c417182d905ca0db41b284bb120e08dc8818959077212b425284ab012610743458a050e3a0fa409381c703960bf436e9015055e3fc236ec18504f63fe47ee8ff70caa1aac88e42fd830a09e46928d27052d049e2fa8001083a061c0c280ff024e09e481c903b1f9e40cc355818b2221049e2fa8001083a061c48d8007244223ec47f86dd05fa049c81984051209246e2fa8001083a061c48e869112360bf40938119145e247a36ec7670bea000420e8187244223ec47f86dd05fa0464517c40500c22dea502c4ad05ca0b6417180090976061c000818506da) (ReplayFast.packedGroup 6 0x1ad42f484bf098a0da41418a3f02fa1cee3258e4482fb18c442f85e9097e131414183c1071643744198815116244841d3817d1c8e18c442f86b50bd212fc26283690c96306c36586cd0e161cec56e8c089c8f192c87c417d8c62217c35a85e9097e13141b4864b02fa306e6d680ef1b4d05f636586cd0dd605f251fc5e3110e437444683c1183628fc7234c1b8782391242fc2830bd243449828edd1836143c261885f262a194435a8f08a62b17ac0019227824a490276ec6b3260a434414185eb24223b72784c5e319a6437422e83c11bc13b7676e865119a53b7622e92270bd648247314c1ba60a0a0c784842d18363b72784c2830d6a3c22982d1bd0505434686c82830d6a306c8689227885a3c22910c3cf03aa06448c2cc7f0c5545f615785daa00719342f4850f230a191a604c5e90bca302257ad17d03210da6141828106d2400c57a90d9183643465768eca95eb400c1b48281050617ac86885ff15ea0efc9088aed1db1461621584c5098645962a1913895eb437457a50d1a0060da4140828315f243441488c1b15da3b6a868d00306d20a041418c1b15da3a2a801c369050218c41418af90bd6400c86891650522484474351658c6217ac9088ed4a1a318c42ff90d11da317ac1df92111da1434631890dd0bc6235c865c02d1da6193c752500386d243643188c1b1d8d0da686c863120060da483f836920060a04318828315f2432c148908ca19718c486590d1077e437463e85e2a1d7192c6d650dd8bd221143f990d7074d43462ff86312111432e3188fe299d310d4674882686d3400c140827d21b218c41418af906d2432c86886310bd243246d483bf0ca6178c65887f321af13ac86ad2ff07154346140827d0432433e3299232a197438c148900486d3400c140827d21b218c41b490c921c10da62f385e50312400c01c828104fa18c414183810bd643246d492091e9e31f499c8d63223a0da411e8b7aa193193c98250c78ca244e2699c4bf0a8634ca801c283085a0a04784c6510bd24ad276fc54322953b2610c92329a47348c0114dfb86de0dd4153411781ea034c06b8143022e0a9c6d7c2d301c5365630e86068d8f07ac3634d9188ba290269bc64d0856358a695c42b15c5340621a8223244d311e28083e507691f1e42287f3074a1f1c1c4478d942a358c890878c8f97131432c47518f3a44841e38d0107490a0e141863118f903be0ea83c703221fac890879d10fe0e9c00a80130c5218ac28f82d101de0de446087ca8dab192c8694283850618c436a87511b5e1abc6958c4721a217fc7fe82910fd2064c111821b1d91311e31885fd0c0a403c1488ab121111d463a885fd21b2437a36ac63105061b543a890d90c0a18c457c85e921c2438c80286af0522137c25f931521c91d4686c90c68dab34ac318828315f217a43a891990982130c86a86b5098a13ac2878881142a435c43c88b50da91d46318828315f217a42a18c47097e131426f90d50d6a220488b875510f246549928750988f150c318828315f213ac62390d50d6a143c50a91170eaa435c45a9195263e1d42623c2830c0a12cc27585550ab618c457c918509fa143c146808b1a6e1acc10588810bc6222443c8845074e0ee41ca84230886311c9109012988f22048a98b9f0322088c3118c471da934de30290150d6a2e7c1118c1b1dad34ae318828315f217a42f385e521ee434c35784df268212fa318c5e90abe34dc2614283850618c46c88af90ca217ac2f4919909be48242a184bf09d631547ac86af1a55364632886b50c620a0c2f58cd308ba482479f4cd38bc621142f491450cfe0ea242fc5eb24111b1e2f281bd0bd603d43634631850618c486c90ca8d8f48240108d8301722fda318c2830c0a17f457c85e921b243ac87390090d5e0a448cc84df0a86156c2aa84bf09fa194404588812296454c2118191072a07541f58e4085070a0c6fd91530c9a1ad444044cb8bd2143c31886468507400c2ff8f090c9a2be42f585e90d8e0a0c2878647098613142a186b522ca132c76f42838c9a3c2480185ff0d8e2be42f585e90506437435992090bc63d0442291650cfe225a141c64d1e12400c2ff86c70506131426546d5982e09ec46744cb8c9a1abc88b91950bc621144408879112a17a42f385e50eaa1b3413e8cd30e9e150c3b384c309d60ea4229840511be19a2141c64d1e12400c2ff86af222e465450a88b50bc6211444088790d8e17a426084bf0a8613ac8a59145074e10bc213845b0eaa334c13e86cd0a46132c42f887b11ba1abc3aa8cd30e9a0a0c1778777233e305c6c8882a8d8f436457c85e9219243343578881142a445c43c88b5232a1b5486786c7098a130425f854309d6365298fc283182d1b1e38686af0eaa1b1a36ac5e90a1e191c26184c50a861b52801cf0915f2181c2f48403251a3fec80186af0c9a17ac44085e3222e21e44229195263e13149a984c309d6225c9048efca6a71abc2a1934d8eaa334c992c27d0d994c7e32685eb0bd213042a1914b086248447414f098c9a2be42fe86051e12137c8c290d90c8e0a34803900b196a403498ac755187a28a2784c5eb241218142fe864d15f217a48cc84df230a150c25f8647051a13ac65a931522ca3c24783531598aa3c0a784c64d22ca2204784887924431d5451450d98a1a2bea614c45d1851))) (q (q (ReplayFast.packedGroup 6 0x22b607a885e8cbb0aa43858c0886d3436407780b915f217a4062865d09d6142427e850f14e20da47da8fb30d5e0a4432c8aed098a3ebc26086ef0aa628a4586808a86d329c432e850f09fa1424275836901de02e457c85e90bce031445880f50dde131426d84b30116301c1f981c3004612a42518419115a03bc05c8af9018a27bc0c8828105223f1c56d8da093df02e406287eb22a6441c0d88287055e22047e4864d1f7d22c607780b915f2179c06288b1145228fc4f78df70d5e2bb46f8802f152210742298ae715fd27be07783c1038e27bc86e827b16f929c632e850f01de02e457c85eb018a3db47af913f196a0abc5768f6924963db4001918b1b3e3b84502864f14e128a686c80b9018a22c45148fb31bde39c47db81c704460abc9a34a2981de02e457c80c5182a37dc5148fca982b031405c80ef147e1abc14888b2947f37d47e48a29855e27ba459c8b31b7610d465948b1a1b203bc05c8af9018a3e047bf8de71ef21abc14888b28e4710d45a5465d8bd212fc26a84c30af20da486c80ef0172031432e87231bca36ac7b68f6707821abc86e8afe8e4717a425f84c501de02e457c80c50e4622b67c08f7f0cb71abc32d4723a1b203bc05c8af9018a1c8c146828105223f1c7da864b1bee178c1e081c725751c8e2f484bf098a436407780b915f203144568fb50e463eca456ca931bea1fbe6fb87238d5e196232ec0f5248216ac0a2808b01660fcc0114369a1b203bc1c080b915f217a40628fc31ed63df47d8829106d2130c25f8579098a13545498df301ea490442f85ab028a070c04580b31a450da686c80c501723ec457c8fc3052203bc1c084eb09fa143c7e282af13de37cc07a885f03862bd2077c0b915f217a42f280c501de0da42fe86051f863dac14884df097e191c3778fc51be610dc7be8199838e066221bcc8701ae034c60a865c86d303bc05c8af9018a3eac7d386af0bfe3ea47b2864b05221fa40c9821b1f0d03be05c8af9018a18740778d8d1b121abc86c83690c0e3e8c32585e3142a211445a872309d6143c1d38fad07720f1c60b8ded055e03d421b8f768e47031405c80ef1b121abc6c6864b110e223488b91950bd2130c25f8543098a1abc9a64369a1b21abc0628af9017217a430284df1ece12fc37784eb1bca0f1c1d39121142a235c326864f1b3e3da2077c0c515f202e43918db70d5e0a446db90d906d23e8c3f780ef1bd91fbe86c81890c3a17a407a86ef098a135442f81c303221fac3f79107111a233c3658fad0e16132c60492df1eed217e0138021095a0fda377c0f5098212fc06b80d30a120c9c2bf82a705b6301a1b4c5e906d2064426f87eb0fde454c25f8647116a223444084eb0dde3f22391c189018a2be405c861d0bd617a430387232332137c86c8543097e191c7da84eb1f961acc32585e3108a214c1d383b9072a108c001840d082a3ef2391c61d15f2062430380c501721abc14883690322454c6604369831218742f585e90bca070c0ea81c906d206fc15984df097e321c363ccf301ad197619382a686d3379c8cc84df000603d406b80d300420c9c0258d1c850707240ccc2af15e905f621a8223198505661e7917c8173217c1b490d90c620a0c2f4817d01ea02e439185090a1e22c426092a5180e070c26281591b5236b487c86af119e1c34456888d10fe221c31583bf2449056614186c7086a17ac0be9211070218c4225872301ea14242f488b1254a301c27580b910be0da486c8af9071a20cc41a8837226a44843d48889111a056451183a71b460ee435786cd0046220432e930c82b3438c35a907f200a1b34327821d0332066c0ac866c916317ac2598ccc8e4717a498a84c28d8f02e42f580032422217c86c863105062be476390cb1d0e3b542ff86af1da243742f140b98bd605f4001803101ea484442f83690c620a0c1c08af90312045c26280b90c0e1b1c45883b9004e070c39148b19a0220e410d8ea48e470e040c887890fd610d45bd91071d4a139472f40b995f217ac0be80030312045c262803101ea484442f83690c620a0c05c86c721163b4c7a79053043208f40c988390fd60ee48839131004d02e61b48283070243640be85eb242203d4001803115f2062408b84d50172070c0c8915310be1ad4391472f84322b0a391c6311832220205cc0270042360c05c83f682fb217c318828302fa13ac391872f11623814722885f0c620da45588e20916317fc72291c11c851cbe391817d0a1e13ac42f83690c620a0c1e08a3f21ba22c445d86b50bc643ac57f8da921f21bbe514872f0ddd28fe14187230782217c1b48631147e43743f8819103aa369c35785e31833194c8454a3f85061c8c1e0817d0a1e13ac42f83690c6217ac6808a3f24223b5a51fc2830d6622ce1e091fd21ba20f43f885e3226a336a391c17d0a1e13f442f83690c620a0c57c86b521ca43643188e3d21c60e042f488b3098a130451f90050bfe438460790df07f61c8c3aa83cf0e1a30b251fca3f21c12b763869220947f192c3f485eb0326088c9088ec691674384535875521be1b342ff88b1116640143f9916303260e34109822308462d24763417d90be0da486c863105062be42f484bf098a1ad40be90e31c7a43843aa86cd111a1fbc41b838d0bba108c21a90df1d8e17fc5a48c19200905f657c863110be) (ReplayFast.packedGroup 6 0x130425e85f309d620842298da88f5f03146a6420782ee05ec0ba842d08ba01143d78074801f137c0078dad1952359466582070736108c1cc83ef077205dc0bd80450f4e44841d383a509d6117425e8d5b0ab20dca103c605040e35326b2cdad1952137c0bb817b1b6e17a42f586050982462c6b28d210a86356c11184310c9a36d40214db789be0e6c21180550d5217dc904918b19de06dc6ad4dad89be353405c80c500aa33bc2fb921090172c3c1cc400f991236b42f485fd0c0a358469081d5001e13ac4054dad991236b465484df02f205ec1cc916100aa0ee435d86b9002231f46b88d6d0f424dc26d6cc8902f205dc0bd92b9077200443cf87a9079601126d5c17902f60e9c99f80109b5305ec0ba8075234e0ea2007c17902f6495499f800e9b4f02245ef46dd805e1b724f6c47d13d9005e0bc817b07720f6c00b8d610386073c0ea8d3b1226348246ac8d5002130fe2518c3e983b182c2fd8c1c9b47212c118473b8e7619543268e24805317bc2f481bf034a06f401481a280a31c3c15284e100a2036265cccb9054d2bfe3568afe844f46bc1134da18a9e2ea26cfc5a50ac1365648c8351025536361248745069e0702113c22705420172695c64d1a553626218913c9a47117499b839a84cb17548e3404f83d6013a116c2650459346e2d58cd499fb185c2858cb78986112625f8361876e326c2d3857917de022a188c25906220d82130c53f0a7617542e682610891154600d855090d30c7465b44f3905221a42794cf39bd23e241e38f8c99b714f43934bf78c0a1e0a2dec60b2371013e30781bd07e216f401284a925e201fc0278bf6999b0d8c1b7824e999310d410e866e998311741d248d18c961ab44684cb58d76130425f855309f6022a659c435104d30fe0438c3e990f128c0454c6f84ce07e41b2824e985f1aac3869344983708645394c1985a60af41b182a6836f19446374029836e00a260ac2730175303625283fe98130bdc8674281850e0a0457a4be7839227be50a8881220e454c4f781b095f308f40e7912d230d2b7e04e8431099d235e00482b50e0922ce216918e907319346644837872e0e6424e84e28fdf16d407246f181ae0b4c363465d81f23832265c6b5185d0da61da924101ca03e420040ef99aa03aa05cc0b901de436410385ff018a132c51f836915f2197437887ef1f7a1abc90a85e28fdf0da48de80ee8de3437456f8fae8cbb031405c80ef21b2081c2ff84cb147e0da4201865d0fe643741c48435106e235a32ec6b515fe0da2265c4cb0d661b9410385eb000643641b485ff01de0e0405c85e9018a03d432e84eb0a1213f445681df033607c457687ef01c61bc460693191ce63ee46938fae8de3081c2f5800306d217fc07780b9018a1bc23f7c2070bd6000c1b485ff01de02e406282bd0de30d8c2c28039005e20dc8e08fb88cbb12fc5ef92410de20d340ef81f10579132e10383690bfe03bc05c85eb0bd203142658fc50a1e400c2618bdf248219747dc44cb81de081c86c85ff070217a426581c30f1322b458486f189aa22b2265c0ef018a02e41b486f1077e437444884cb0c560aa4143870b0bc630243278f928de343642f585e91f6e03d4287900301d203942618faf0cbb0ae42d59318899702e410390d90bfe03bc1c085e5077e43743fc81b10996077c99d88ad037e0d2c12580f50b8a13f467e44cb86d202e457c80c51f021abc57f4369840e17fc0778381017203147e090d91f660efc86e87f911220da47e4850f0c8e132c26a8f7f0c0e37d45ef88ad0c8b0aa48f94607839e304c32e862a86d3031457c80b90bd2179c2f282070bfe3f047e386af01de43647d983bf21ba22ec448870d0c56189c0e1869706d2305c60a86f086d30aa415781bf1efd081e2f485eb15f202e41b480ef0702181c3c4864503d243642f280c5040e13ac3f7838b098a1b1c07680df037e070c41c8fb31bea0e9c99f801490730da42f58af9017203bc103864509d61fbc1c48003018a132c36590d9085610d441b83a7108a2bfa41bcfaf005e39c2103c369018a2be405c84cb0d96191407785e9097e13141c587f315fe081a365c6b30d5e3f2a103c64501de17a425f84c5071620dc446883b102e1fbc3f98369099602e457c80c51eda3f1c7e486af052220e436585e30dd60a2c1038f8e8fdf43641b480b90bca031441a883b2236458c3f78f671f6643cc7c447ef9066448432283a68f13000c07a86ef03d6008401384d509b612b45be85090115191657c80ef0702181c1b483b917ce17a432284bf098a436407780b915f2031460c8c1b0fde436405c80c51165191686c80ef01722be42f480c50c8a1bbc60c8c1b0f1222ce7b380b9018a2ac47c44789818a2be405c80ef21b217a432286ef1836306427585eb078237946fb86af15da22cc9258df08c8b2be41b480ef0702181c0f484cb24d213f428483b921b202e42f380c5098a136c259808b0f121a843224789838607ac60c8c1b0f121fbe1e087ef1bc91e267b38789084610d42158e7106b23eba60dcc1b07823ed41488f66983737941488df697772eec15b835101c530667d983c11be930562758767097e131468d868a96fb03d4261924100fa16ac0a24a3f947e29c61df92d6947f490c7d84a29886e12fa1b4caf901de0e046ca836893df09ec0c848b18386)) (q (ReplayFast.packedGroup 6 0x1a0a472d291187523862ad808a91bb155426d84bc90cf394c10e8f04904739c40628eb08f9b1bdc56347938d76130a3c6c3bf0f191e4615280d88edb08f4896925a8ed7186c0de476182824742369c60d07b617f431e853914fd1b3e8a8913500920e3409a8c748ce7088c90045d3843629ca033c6ed00cd0b2e16584cd05e6219a2c5c499105515d60418a60807b00f40c285750b070ca43694575807a0024519888f01b20cb404f87648adf062c24a41bb84ea07ea01ec03d0376478a24ac48b1a720f3c1e09006891738047ff81cf1fa106ee30881bb06ea19dc2f784be85cb051407242779b7a37246e281c9077e36fc2e98dc683771b445b541a18a820b943944177838e0724711413f8d5e0a443b5403d91f215bc01e86b7092204fc1b6832d269e1caa09fc4910ade1d8c2c1858b01a9019e19d876c807b00f48f1836f0ec100f62b788f90dca1af436786d123c6122c2fc836704a20dbc138826b04ee2ddc0d0869b168219c4923867303761ddc01e8067169e2d6c5558b1f16fe0cfc0bb831305924712033c575027e0bfc3a38066827f15d45678bbf16721e4c52c4067976e2cb455e8793149d00f6033857503421b9417f803d027e1254202874714a22ee455f8791165d12561608041007e1d1c515413f8f9a04fc19a833f174d04fe3bb91a111c212548ce8ac1027e294a3e6ca5d15a62f0c59f8791807e1e4224ac8e50f2a23742448823092a2a9c51d87cd1649208e2448ab914922e843e6c04100de029a24ac18b10461f34690403d8eee1b9401e8aad16e62d7c5908b8b02ee0cd42cf934b104500f63728595007a1be43a38a3d16da2d9458e8b4d00de0cec0d58810807b16543bb874716e228f45548b6f0a361254506803c837706ec37c84bc85830b0475247938592062c01d87928f230b244da42c19da6086c74341bb83760bfc48a806705822f445ea8bdb16ce2f5c5d282050f22101475242c180ce0b0459e8b23166a2c9c3c88279040a3a7a160c0670aea0b045fc8b89175e09e4102818b1fb90b061608791144e06ac7488e7d125609e40c58b72944f2d5c4da8ab692573a5c73e840503162e4248ac06716522f045e38bb517462f143c881ab080a3a5a47cc8d50e5217348f1836f0ec923561ba91e2919f1ddc2cd86ed23e9224618e832715511b4e16f86d3054d1ece21c808a8a2f169c2d580988183030461f827303790eb63c085170c2e1aec32390d9222a49f41d647af8c624d0c2fb924e8f3f1194580426d854a1c3c5ec826d0dbd1e762fe93428eff10d4111916b07191d6e28284d701151b5e3558c3d119d09762f285ef0dbd081e1b2836d05fd02b624f84ad012501e61df90d724b9005e03c8017015a003c6aa817902ee05ec12e82072416326c36b8647097e12f46b886b9266a35b43ad810701162e0429f8d6101ca1c3453c8a27023602140a2475b815a1b5c25e8d4d0aaa1dfa36bc25d0772005c6a88079191205e40bd84c511a90eb65f78b79253e4a32103c25d0772005c6a88079191202b40078d5502f205ec2f7860d097e3584262820684bb003c6aa80171aa201e464480ad02f205ec1da85ef0c1a12fc6b084c5079e081e2ee882f002101e60568da6802f003c6aa83ad015a003c6aa817b02ea32241038d3b0e861d6400b84530f3e1ecc12e80eb104a023c11b8079199509760078d55191202b41038d3b0e86005c3d08891077249cc6b088c51ada436415d8d710e1a18ac9a181c303aa00a46904207815a003c6aa92731ac223146b68c8909be02b40078d550c8e12fc6a68d710bde4c248be40ad801e14346aa408989d61d6a007c00f0112359466540898f3a32243d783b9040e32a407a825c801f1e746448089001e35443d783bf1ac24a6469d83b90dae356c1038ca902f6114c22e8ccb015a451c9668237038607d40d78d210fea454c894819111f209ec6a647af8f3a322404487af106644841d3881d89d62f7a3d7c7af22420e943d791210dae356c1038ca9001e354422e8ccb074e13ac89485f721a91ebe3d7879d1912081c654800f1aa205dc0bd8915199602b489488fd120223b440e849f12760c1248ac17b02ea2e0c03a481d8bee31c426047af8f3a322404486d71ab6081c654800f1aa205ec22e8ccb015a44a447c8d4d07120a1c2038a148f3b003c6a886d71ab605e40bd83c100221e74419879b107a318c1c583a7098a13ac25f86a914291d6e26284bc8daf081c654800f1aa205e40bd81750cae1b5c64483c100221e7c3d9875b08a611ec03a8cca8eb705e40078d5102f60f04008879d106600bc20e8423104d1b5e1038ca9005e022436b80031a9a17d42fb809f018a33bc2af875b09851b5e27e80fb01d1081e40e87af040e143c6b842078f5e1b5c27582071996003c6a88da919120224018817902ee4bc40018d3b1a9a0abc48a80cb125536ae07a80e28daf081c6658031001e354436b84c10bee000a6d4c3c11b551ebe0078d511b5213143d78cef0dae12f26d4cd4d0efe003c6a886b50dae130c6d48d5b085a19445a546d782ee05ec2a1855f1ab610b432886d6840f081c40e4d65801e35440bd817500ea1ecc42083a91a5a13ac6d38c88840f3594262800f1aa2081c6ad855f006a36a42618657074136a60bb817b0be622dc2118045250e0e326b2c00f1aa2081c6ad881d0abe) (ReplayFast.packedGroup 6 0x1acc4404bc58436193c6334bc381723ada5e0c219013a49fc11e87eb0fe245bc3d58cff00e52efe0e18d82977320ec9594bb78a6a28325dac53309522832467c51d119d006600c80e289e716641cf851d09e52ebe0188098973b3c9417b8f3283f30b540fc41e783ce06f25cac60318d92e4e8ad927496c700b495f4b618e1a1aac9aa447988f2022a5aec43f17951b0e23b808a8d7f1afc3618b930d8a2e72361c6c30d822e5235fcb6316c21afc5ae4445888a0e525d3c6af0d6643ba5d2c55301152e8e1488b6e974316d40a24685878e073c43f86849723071c57a4b8b8d4648aa5c4c57b0a4215825c2c13d170a0be474f47858b5a1e125c1c5a7134e15ec20891da83f3099c0da81f896ff0aec0754b778af22fbc9994b738e2e17ec305868107f3190c25583f896e30efc6159301074d2dbe0ea8190824715f40914811867e20425b5c3671b29159628d856496cf193c895487d8d562fc2031c49f00c5149e250887c8597149c1654b658c2a3632188c2c906212c9e32984ca93572f948f043dd8b8e0f7247ac4c5135521d643a88f49187193c46148918c9e332235bc341164d0c9619288908b7b1adc2de4a2f8a7228ba447c539111d2d7e2d3902896b717ec8df4b5786462d024d3c537134d20163078804969f185497b400f801e35525a6c60323752cfe3278d4e967b1c5c35b85fb0db20ca48df401d895a00749114b35847a11740d791a50fbd279e299808a929712b405e4941844649fa101c20303fa0b54412435186a20d2c07148ff8cfa18f2479c9e7129601b447f421f830a24742fa8001083a087c111821d166a3f8a160c94112f601b4479421f8bea000420e8185123a087c1608b3988ba279a59ac64d1b1119de004867690cf219c10c821b1cc52c7e0c3818512a625dc58f8a5314552cb610c82231e4926ae59689230d7e26aa528c00924d111be2378a511201292e06980d905ba292a597c0f514c12b4e0c28ad2965b1b144914379804a2ab4059837880c7128c24e84a100c52ca62fb85eb26852c9e2d1815c964b14d40714b23818a3b92590c531095a022a536c52f1a312786711823d1bbd236e4f088da9323195453649018126120c52444ff89fe022a31bc9e1163d01ae31b894d120201ac4c84947928e23ec035898a963f294c6ef4b1d811614d405f80bd04e6301a553c187154d2c062f885f50d292b4e7458eb705223b6a395c63d1305018e01185eb030e06142f8863d096207f443e89e100c506062f58187030a17c4004853303021caa567c5930b192b062fa85f10d152afe2f58187030a17c48ea81fd04ea18f2475c5410dee03a238cc5390e321b1a2c8c17b02f223aa2b2c5650b2126f629c80d2925303e4074490d830e24a2093c12711e24a6c48649318a6e035a332c66512bd1ff60c292aa8fb306141b190fe80831ff402089788e53160c0684063893e008c0008063030e06140fe887d024e1f645544153801217c464d85d502a217dc2f58187000217d40c2868d0d1611bc233823706a2114c24e849f0946093c2a4806304ce190401287290e12036c43e81271552054c3ecce071b921f647254153824e17ac1cb8187030a054c51589de90fb127c2518025126224320a9c00100c617dc2f585f5030a17c431188fd10fa25dc48e8d6f02a526e60c3834d26251bae37589bd140d1bae3758a0b0dd226e2508c34d03ed278655f8a110c46278255fc6210c4a277a554c187030a390c8f38e12926312749649266924b18842b4444b894a07fc22548ed926e25da3dec0070f7919964b4866512a501063fe804112491ff6476803b0ff923b6476803f12611ff602088fe8ccf070c01285f10bd619041cb85f70bea06144a286610ffa2aa447f46618cce19824a2c187030a3a6c74581c71b9501064a2804111e5162e4bf858b12f5261e0c2822f130e27f255ec187030a09cc00c81f88b1725dc2cc858a95730614492892f1239261e0c28a09130e2ae44f148d78bee17c446b4153807e19940a94983830e0614170802303f919864c18661130d1e5625787949207061448188f3120223f455cc39f123923064e184a5138121d635085eb0be248ac31e8267093e1c7a3cac5f50be2128c1bc80830d1d0de60c385f50be2128c553868e814f1e5442e88c1014e118421883788b1b16342b38874800b001448f4ab788de00042fa85f1012a12bc34740b588de000412380b5012923d635085eb030e06142f8922b0c7a0fcc0fc48ef830e00040c2826703f233ec12746378c6e250c03788ee8c6f01c403688f4837700240c381850c6e06ea556c4af09560092555c0010122128c04c4aa9801609da553c269049d29e61e0895c94c3061c0c2920e94bb05dc6fe81cf1fc929662f585f10c8612ac1c84a53830e061452981cf03aa3bda529c187030a3c0c0e38f149433274c37389ce8dd71b9c37589be937b286437689bc944f17c41da853d144d2946257868a949f032c0964a27813e17c464d932b076d284e0c38a2693e7061c4f949a98a3615943be85908ccf19943338a128adf061c0c2896913be260c2b789a89497061466c4a4988de022a51dd15b19011c86390808a9457384469c4a2786860af2439c56510e5162e0bd851d0b1528362bd85a5011526d629e83f692571694075400d801a24562458e390392383a47cd23f1496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc045849d09460e5c16c909f192a0f0496c8e2e85b305bc04f85f71a2e0dac2f585ad0ac21304297808b093a0e5c25084a3098a13ac229835700b6164c1d4883d108244d488d8851162e3e147ca8b1b0fbe288c8938335085a23ec4e69187223105be71e835700b617dc2f8816f1c22130416c83d50b260f7c4e289cb0a9e10147cb89c3127a269c1d943df8bee130c260852f013e17c43ad83f7127a0f7c1d9459380b6061c7ba87d501fd0fde2fb84c3098214bc262809f030e06142f8875b09e224f41d981c901160ee41f0935703fa1d244b343d58bee445485442d982de38f42fb84c309d6130426282d9066a0f541ab84c5227210ac70043d59f320bec834433586ae1d242f18b4b108a0ea420281151f310b662fb816f0982131471e835700b627144e5833505b10d5e329865120d10b6616c8593110e445c5a5935711a6446c24484050ace0ef492c8d8120d220a48c38356866b016c4e585f70982131426184eb00021ab439f873513a62744418862f0b5e067c51b89b1090e0ce492483bd066a055485b433582ea164c22e85450a9e33e464642d9830e40cc2a78f7482df38f4594805b013e150c2b085a90b5616942e385c5127a25ac262816f1f3241a4854865305f627144e4839f26ae270435686b107ee42dc2de90b882df13142c78e3d00b619440b78a0b139227d44a787770e820cd43ad873302ea117422a8a0905b21b445038b4b26ae10a429483d489e341ac17d8f9a82df1944262858f0b8e38f4594805b0bee00042f8816f0dca1bfc004872d111e26d427989b70ef21b9c51b89c102ea0e7c28e84f110d62fd489c49b780b627444f1839f0eb51cb63288e3d00b616f416c84f30e5a274450d875b0e82390a396c05b09e638f432886e713a61cb472190af0eaa42b2373c75b0e6e390a279c9c513fe1ccc4fe42d9813e1d7a0b7c4c500b605bc27989c513fe1ccc37686e713fa26dc4fd82d9145d13ce35886511c7a390c6bd8d7d22964d5c212842909e5390e1cf935682df061c0b7903a9c7b2ca402d809f0bee061c2fa85f11a9a3e5484f9065205e27143ea85610b5216942e385c5127a272484e839f13821a2c1fb863514321bfc0b7481b830a206c7ee4e2580360392708c05b030a3d8c7ee87d51fe1383e260852f0985381e26886fb8bee242c27e82e487431aec26083a10f2516ce2d986fa824b0d340928a2c8a171aec2854e019c020bdc17c8f8e9c0341b417d8f9c9bef193c5c94db38dfe36cc3844dc788fa484a6dbc8c322ba47ba1d5c3ab116d32d635d8cb50ab213026dac65708321b0e23386c288f30f6426f836b072911a62348478961f14341ecc4df161e0e6a1ebc3d907ad365625780949adb154c54f44d18cae107420f8467174911c62f785f30d1d0f6626883d907290f5e1eb879f1b2a2e942388d6c87af0e4c2f984bf1b6a0f5c57884c29b6b179c1cb4dad9bba384c11e8e20920b224c00948e18eaa42d2405cda9094a0e3c1ec88e10979160626f880a8af7141426f857b0b4e476a194c581120909762f7825d06521b626d4c57b0b0212f26d3c08b0a6614e48ed4af189a22e923adc75b20ce0be47c4475b85f60bdc7cb432986521d92282c4df09790eae2f984c0872713e428287b3072636542f38af08727141427c87b308ca0eac3ad8ba507252bc628284f90f662bc41eb839695e3141427c87b30eb62e945784d958f3e2e9420c4d899712466226bc6010d7246342be80e6888b022c6c484450bfa0ffa222c4d7088936360c2818703f9362626b92028a23086c3b642df85be49a227fc51109fd35c61f5808a8f6710f43d940c3818624242ef8375251535be11b88049adb2a7c0454d658c5e0d540714d618e1a461223fc47f02751406280808a9abf18149a14d338c8e143c26291650f252ee642a8bb88a17142c69983009ab71aec9a14b778c3612fc5bb84c284e3183464d82710769355630c83010a162ddc25f4409806a157c2044d219a023e3a48ac64b1c65122e48a848b1a42075482046fb8df62b1a6a8c237223934e621a8d3895b310d456c838899ff0f448da8cfe9a9f1dcc1278694974b15645d24d3b9a762aba6a6cd4d05f60bdc7ca4d4da3863e1a69dcbe30ee61a3c1b392ee94871d5452146bf84321afa69cd17f0c5934860e3848a9a3341dc83e917d20f534468328f2b047a40ba67fc1cf0c5111ce23982e299f741944ccc0c51f0d144e4338e57165a3be21f1c3b3076e144c4cc427187c6022a118d1ed046209c434741dd83b6077402e4cef8432458c8b34cd9843210b46648c1a999730bc688887c96b72d6c6af923e9993202440087ab0fe6454c02383890016063a5a3ceab1d1a086c76d42d185a22d1a654c267220130b62a188d09843086c8db4bbd98422ef43628c2c95172a2c92e47698ed220b2644c3b924ad31d63588651111531c60e4823d22b131ae5b78c6b24a931b635686531101319e229934884e703d496c802704e601f40fd836505b62a040684c63870213f445646e389d60e1203fc027004201fc13486e2987b143c75d4c2b8ca6194475247dd8c9a449c215916a8ce31aec25f84c30c1617ec3ee85bd0e2e134c338901b07e618f25fcc64f14292fc6358865317252ece3298bb297cb194c1578bdb85ee29ba5ebc4eb24792f5646280e717a313ac2a18c54978f) (q (ReplayFast.packedGroup 6 0x17b42d485ab071e03aa01dc5f500021074038809f030e06142f885c70876129c25484a5045e2e141d9875b12a23334345814f17c6143c481892f007623b2038c51700b600042fa8185138a01c420e842102de262c1fe86350bda10ec11682cc8c6b01c400085f5084205bc2f885a90d2917b604f85f71216022a116c2130be20edc00085f5083a061421d84a9094a08b448143fd830a2edc21d84a9045e23ec4ba822d80de144a0b7c5f5000201c4210841d00b6271428b8187030a17c4666822d12ea0ff4345816f094e2eda1fec00100b6346c51b85f7030a16a41a98aa7121623ec548806d0a2505be00085f500e2108468d816e80e3027c2f680710ac201542d483fd02df05bc07543fd80e2027c2b085a9160101c6000805b0bda28dc4e28517013e1a9c29a83fd0b5e022c31a898b00e2027c29a808b0bd6061c2fa81850be21a3c4c2871f094e12ac4ad8aad14a60e5c1d989c11456377a31ac5af000228dc4e291030cf62f8c1a989cd0dea2a9c47789cf14b218d447d43fd8a2e016c4e280010bda28dc2d085f50be2274c5808341220605bc34589b10aa2239c3f283fc8aa3016c4e585f7233e1cc437286e913a2273c51784c087fb440c02d86b700da23ec2a883fd157a495a353c5f7098518d64ad806d14a6188448f45ed89e2145c2dec5f701ba130a28bc5f50be2104427cc4d10d2913c604f85ab0ac113460c385f50be20d444fc441196ea0fde072862f01c50e3e34a816f830e17d42f88ccd220617b43454095818a00f202ac09f1b3d00f604f80010bea17c40b783f7007a08dc02a8095083a1a3c34a84a70b52060e37d808a812b01541fb816f0002169c5af8e0680ab015404f816f012a285c234409580aa0fdc04f803d046e060c0b785f50002107404a84a91629060e000851680ab05bc1fb8183082200f42d28055096608dc2fb85eb0bea06142f8868f0d2a129c5db8a0d196a1dcc1b1836501ae0a9c36c869b14d9060e0b783f7013e16940c18c6884d717ac2f8863d030e061401181fd11b6049c7184183800217d49984055800214cc268809f0b4a14cc04582370bea17c420884a70d1d00f61fb816f00b600042fa8185007a09ac2d28055083a060c2998a910d4d060e01e805b07ee09ac000816f0bea015420e87e7138216940c289cf0306283454884a7124208bc4e689750c3e16f47f9418389fa09aa02ac05b007a0fdc135809f0b4a12cc4e385f70bd60154275898b02de061c2298b5f0d120dac23389c313a627040458cb5070613e4299902f213a429c0c189ce84d70fdc0b7809f0bee09ac1c785a708ce2bf4045438f80b600f41c783f704d6289c0b780010bea17c420e84f1094a1b9c4da86350d151b9e0c2843f0d4f08bc4ba85bd1fba4a547fa45bd8b2641b41118e9e8b27086c10c8eb689e300f402d89c5000205bc2fa841d13920fdc1358a270bee27041cf8f9720ce1f2440487f3097e108c2628539071a427421c8ba4871f0fdc1358a2700b600f44e4898b02de17dc00085f5030a16a4344841d138a12fc4d3853913822a441cf891d059b08bc4ba426b80b600f44e4898b07ee05bc2fb85eb000217d42f889cf04d616a4344867b083a0edc4e289cd097e269c4e0863d073e187c855426b80b600f44e4898b07ee05bc04f85f70be21bfc50c8fa120e21f244018809220e1fcc13585a708ce022c25f8af112762fbc85389c10b264a14858426b830e40ec0c28ff9139200042fa85f1083a0edc4e2842321620e7c0d7937713820e240e390bf214e38dc1c792c6807b0fdc0b785f7000217d42f882cd09e21b9c20e85bd0b561cb401e86ff12d900f6000816f0bea10742de85c707ee2b0413586a70e8200f4607869b0e2e1cd23a0c5f1076e016c3a084f28d4f18d435347418eb61cfc39989b714111cfe505839f13c91cd600481850b0628bc06c472d8be21b9c2fa82cd0d291b9e27883f702de169c04f8467162913c61fb816f013e1694278846718d1164e2f585f111fd13c62f883f7000205bc2fa841d0fce0ecc3ad84230bee17ac25980551a9a13ac62c809f07ee16940b7881b059a17ac25980010bea10743f38593011614cc65a85f10846061c278863d0c861a5c0e18e010c961fb410d901f235a45622c9c5f1000217d420e8335894e1a2a166c81b07ee05bc2fb85eb000217d42f885a9066a12cc02a8d4d0dce10743f383b30eb60b345f18cb509f61bd42c98921077e13c2166c00102de17d41fb83350bee027c2d485eb096601546a686e7083a20c450e8943059a3e1478e810500d6249c254805916390b362fb83f7013e16a42f58335096601546a685f10dce00040b785f5083a1f9c1d9875b131a0f044188a1d13260bec1758ee700d612a458e8bb500b22edc4cb8927059a2442373c09f09662d7c344836b131e264c1c1898c866b0fdc2d4816f0bee00042fa85bd083a0cd4072890b09a116f62f883f70bee12fc1b0875b103605bc0c28411134e285c54885931c022e141178223126d164e0c28a911c022e14117932c87ef0b640b743df83162b4219ac47b16e90b662fb80010bea34bc261416f80b617dc0b782d9066a0f5468b83df1f2e1f5483343df8bee1304297809f13d90f5604f85a70ac10cd616c809f215224f42b083d485b305bc229809f0bee17ac68b84eb0b5a0dac2b084c1098a) (ReplayFast.packedGroup 6 0x18743108ca912b5018e28f80070ede1b9401d806900b6027c55b808b00c62714042893b138102162cc839f016221b427b406382f21dec00386e50076016c23d8679010a0f544e688fb1396126c0318565138214dc4e3428580b6001c12a89d30dee273c31789c90a3e00ec3b7809f050a03941478ab70b710a3e00386e50076016c00086890cf6271404989cd157a12344ad93510c420df2142c00100b628dc003825513a61bdc4e7862f13921b9401d8069057e0b5c16a869112b60a1419e898b0d1219ec4e289cd091a2492142c59d02ba0cdc3f04255800e1b9401d806900b617dc00085f10ece090c37f80e1146e168c12a42438076016c00386e500d2000437c89c90b36090c0b68a3704ab0d043cc42438ece00ec04f85f7000217d42f884c3097e158429c8469083a0cd45d2422b8ece001c01d809f0bea06142f88237156e1a54241808b045600242a08718845700ec04f84830116001c033c5f70be213ec37f40078076016c2fb85f50be2001c1aa80670d2a11ec11589b101c2345a115c05b000e0d544e985f10bea019c34a803b08f60f544e585951316021447d825502f6027c3e88ab70116146419f868d0eee00f40c3818504560abc15581ab233e256c47188e9037609d48e68c9f139e1c4c388861d051e07ec16d899a8457016c003835513a617c42fa80670d2a00ec23d83d5139616544c5808511f6095455b87d100d2027c40886e91b4e273a033c05b000e00ec04789c5010623ec24780690002019c4dc890d14221a44004895b139e097c3de406780b6001c01d808f138a0d544e98069013e26c411582430116175c4e084fd1392019c99480b08487016c003835513a60cec01d808f138a020c47d848f02f6167c2fa85f10d161ddc03480010956129c4e0841d138613c44e585670b1a233c29589c901ba245a115c007030705b401d400780b6001c4e9818317c616bc4b6418380b6001c4e98001146e00ec04f898b01320244555847b090619e464c83d5158e1dcc4e6851913960d941b382570b2e016c4d8898b067a00ec034803d000206140ae87e10fc648bc4078243055606ac4ad8abd23b24db434840078002016c01d809f0ece060c00380991556120c045822b139203942a08a188457027c01d848318d1001e000805b146e00ec034818703060a144d886b70fc248bc3f283410eee05d40c2834b12da091c15e81f701be0db400482d312b61a444e7899b0a5a0b441889239000e25d449688fb00ae08aa142c00100b628dc1a085a30ece00ec034809f0bea17c437686e90d6e27244e787e50a660024473846f011616942a841838002016c51b83410b4600ec034879882df061c93241138706271a04ac6b51765018e24b861f0ad100ee04a803b050a018c01d809f0b5a044c23285008227025401d85ad013e044c603836b09d6114c2f581870be205bc25184a1024e1904287867711b6385471f89e121322a62089c03b0b5a02540c180e302e20d9c1b2809f06d6044c0c291d909ce008a0c1c03b013e0dac2758063012a114c0b785d50946128423280230a1e060c16a91d506ce07da0c1c023055217ac0c385f10c82049c99088db1c2a38fc4f08a9882df00ec2d6809f0305044e03180950076027c0c3910308ce0d4423b81710116039407181058a060af2031c0950076041408985c719aa0394881818706a2038c2a482bd0df2018a089c03b013e05bc01d80950fde00ec0828689012a044c0a2896c820b025401d809f020a05bc142cba101c905be2d685010909044e04f85f70be2121427f91b1020e0ed2082c095082200ec25085f50be21a3204ac03b0bea17c404a85b516ea3354082811309421a3204ac095020b00ec233810505b1025604a803b00b6027c2fb800107aa05bc1428a371396262c0ba8597067a0f4c776815b198a15143d280711a2e10ec089836b1dd6121c25184a1138220a447d89cd078a0f0c48f43d382de016c142803b128e01c42518112850b00ec1ea809508a617dc68b84eb08423e2c32891150a1e1d6c7c98ae7187505be04a803b08a617dc2f581870be208dc66691030d1219f40b7843b0eb613cc14281130b5a03ac15483d316562d4c4b683b90dfe19040128491147e07fc6a6428589e600ec34483d5093a0a141fe89ea89e700f417b80fe850b108c2f5803b093e0e5c6a684a30eb61a2411b8453007a13cc28b828501d613ac1d4902d2242070c4d98025147e28543a589dc8a2f26fc3a389ba89e700ec24f823708a60aa41a583d316a60de44d98a70887711f4235811287fb00f42fb818505ee1d1c39e8f61143613042df85bd135d05be0c3803b0d1233341ea805b013e272c4e987310eca2742089c09f0be2022c24285350a7e0ed2082c5a70bd901c62fb880c8077145c038803b02de0ff421d811309e225ac4a68105019624ca21dc3fd02de10ec0c28f61007a016c2fb896b0b7a26842df89f109e516f614884e11f2110ee038842185ee00f21fec07107fa1d6c01d803d05f20bdc772845d1f150ff60b785f117d905be01e80c502de01c401e82f7007601c42f88ee51f161174905875a82df027c01d856113ee01c401e85f7098205bc261422d8a1e2f8a0b7c0010e8e1cf44ff89fd0c5e16fc8b982791341044e4fb80710a2e044c2de894c807717d40008421083a145c2f8803b176e))) (q (ReplayFast.packedGroup 6 0x25200fc0050002169c2da8132803310ac72540078cc22c4a002c007007600640478453046e029c002809f003e0ee41b580eb01ca0aa429f8b5308da1d6a00fc03b000e00640438453010608dc0538005088e1d6c00f84eb205a070c0e3802500e1007e01d80070032021c0478689013e17dc00085f101ca25b437f85411201006600380050bd6061c2f88019003e0ecc3ad803d06960154033851501be07dc15e8027001201c432183c700c5019e000803b003205b4049803d000a17c400f83b30eb6020c05380e505ae2af484b81c724ae01c202ac03b007a00640b682a9000a17c400f83b30eb6163c0038237014e01a44a489d704120ccc0ae84eb0fca25b447386e50ede468439f403d803200ec0b6850901d5007e00c8083014e001401d80010772007c0e481c700c601c41f88d4d007a0aa40b685070036024a01ec0a7000e08dc0d987f90fe60e2c262896a803f0064003803b0002061401e801f03f205b4570401f807a001c133801f0a0e006200fc2e1003d00f600c80a7000a00ec034803d12c2060c49f833300aa0aa41578c050fca03ac47385af234225ba02ac001007600640c18093013601541dc85c50106001c11b80a7000a027c2f883e30eb608245d884eb1c4a01c202ac06712be00042fa841d12c2020c002803d0bee17ac0c282f91f1610144b38055097e4d0c26285bd2409019e21080048033001401e82f7007a001417c806700c6020c05381c9000e08dc01e86b522b202b4053806700c6020c0e48019000a00042fa874b0ca2259c7c5841d12760dca056c0a700ce018c04181c90032001c01d824d000a17ac2f883b312ba1d6c1df8cf3212e35341bc88568107001401e818505f21762031c005007a0bdc0314071800a00f417c82f71bd1006603380070076091c0c3818503f60b5417080e9013e01c40458187000e00ec1238067030a07ec16a8d8d0a62260c2ba801880e3061c003803b048e019c0c281fb05c20b546c681c3046e029c0028c0101661d6c01181af01d20ee499787f880cf001c01d824d048e08dc0538005013e01c40e1806701160c2c3dc87730eb606bc3fc88450106002437b86f517be4752041c6a10bee17ac2f888750c7a0b541dc92af0239019e03880070076093404180ad0cf606ec03381f709fa24a2056c5eb0bea17c4345863d0e361dca041c5f70bea06142f8853d0c720fd4298868b03f20472038c09f0bd617c4038800914b2190c49d808a80e3001c01d824d048e08dc002809f000206142f8805d015a020c058808b0d4226cc88684a5077235346228b85045e38043328d3900e102c6003803b049a17ac0c385f10162190c299871b0a820af407440b18bee17c429e85d70a620e44486867b0dfd02b6003803b049a027c2f58187000217c404980b1011602b415e85030e36039429f8642816312b44d940ad800e02b4299871b12d902b604f85eb0be2190c59080ea80e3029c002803d013e17ac2f880710392071c031863f0c8214f404583f305f237a2031c005007a0be47c640078bea17c400380630d1d01c6002803d030a02c2031c03b013e17dc03880630076027c23485f7161200ec04f84d508d1018e1ea8d17098214bc52440078076027c0038063011602b450b40b185f23d82056c03b013e001c0318c68814f13cc0024063807600040c180710131001e00084a11b29001601d809f0bee001c031822b0ede1dc40028ab70116140c475811c800b001c11587710ede016c031803b00d2027c2fb80010bea1a2433d8247139a056c08e8009015a23ac041808b11f600144ad80a70c462704252841d09e2130a053c03d00b6018c4d8803b048e001c11587710ede17dc0ad811d0012017418480a70cf627343be80ad02f2020c47d817b00d200144ad82c30f860ab407f81850d3a229c4548bc903ae2e6c01c8219059900160c3818503f6475430e8004814f016c01d80ad010623ec04f800704561dbc2fb80630ee2056c08e88eb011605e434489c51392166433d89cd091a01a442e80a701622302056c05b04561a244e2815b13921664003876f0bee018c3b8811d136200ec034809f000228dc19c815d0fc6217405889c10a7a02b4045415b80b608ac34489c50cf62734246877d000e1dbc03189b10dca00ec034809f00021bd44e782c7048628dc04981750b420ce459089c10b7614a445e88c723261e943cb846102b6100c2a385611395090e418822b80b6018c4d880070dca00ec2fb80010bea17c44e987090e021ddc115833b0012262c123824d00ba0c24121808301ba023c47d8691138a1a2c8d081bb12b6164416288e904be327a121c05b13a608ac4c580630bee001c2f887010e1214cc4d8833b0dca00ec034809f000228dc48085a3010e467c4e288e70fca3012031c0070dca00ec034805b0002018c1ad8243139e094431780e113a628dc2d187988487001c02d86f70486274a128c063000e016c2fb85f10e161bfc12886890cf2262c12b89cc84a3016c4e280070be217dc38586ff0ede272428f80630dca00ec034809f00020ad404289c104a205e407280ad0a7e022a128c251030e17d40c285f113161a3c129895b0c7207ea0bcc03b00b619ec04189cd04c623ea031c0070dca016c000818504aa274c31786f71392273c14280db0d220ad403186890cf627144e6848d0ad2) (q (ReplayFast.packedGroup 6 0xbdc8db40bd803e001405e930f175d02ce00280710002028e09980a30b6e027c04585f71631028e00280711866007c2f885f509f101c600280610286046417f834301c50186002809f01a202cc04580e100e2028c0b4806081c30014000930a81671354069403d800a027c000803d016621bc07080f701161dcc34d812b01fa03442df80d281fb17dc2f8853501b61c1207bc5b70b5203da070c01f000a027c2fa85f101fa03842d8808b0a6a057c27c40e181c203f4002809f02c624a404540e181fa02cc01e8005013e03841b681050ec6058c269808a81c317dc0c385f1057a038437f4105813e17dc2f5836d05a61b7c3b140fd816621bc01e8005013e17dc2f58187000204ac1968763020e022c07e819f0dbe044c169810482272c9407ec5f70be203f2083c0b301ee00f42fb85f10b4a03f637f816f01d503de0028001025a04cc19682fe8167027c1b18764812b001400080c9025604b4434892a807b027c01e8764810700140b1818700020bfc15e892b0265019e00f80050002059c04940618b4a039201ec03d000a027c0c38001065a0c8c09581310b561c8201ec1850b06001404f80010ec60cb4191812b026216ac519808a803f007c0308067007a0614394808300ce025400f8061007a0024002809f030e17d40c285f1045e1f64059808b0a664c7407280e90a92243437b871b1afe1a32059c0670002127449c40838106019c04a801f00c200f404f80b1937a022a041c067003e018401e800908a600140c384a1093a128c8fb80230082001c33389351d523a6c29386530106475407280e306ce1be40fb40879b9638ec2168e4480cf019c01e808709c2143c5284087800a050400f8061013e019c2d6803d0a66022c2518023093a128400485f70bd6061c0c285f10d8e035c2c187d7000e021c320868323aa0d9c26082bd0236038a043c01f00c2128c0118187030a363409385271c2e38240e48e4a80cf007c030803d0012001404f80010bea061407280e902c6046c486806719221c640454067807a002400f8061000a0394074890d0dee058c98e85f1076a12142508152803f00f404f836b003e041a030c001010e03740028067025a04ac04f803d0a8216b4045849d0946018425080df00121c545ab8041000e199c07a84b3000a0404000818501b2292c03886bd06ce2dac8ec831880cf1a6c01e80090192021c04f85410b5a022c25085eb0bee17d42f880f501961b84248818112b21904133868c803f007c03383210129021e07a8086815b25cc4ba897904f20dfa053c8f712e200fc4cf40878be20ed42fb8087097d025600280010129021e01e8541000a027c00080cb010e022c04ac1630b4e04b2043c4c5007a114c04f85eb000206142e384a1093a128c41b8061045e010404380070da21d7a043cdcb1d8634a4765408382a2057c64e8e6280cf00140b1801f01d60d0c17f406392ce258c478896912ca05ec4d4405991ea018c4d1403d807a13f402c803d0baa019c2fb85eb0be2020c07280e90cf21bfc508890d0c862352041c0f90079016601e80f9010e01640338453000a4c7407281510105021e27e803c80b300f404a80590a6a140c6b24059812a00f42e28059158e0d5407540598be2019c1da8087007a175400285f700021c1415c80a704ca03e40138ca701ca02f41b7826f05fe02b43dd8059026102b600280010bea107c08d8064814f00142fb890b263902562f885f50d3e00f42fa85f1012a03ec053409580ce00f404380950bd617c431e85f514c2029e61f868c812b17541ba80fd194d021e2f585f100ce18f401e81870bea06140fe80fb0046298450782d501c603a428183550d1900f60338453000a027c2fb85eb0be200f40a8816102be058c04584a1093a128c1cb808301ba036c1da811d0e0a1bac04a82e10bd617c4033809f000a00f40b1808b094218f4229815102be128c041849d072e03741da85f701b61c140b0811d0dd6021c04ac5eb0be218f40c3818511b6009480c905d21b643a472781c714f1020e2f585f10c7a061c011826b1b1a236c0938e151c46377c4f0865305ee227a01ec067000a027c0008083040e007c09581330116246c25084a3007a03dc053408380ce001404f85eb000217c4041801f025604cc045891b0942128c31e8087014e050c04a40a7804a236c2f585f10c7a0e5c00280010266039413581271c4638e417b89c1138612cc089409580ce027c041801f01160004002812b0bd617c4250863d010e236c099891b0bee06140648b6301961b7c3b187d7000e43f476c90170d7e4242043c067165e2afa041c067013e17ac0c381850be2020c2d6808b09421274251863d010e07ec047c36706de0bfa043c5eb0be218f400285f511b60094043832102420bfc1bd83490d19021e0008061010e0c7c3ae836705fd021e0008061030e06140208dc91d323a2476c81c70cc9020e033809f0bee17ac0c38001030a17c4075834314260bfc03886ff06de0c8418f8323193219e436d849d094621d4030804103f6001c3338ad312ad019e002809f0bee17c41b5849f00ce326404586ff02c627cc00f40678a7e175c29b85f70bd6061403382d319e20a9c069869b152901c618e82fe80cf14fc498406391ea248c3608a0080ab061452e80fe807b00242f585f10942128c395403b85ee) (ReplayFast.packedGroup 6 0x310435081fd024e0064006803d00022574478896100de376c1df8dd8800300f40048007095e002c2558023003e001462080010bea129c20e8185030e1a840fe8127003200346d685eb072e17c41d9848b1456275c47e89d500de340a01ec019001a002400384af001612ac0c2818700461a840fe8127003e001462089e11c29006600f80050012001c2578c41001619ec268400d8012001c257800b095606140c380230d4207f40938001003e17d4253841d0bd60e5c2f883b3122225544c7898d001a2aa4515801880370bdc9194007801600242e3801f000a027c0c380010bea17c4345868f046e2f8c1a98781003600f40af8795083a333412785490962099c8fb83b905fa1d9400382ed0012171c0c282a90f9a296402080f70a26294c4a94041830e061402090e72012412c48e8b42808331f40c3804100aa03fc265903680ab06140d98b530fea11748a990111da6363c8454041830e06147258ed920b2405c04e81c7241900f600f80090b8e17d42f8868b0d1e002c00285eb030e061425284a91882008c6378641024e015c07482a90f9a236c135803d1c2a388c3298bda80370fdc005c0f500160104030850f0002007c2fa8009094e107400d84af012617ac25583970be20ecc27585c7000a027c2fb8187030a1a8435289851a9e06841b187d90eca47dc8c687fd00b2015416088f3043e4d745a340558be2007c1d9818500a9006e259801a80c3010402bc0090b8e007c2fa85f10d1608b43474041801600242e3801f0bee17ac2fa85f1076e03ac16b804109561a2c3e6887526860fea020c00b01d6010416b801f0be20edc00481870002061435284af186a024c80e806b030e40742f58009094e0e5c257801f000217d40c285f10e3e1a541a7805d188a08bc02ac513163d010600580eb05ae0aa4004801f0be20edc2e38005013e17dc2f58187000217d40c280570d161a3c15c87cd03f221d446d8041203a33342a48aa7007a023c3b082c10256032406586df07321d8c2b7898700b2198c87e40418be2007c2fa868f046e002400281870002061405a8c4100ba12a40578143025604b488f8b5705ce001c80b8e4b1db242440d69058807b236c00f85f1076e18dc84b8f4680170024002815f01b6058406e80f5007a0dbc04786a500ae002400f8005013e17dc0c385f5030a17c437287050f2a1a3c11b8c6f0a921d8400584a50eca001c0208513173a25d2020c5f50002007c20e80050ec217c41db8055026201042a18ed31d9624d4754845d22f501562fa85eb0002007c20e80050ec217c41db8009090e061406480cb02360e6c0318945014e02b40c5891d26ba2ce4808400b800a1d8400f85f1076e002424385eb0c82124435e81ff00c20324065811b0ade018c3be805502f6002c4c0897d10e625fa02ac05511fa23ec17b8b588017015400f85f1076e17dc2f581870bea06140bd80650016125410c827680cb002424389db13ba15944ec4061803e17ac2f88641076e0014080809f030e06143b28ab91206261c18d8779103e15dc1bb813b00aa46742c5821b0cc612544ef403d803e17c406e800502c2036c0af80090bee061c127803d0e0a1c7c1c28490807b00140af80648013007c2f8803d0012001404f80010bea019c030808b016603ac09985a9071d018607c806080cf018404f85b9011e01a401e806711ae018405980eb012a08d406c4069807a007c2f8800900c2001404f8187000217d429d808b019602cc070812d01d6023c2d4901d0d29019e030809f00ce0d9c1b78375010616e2033c03d0012007c2fa85f100ca25b40758695069e05ba032c01f000a061c2fa85f102c605846a74057803e17d42f8868f0d160d544b6403d80c2007c002809f000217d42f88535011616c42d285af02660dec34a401b800a0004527400980c2007c002809f0002002429a808b0b6216945d7837b02650026030801f000a027c00085f1076e002429f808b02ce019c5d7801b04d20f74572896d11ae2cac04a8b630282036418f8d3100c90026030803d003e001404f8001014601c400485410116163c070816700ce04cc5d78abd0b5225b400f8005175e015c03485f70be21b943848b2b06120c9c05887790226046404289e50e662702038c0a300c2007c002809f0bee00042f880710e0a1bfc16b8c3302be2a9462085a902562cac045814701f602f2038c01f000a0004083807102ca0262038c107069601c2083c06100e20b5c486816e8147028c00f85f100c2001404f85f702be2a944b6837b0dfe16a42dc40a3811e081c0348061007a007c0028101013e1504045858f0146059c0dd8baf068a19ec48c82ff06120c7c0388a130dca02c43bc8113023202144ce894913ca257408389768233007c002810113fe25344d08961020e25ea089c0050202253c50589a512fe2594083c17502ae0d04164825924f502c600f89fd13c62824042c51d010901c6572800480c301c403040a3803e001400085f50be2059c0498baf06f616a434f4061800a00040518061000a027c083811b0b5602c2083c09f00c2039407ec5a513cd02ce0b1800480af061419580571511018601e80050bee17ac0c280610166046c07e86d901ae36bc36341058b4a2b5207ec00500c202cc08d83cd01c903de0c381851baa36e46eb8dd11ba6377c10c81c90ca6)))) (q (q (ReplayFast.packedGroup 6 0x1c0c5458fb8816303dc7de83811f7e027c083809309d601bc7d78df1078247f49248843098a22e460b80bd1f7217fc05840f7813e1ae430180f724323e9207bc09f012603dc0ef8bd881ef0e0404f86030d7201bc7d78fbf020e024c2758df123fa20f4421913511723e6435986f30e1602c47dc85dd098a0a9436f40b18c1e078431f929d0f9d027e287809f012602c47d280f71f3202e49a184df0bde10da07bc11901633efc04f8fb9020e13ac0378faf01622a2c7de40b18162070c07b40b189d63da404f8fb9016237c40378faf09c2032466b40f789d63da404f8fb9016237c4037809f18c5032614692e0816301bc0898fae813f143c7b480b10126183c08384eb00de3ebc7df8f99013e07ac40280c91f7a1a6405b9371108a02e451283a68193000435986b90bf617e43248a15116a1bcc38586750c7d027e7b480b11be2037c04f80c91f4a1e7425a86f08193027c7de8f99052203247df409f800201bc7d78fbf1f32024c30784eb0d7217ec2fc864901f6027a058c0b10126183c92881211f4a01bc7d780ff1f7a3e6414884eb01ed048607f8fbd1f320a4404992991be2032627580c881ff1ae42fd80ff26863e92083c0930552041c09081df0261048600081071f32024c275806f1f5e37c40908fbd0d5e04ac7dc9255078e20f48908877142a19240a38fbf0d7618642fc86051f7647047d2414785524bcc0e181318c2a06fa095c2a9172d048603781070552024c35c81210c3213ec564864902563ee40988fa509ba18cc6068298826301bc7d78f9909d63932095c0010c32078453a871716e628d42e886808243041c1548f9901263efc3598b9702320004275806f1f5e3ee40498cb10c9218545ca4107820e3e94154812102563ee4049861500de3ebc2758f691f323ef41488c6b1be2024c62f84df01ea1b1a096c4df0ddd04ae7b481071f4a024c0378faf0c1e04847de82a91f320a4427581bf038603de0c887eb224203dc1d3412791063352090c107023318ec7d241079ed23e64275806f1f5e0e040838fb9077e143c7df81191f7a0a4427e8c6b1be222c408ed2f318fe064208ccfb9055213ac0378faf022637c408c828d09c24b8208ccf9901721ae47df8f990d66024c30a8001037e17e40e1864917fd044e5858fba820f3da41548f99012613ac0378faf0c1e4a646f880ff1f7a0a4415491fd107a454c5fd40ff8002024c94c8df10c1e3e64275806f1f5e1ae42fd85f90c9202c407dc6b3197903260378faf07821aac8fe883d2242454c89a8a1503260e2432f8fba812713ac7bd80931f7203247cc80fb1f4a03fc7b481071f7a02c40378faf182e22ec42284df192e0e9a083c0fb1f4a13ac7bd80931f7203247cc80ff1ed2181491440ff80de3ebc0e4819d0772137c05c839881f703240498fb900de3ebc7bd84eb077e49b40ce8f6903862f647de8a8b016103260648f7a8127024c7d2850f00de3ebc2758fbf1f76192c47280f787724ac2070c4df258d032607b8f9881273dec06486090a1e3e6407b80931f7a17fc275806f1f5e3efc07d8df114d20b7c05b80e081f70f0405b88e481ef0abc05840e18d564dc450a8845220e0e9c62181b0819318240588f691ef6024c7de8f990192131432d8fba819313ac0498fbd1ed23e64157806f1f5e0a4457a81c30dca02f47dd864b11ca02e451240bd93120b7c06b40938c12024c058c50f1f7d02961f9808a813f1e747d24093800217ec35c85f90c9201bc7d784eb1f320abc359888b110e28548ba88b9224206c437983a7038649aa037c06f1f72027c7d280b10c3614343a18c79118a0ee47cc8fbd01263da448981c3016e30bc05240b78c963eea049cdf1174607543f5887f25e6024a058c09f1f4a02c42f280b58bde4d0a058c06f013e3e947bd850d1f7231e46f888c51f7a3e6404980afa2fa0ee42c0409f80de0e0404f80af0c3614343a18afb03da2de42e685c50a6e476a057c09f00de3ee47bd850d0162185c7df83851f7a3e640ac80ae81672d4460940b19f720e147de83b5077202c47df864706c20c02058cf990dca0abc2ed80af80d237c2056c6b908922182053c4db180d027e0378fb91ed23e6404f861b0c2e3dec2868fbf070a3ef41488282813f3e64037809e814b020c7df409f9f723da4286809f19360e04051c481169e371c0b88368813f3dec286809f0d5232da04fc00103920e147de829103221fac8a990d9076a21fc44083b90c9218ac2fc870d0d763efa04ac50d196d01be7cc850d251a1aec7df860d076e2e044f684db00de3eea049c3ad1f7d023e35c928c810b009c4c4864281071aec6aa40718a1a324a037c7b925863e943068b811a0a342428682e314622bcc1c283b5192627b42a183051be23ef41dc8eed0ac6034c06c80ed051a1d5432586b30bc6234488b88870f421fcc17782e9232a223400a801107161d3436482cf04be0294263876880d713142a18a3080d3436428681ed17be49041a682bd00cf0a7c466406589a632d2031c08b13da0f8497a4061877e34aa02cc0012495015e32680558856142a020c45319fd00f61f78d70803f193c92f4019883e3244228400d83620efc577400b8b12014c0a74009816e078c0104007878e0f3c75e400580060006004801f000a17ac0c381850be2002c00384ab095e129c1d983970046) (q (ReplayFast.packedGroup 6 0x448408e8f79077e358c660842d1dc644a4734411d8d62059a08cc1190ca23d847b686b118ea2ea4440878f112a1dd47338001024644a45c98ee082330464328811d0d62285444591070f1e205c0ae82af05ee055a0aec87f1f363e5c0e48692823b04743548094823b04c408ccc7522ea3e14157811c810b00340428163055219440bc81190d62285444591070f1e205c0b0842b04362ea438e8b308233000415481790ca23e3c3588c75085622042f19175226a2254429817b1f12057496e85e91dca048408c417b88560e241dc81d882f319447b08f6d0d6237dc5d4888b11021e3c44a81758eea05a60b48e6682df1bf488e4085801a02140b1cf5f1ee63dfc215821b1eea0bdc8e78c2325f63e02098c65102cd0216006813102c6194407d888b102e1e3c8b18a15220e016c042816f02ca0abc0b0821b190505967ce81651f3d05be7b68f63204e1bf421582af179e314c5e640859ec23e1405c808482d300048948ee0810b03ec7c88f851f120abc1488ad10332070c6f48bdf010a13ac1dc88e482cb10ac10d835c82c7194407d816302ca059e2f188532416143422983b516360ee42a19357098a28c20b2cf911f0a0a440cc850d17be37a20b1c0fb1eda056e9538a408263003432885fb026202b40ad86b90d62285444588810bc6441c3c78817226a2254429815d2566058670081571f3905767c48f8f036210ac0e181c707124b746f483b91dca19049668697140a19b20a9c42b04362ea40a98b3082b7194415786b11f3a056644085e30d7245520abc28b0362062c10741538e7a48ca0a3c3df051502b628680ac82631ae4328812b8d624adc7b64123855e3d8a090c42d256904766408f8c823344a473541139f0a3e3c7c68f890d6634da07dc6b30d563e7a071c291153502f60e380b1855e2b42052c1c715a1027e0008619000603d45ef802b1776038c28a8a64812708dc651408186ba1d54211926f0d99002e000860101ea000c274839b2302035c193800a80df1fa44a0402383ea1d5c52d87c107ce0204551400d813e029405b80a50162027c7cc800d1ef6186405c8782801b01bc7d78fa500463ee4058809f0d76024c32384c517be1e2415481c30019008e058809f01261aec01187928163027c05880930167186435d864705761e4c05987088163027c0528df1016202de3028d5a816716a498d40b19ef63e9404980b1070a3ef2058c001013e191c262806f1f5e0f0435d8f99014a1abc1c588330fe6441c43f85e30c9202bc7dc8607234502be00085ff0f7d027e052809f0162181407d80ae8163029404f806f015e077c38180290f1102be00080a5013e000c0498bdf24820d3415e829f2646351a04fc09f015e3dec052806f01262e3426f8c7b0b0202c460640af813e02946f88fbf01263e644628fbd015e3ee43ff879d18f614142c085ef0be62e0c1b985a9016618e434540b388463ef451c821306ba3eea04fcfbf1be23e9404f80b300de0fec7dc806f1f5e0f047cc80a501260e147de80b7098a2fa453581c3051a02e40d240b79f72024c1c28fbd0e1a029425f84bd0bd200a40588123235e076c5ee8bbd05422d3c02e40b3971a029204fcfa51be23efc7cc80931ef60abc05b8fb9013e02cc7de84c50ff502de7d280bd1f323efc7bd8df100de3ebc1e080a5016e131426a838b1066441c98181c30c12044a05bc0a5017a3dec0378f991f7e1acc04984bf0bde02c408981c32606441c05b8a14822717fc891829f0e4e0482058c5cd0b8a476a04fc06f1f5e37c41e3809f0bb5029600080a51f72024c05886bb097e13147cc8f6900de3ebc1c284df1f7a3e943578291156a2b2c7bd86490c3202e42fc40a5812602c43c981130d76008e00084bf09aa15e4001924101ea2df42d580a50045044e05886bb012612fc26281131f7237c47cc8f6901260e1426f8fbd1f4a0a446734113816237c435d8093097e1314058860b1f321aec7b4809300de3ebc1c2879d1f7a3e9414883c1152617247bd81c32545041e00086708163041c7d2863b0162024c07f40b19ed23e647df81071f4a18ec7de829100de3ebc6f880b11f7207545b783c71ac102c66f880b103d2041c7d2860f1ed23e6431d8fbd0522024c26f85810d8e0ee4076811303863382089c1bd046e2c9c7c541079f7e3e640588f69012601bc7d78381020e044c7dc83bf017a3ef4148811d03862f7c15988ad01ea135436341139f7e3e643598107016202f40f481eb01ea495c36383b9098a31f49ab41079f323efc7b48df1017a3ef4148810715ba3ee2083cf691f7e3e6405e8fbd0522041c0e1819122a602dc5e3410781263da40378faf1f7e3e643598df1016202f47de860f07820a440838113098a12fc2f484bd056e0e0408c898901f204861fc863e823303945e98a2c82270a4432c8fba820f06fc07481c301da338207fc0f517be137c37840b19ed23e647df8f7b01620abc05e8fbd0522024c57a81c30097000492080f500062f7c1a6802118320af403e80d106ea012c6c140f78b56490205ec093070902c66f8809f1f32024c1c28fbd05222e4204fc2af1f31024e287809f020e024c275806f1f5e3efc07b8fbd01623e9430280bd1f72305c45d884524aa37c407dc1df00524d0a05ec09f171a024a058c0f71f7a3efc04f8107012613ac0378faf0162) (ReplayFast.packedGroup 6 0x6062168b7082d318240014165a6863dda0b0c5fd25cd039e66988ae811f1944973400382c2000c7d08f931ee2023c7e591cf1f91023e04786b90f3a039a001c18100060034328808f02d21ac40b284df0bd20e6c21b8423030b3b7c2824169811e000c0f485fd009e0034328816903021ac40c284df25621ffc1cd86c707d2108c88b914b2236150c282850901be11140e08237140a29ca0c2cf8902ca137c2f985e907364b9c1cc84231dca452c57b854308a6141412592bd086d060631d808e82f331845184169835e023a0b3c4c50d8d05963ce84df1451023e04781618166000a0adc4c110a249e2095c4eb0a861e4a089d1211a5902ce28780b281471e3c5dc408f811e000c0518fad1f8a044c0bc800d1f6e0efc32885e31ac621142168cc11cf64cf477a4113801a19447b8815b0005028e006865101463d9435881671115028e0068651011e04ac05186b10bc621140b086b10ca2044c0b28d37077e358c660842d1de206c473b41618bc6214c7cd8fb11f8210ac0b092dd0d723bbc7e181b105220612095c6511ed63db435885e30fe604ac7b380611af205a2095c42b0d620e1a051c003011e143464d80a2824f02e40c540fb9f363ec43598160811f04ac006808f03023eb2047c08f0256000c00680fb1f923e4c215821b1f42473c17b81271f9507e635c92b281f7003432886b101f6059461d8c7522c61e3c40b87f30f4219448798f9d1c024de411b880510e206f46fa82a903860f045c3828b071200542b68291059505967cb8fb30eb6473c215821b1f6a049e97d8c2281f73e247c78c3b08561fcc429882725ba37a46d88ee4811f000c095800d011e19440ad408f825603ec7d4808f1f563e548e78f8681f7000c095800d0ca2023c61b81f90f72079448385c3040e049c89280fb1f8e3804148828b2416076440a845307720592093c2a9104a049c8b642078ca23e3c7c8875508560a440be8cc31cd6084c0a5850d036236a468a41f99f3a1f6c7c241658fe6214c1c5806b1635056e7d68fc90fb63e4a095c003001a3d947b8865102563dbc0ad8f6726e21fcc4298f6d0856209c96e8de51b623b820adcf65001a3db47b886b102b504ae00686511ee21ae409540559ad64d848b8400382ca015c7af800303f23ddc00680551efd07f689386870d99041e275810683f3015c7be8f5f1ee607e47c08f75239e3dfa0fcc05700063d7c7bb800d1ee6061c7bf40559ee6195421580551eea3de469b885b040e20ea0ddc601037505d63f48ba280af015c0b2ca85000504662d48db2821b1e3c6b5405780ae00343288f651f523e5435a91172236046202bc057001a000c09f810c82c310ac2f181211a6e214c73a92dd03f1043635d800d0ca21b947e08d131a1e05d408680951f65015e02b800281c31ab40fe4057801a015c0b081f702ea086c07086b502c9081e10d91630f1e064c13f8d6a82eb1ad47ce41618d76194495b8651222e446c4409153110e204c50a91071f1e3e740b0937904f606ac0c84057801a19447b08f6d00ae3d8c35a8f671eda29045d48881222e117444a911b02e907f635a8f9e821b358c5658cb126ca1094214851b08b604320fcc1b11ddd07de35a8f8483db138432341e38d760252094c6bb25190006000812883c300048c541db80022a0a0ebc001249d06ee0008a448363000489441a1800248220ccc0012421062e00085f8830f086c070413f8856193469940e1885619345ad84c50fba48b43a9828d184d021628781068007000c7c180e11efa3d7c042800d0ca2039c7c0870d1eea04fc3aa8f7e81c3000c0428f83001a03847bc86b10ca217f495884df07360ee421188e5229613ac2a1850481c34b0c0424003810a00340018f710ca23e8435a80e117ce3f12070cfa10d6a003432881871f960a440c580e11bf1062e0e38bfe80070664042818b034200340d78651000506b607a8e0c800706c407d80031476222c40b8f9b1f860a4414582f71f19000e00082a9055e3e6c7cf8deb039230bc07f80031b560ee40d641b181f606c432882af142a3e6c3428f96836303ec32880a4835f2c3c286857b241506b62d88272834302140cc80e703174b0c00086b10bfa00340d0865125620ee41f88def09be4b9c472839b0316373a0d0c1c72562137c1dc8c750f46458c00a8b110321067e3d08014833b073c56840f3989e03cc36992a083331ac40068651010a06647b58f63055e039c7b7870d10fa28545b084eb10fe1d9c1ec85810af6137c1dc84bf0c4e17cc46f40e789ba231407384d71b3d0666000800d0ca202147b681871ede2bfc42284df256247e453f83b908463d9c57183a71dc2062e2759129171214120c3c6b90f3906167e088391ce9060e1488198810b02140068fad1eca060663a81678f1e3ea408ccf871a9a2eaa042c00d010a3dc408c81671f6d05ee5f38fa082cf3dc47e4816702f31ad47d04167800210ac32885e310a64b7477a912902ce39ec35c822306ba3f2a0b3c001024244a473d4119801a19447c181191f8a3e8435a888b22c6455c148850d070a3f2a08ccf83001a194494686a90d72222c7e58fa122c60a4454d81191bf1058e0009129024239a20abc42b25b9048e905850d08d60ed45ef85d70801047659b8ef082331434579408580020034328808502323dcc7be86b1142a))) (q (ReplayFast.packedGroup 6 0xaec60c811b01a9020e19484730c26015c041850d015a0b3c19682f70ca60ccc87a819906163b5c72481d50f150cce041850d0c2602b419684730666473c87883078ca60c1a199c6530d6a06641878ed4865b11cc3099075211e423484482910e1a0c2c9108e20865311cc16243239ee6066474743218ca60c3a17ac55f02a90b5e27584bc84db194c1644259818a3eb2115c2f522390826286825917be0e14550804a84031ae4270826c82f31ad48bc41298d2e12c2088c1a50402069a05ad0d9016a08aa02bc61303c6184c056827500ae1944309850d1b8e482c229811105ca03e40bc41118806184c2868dc70456482c0ec88dd221e27b413885d718ba049415d40f3834a2a340d3406b853e448a031d2ff224d015e104861303c609d407980630806076490583b908a608ac02b8651064201ac7f690a10222429202bc6512416114c28681a9080645142a180c51462015c5f7830b16f103ce201812905ae018c13a865106460aa428681d901d22bcc07983b901da178c03587a11fda2eb471543238646143403580f31fd90c8e2868af301e602940358e2a8643430c8cb90a685af018c0d48403018a0b5c02b431f8d5a42f218ec6ad20dd03ee3568ff681e703cc35080fa84eb1ad418041e780ba09140f34203884606da0d7c6ad0d62418a031c2030c36018c201827524160c7418f850d035e0aea18fc5b5169e05c218ec61b0ca2020c05683010a1a371c9058453193623740458c6118b90c4635890a684eb080c031840304ea186c0ec850d018a02e4201831101621e0c5bc85c50a7e0b92183c307063308dc59343118806186c90584530d6a143446e89ed18ba150c63e9144861f0bdc76443078c3607040de82a90386332a101c2df060e4534309865103b2482c229806b228a40bc2a782031ee90c2e46e83b7076a0f944f643078c260c2c05c850d03b2482c183850486170314328920b08a6143435a806b228a3ddc2a188dd18ba27b2133c267214d0c260908e58860b1acc3578f5c86031ab435890c4859b1ab4860406b8bc61fcc0ec920b0772114c1c5806b2289013602681a280c7018c5c683010c1a14340ec920b17020f6c81780c5059a3dda180c3010c9a183421581d92506482a180c063171a1834286920b170227b481b80c511ba3dfa17ec42d252d0be621682d48047008c00240638c3a018a177c21b0fe220240c7912f0ba503fe1c280fe85db122456742bb99360da204fc2bb013d09762f2825c8183128c06042e185c2485a079c60d01e50b7e35d8cfc85b710f46b642d9893e1e1216ac65123650b46328877484db180c13642758c3608ae28683b5040606ba07dc3af255211f41948a7e80c7018c115901f0a1a2e0430683b713da100c06288dd01f507f63aa81fc84574b0c20182cf01f61834286822b2312031483641318d6a46b2046caf7085a066473f40638806023409882d50a1a1d0c10182cf00c5080e286880b161d018e17b850d0c36020c5a78dc70ee6080c62388dd00c5080e2868b770be61d64229861b16f22fbc518854322f608dc3b5820304ea1a32167c50d059e1d62098c08d08060b54286808d0caa0b5c7eb86b505ee04c48208199118a3a64168905a8263184c09842d78a1a18349058b8105990b5606280fa85a70bdc168c2190a490b2e2aa84d8858f1a3c5f1868a811b14340468ff31f9e49cc3a187591fda0ee422982c708563fd2046c403011a03ec32a8613012a482c3548453168905e64f684db02f1023630982cb03b214349058403059e371c168880b011a155454f42d1a142449485d42cf8a1a3094166c8dd13d90b2e309920b08a607641dc850d206a49cc81782c7085640da164ccef1115054e32a8152858f45043ef42c5818a02c2160c1b11d5d0afe3428e2e857306c475842b783623ad215ac1c9264d0ab6304818a8557070c5b94281850227ba153ca15061e447214dc2130ec10a3e0629068850b04240244283a6e22114696427789d60ee413b427f9a164c9c6dc427b87724d6406b4277a4ae19145ef4273885a36940c7426f89d64bfc5c3426ba0ca0f04695906c84d3195410842678d564292132c42d183d07ee0fd8d8284bf0dbc6fd858484b314349204255806e0012088c1c9185d043e11e825522de01ec087811122f5095632a8803109e09548c341578c9a055a12ac1151635094e451882f117d09463c7824f8c9e222a121c3c10f8d08d6327821d24bd08ae0629064803f086c00f41818c9e38ca0bfc23d118505ee327851082cb10fc38383590bfa0c1c1cb4163843205fa0aec2a9103902c60018611001a000c07d80b102ba17bc2f2816482bb19441038163045502c607d818102d2000c2f785e5001a08d49a18207016219440bd40b1840e07240ae8f950ca202c20aec20702ba19445f342078d6a45220c0c2351ece3dc400680fb000617bc2f282070d6219449b28c3b08ba21143f98ee1030206c473342358c26000a0b2c61502c908b65d181d5078e46120aec1c91f423e5c0ae83bf0fd620cc50a8389031e101c14d42098a1a0e1207dc00d000605a42f785e50412184430985ef1f8a03ec3268fc081f703ec7e0422b8c2a184c7bc421f8caa178c422888110ee454c3cd81d5078e47bc009932719823432104d3431f4d058e1df85ef0bc62114660861502c63b8a103d3431ec9) (q (ReplayFast.packedGroup 6 0x200407a8b4f2266454c1f240438cae0f8c01190671d6208643298f2d013a010c2af87af006a22dc410909d0846114c66491ff053a1e9c173916f00ea04ca021c02307c63ac4796809d0c2a419c10c86531f2e1f4c401880922de1eac0218237037a070c1e24043808601cc09a8151020632847cb404f809e137c31d843701fd0f960f3836f177e063a0b2c65702c90f8e01183e3244a031405883fd080210140cc81550a8618ec17b83e51d7a24749268eca880b008c1f19225018a02c41fe84010332101414891cf07f23b2a202c1990d6a0c3c76644018d6a48940cc8ea308021ae431d812120e510060cc9225210a0a447519083123a10c465d43fda44a41fc35a8199061e3b1a1fcc72f0432457a1a8c02d06a10fde44e93070ce50fd626f91990bd20e6a1a8c1410c760d421f1c05907c50b4e32982d287e3088c21a804687c7008c1f180c507ce075c73843e78ca60f9635a830e87c7008c06281d71f110f8629f83fe87bf09b472c43dd80463fba1edc21315ad0f5e30783b487ab0a8c2b9400981ea44cc00440cf8caa186435d80ce84cb00cc83440cf84ca33bc2628855019e13021e9c55f1bd10f3e65283b0879b31dc83643c3a1460de471943b78f1e36721d8c3b707860ec48d6840306ae0edc8c183b108062f4c0d081c301621ac417d8c2121850f0e1d88403034202c41db83c317a6070c2018357267a153c1e2906d22223a7a1e2c2fb0b2646da1e1c3b70762100c7fa8fdd267a068474080b10dfa153c64543b787620b1620182c4876b1ae42fd818a858b068416243b1a5120ebc1d8928918fa18541da90b523d641a21dad289018a0ece0d0800c87634a247f8901106fe3f8c17b80c5219202440cc8e86875f1ac435a90b88037086c00d43ada43622fa1cfc21b0cdd009e0e18026872f33bc2168ce484cb33bc132439390a60bba1c8c2191db10e3e6bc8dc2821b086c086824e82bf0bec59d829c812318540014031849618540af8031175e024425d81bc870f4b44215883510a2338a1a8c4df06a2453a07dc6b501f50dfe35a8ff086fb157c1d0433787820cda03ac15100e90dee1df837686f30f041bbca1522420e9c980935686d71ae42698b0886d30e341d4842308a6106a0a2c0f50a1e0c0c920855902890d9e28785cb0606346c5bf4365898a150c0554361806a4bc2112c2251a590d6e31d84df01ea04b48c08e0d0bd216241cd435397ca40521a8cd0705ba32e21a7c6bb09810d36636875511410d2e95887ff07d20b6c0458ba50a1214120ddc1bb0687192c7fa41bb9fde06ec7f8433f9d0235e47fa4041878e01020ddcfcf06863fcc0dd85e31fda0efc32b834b067e3bea1a5cff3037632c4275936508a631947b1911722360d2a1a1cff30376178c88b911b0686078477d4343908a195c1a18f630697474c7ee43438abe208422984df05ae0ea20ddc65701f61ac47fc81bb1fda3fd40328e810dc6349a032c657005e2c341d0806517490d065d284d519690cfe01987c6867b178c42287f316e1010602083a48677461c88484e486730f1c42443378f8e178a19ac42306b90cce0a88072865b37040cc8de884a710b412941fb83f60bba194c7b100ed07960f280ba86171fa46244307886a08f410e8d3916ce188c3b642e38ca64c9a16fc289050e29ba167c42d1cd50aee0d08f42853b0864107420b8ca642320fdc8531139078e11e87c883b3097c0fd82e11b0500265dd800900b901c61d882bc804701c4011419fa5d247ea092c54f05f6322a091c6511fc50396328908c819f150c4f440b58f1e29ca041c42d036d01a635986ab20dd008e239802280af033c07940238046015c0cf802300ae436479786b301063c8c56282f700d23c4c056c2af15a2070c96d923280d3015c0118f230106186c5c680ad1e9a0c1c7a84023816a0494091808300d2008c306805701ca0eb40ec908f077208f487c8d391dae232c13890b881cb048c03480570d621834072906903c6482c11e86530552114c445916d0f6e30c2072c60d01c90496034860d00ae427c072c50d17020394905412380ae020c0348b8d0c1a482c8198b810a1a03964f680c511ba0032034c2df00d2039402b908f047a2c9c85c40698dca184c041850d00d20aec091910f16f2049462e41e397e241a2072c0570416184c07281e320ad039604180570416184c1ce90e501c909c6062800c8417015c13890512066409402b8613015a415404182f70ca6082c88d820f0426143486c829d0772494c61742718106184c28680e5a1b20a7464d87830802175c29b853f097a0394092910e82371acc08d419f85be3d4a041c083033e02d404142098d5e05d20cfc3d707261e7c0cf85ef222a2bc425f419f876e104c002411b8d5642da06ac0c520650256940838a8107015c04180950a1a371c08d80d505c9046e23990330c2602b485b850d053a0ee464d8ff101da14fc08d8af3216a38bc57f81c7033d046e16f82090801025602b847301063fc4309811b20d202543548653111633bc96a8eb28237015c23980831fe2184c058850d05c60a740568dc705ca42dc29f89ed20d20bec85a84db043628c42a180548107020c19480d500ae11cc16f90150c2602b48098fe3059e0c1c80740838652020c06ac50d1b8e0b7c30980ad053a0b8c46e89ed04e2175c5f7853f18ba) (ReplayFast.packedGroup 6 0x62c83a822d1c41094638b86b90db22cf44874175878221143f9826f0745044e318813281cb193c1cf406981ca01a4021811302ea1abc1488ac51102454c0c981990a2505d6793865504b60664182830f1cc9044e6ee8f5105221abc791865302ea3d34307888122a62c9c897819081cb0064089804301ca094414886af0172195422e8881142a2bdc8a2929322a64484211854309d6064c0c88cc1097a130c10982190436070c1dc84c50bde2d246cc870b0c4a190c76c42518086082c00c80430226039422e82610caa285457b912108460bdc919821316920944696825284c302e432a92e70031039600c811308ba010c08080e50d5e096c1308651033209ac139907d17fa3ab2139c45d26e20a0c4298ea1113a41e2135ce1d17fa0cb2130c01900d2044c07280b90d5e31f497340e58032044c22e804300d202e4105826101ca389c83d83c111660664755426181ca4b9a105c25b04e9044e021806904160a441308199239e044c76942618032010c034820b0d5e0a4405c8e2104b6423c130907509be0e6c1cc83b918fa23940ba84eb211214143ff855b06e509860cc8ea507823404845420b84b6066487d8ed50d664234105830e81db114c076425387ce3732128c6b506423b1209ac3c10abe2e1c1c484c508460eaa089c65307f103b6089883280d3075c021c135003201a40218ee71bd60244076865707ae3e7411f8f9a8407180435c813281db006402181351dce33d467c8deb00d23e7c0768f9501c2194c1018fa10d760de2101c3c111ca0a0c9ab851b09de1f1422c84c91055057e0178151961a0d041d0413d9966297c44840ed826a010c6f580691f3a00640488ee7047e0d2c7cd4043803204d40218dd701da01a435c83670c7605e4795865306f1010e0768069026a00640a8835702be010c09e885301660752021c63b0436185402187d3070a200c275912123f9010e84f83930085057e0af8853016630ec71b4181870a2f440aa415f808638ba0a8c367003204d407680690c76057c0c0805902a1060635c864f047e06041e0865702660f5c85f90dd1875060610190a082bf06041b380591c6e057c6e142038cae0f5a0eac6531876430a076c069026a006407681d51bae3cd47978c0301663cdc3559371043e1fcc798820325c63cac6398f328407137c10191f883cb11741e0919683ab03b4034813500320d5c059830103aa42d422e8b4483ab02cc18082fb021904f602190b481db01a409a80ed1e6a0d9c02c8f371cb21aac10c81e481db016400c813500d203b40ea813d02a10796329837082a3016c85185931d6e08bc70083c1013a2da44a58a3c827b016409a806901da00640ea823f04a2086c117815103ca04f408641e5813a0794659928707e1079602d8d4d03ca28f20eace2b1c6638d4327821b06ce016471b8dc30d564dc421a92330f560a12076c01900d204d40768253069601a409a80591d6e42ec1b381d506020b8a129c23f0696094610d90bd0fa61ab4128423f83aa47bc6db87510fd503b671a80ed04731f4c88d8653110903b610d8e3280d304d478e8135003203b403490691c3618ec135406981da006409a90691c3608e483280b320e201a41e64239803204d4076906908ba02cc83884df00d241b43268cd31a4507a657f90b481db006409a8e1b01da18ec83283c106ce41c41c284eb11ca059e325906c81db04d470d801920de059c83283c106ce01648388e9f013a08e483581e901da2bfc836423983aa228c44992f2845b19242f9837882cf04d48378e1b00320d9c02c907106963a7c835809d078e075448292f282a30d9c1804135809e04d435c80b9026504d609a80c502a20a4432991cf07f2016473b415186ce016436583211cf104d60628019026a18ec7c38de90cae0f5c7c78f8d0dc62c2a09ac0c51bd200647c88291026a3e1c1e080591a4239aa076c3c10f421fcc0088b8701da059a09acf911bd20d9c1a58f931f1a1c3411641338c2a195c0c541038ca61cba039c5e70be64d0a027c0c50121010e22e8b168033010c0118019009e18547f08653169e03d489981e706de050c8c080d1098a0a34151900b25aa096c6c1900d03d61b5c8034019809e010c0118fef1fc20bdc3298e031dfe06647428019200a01cc7fd842d201203066ce91d7259501ce02180231fde3bfc7018fe10032013c0cc8e85013a02e400293430c76137c2f9839b0732108c03985050ab6047c1b9826101a501ce01180430c2a10dc16c92bd046e133c80440198046010c7018eff009e0664742809d0f5e157c204803502aa402c32b8c5701824024117891d0032290a027c04300464b147b3404380460f8c0218059215201cc96a836701ea42c430a86b1001244cc02783d50ae61b1c84e90af051a13140fe90ac80e7008c1f1804300b242a4039909d020606648338f970eb6153c611842b2159040e01183e320ce086c8564073a0ce18ec85790ad04360d448338f970eb6153c02a404380460f8c83386531e5a3ac430a8043215201cc7168075213a033c6778c75216101d630a804e80e708643298d7b013a01cc84e842d181633641298273199247fc1e48239047e074c14e87ab05d62264856919b0cd901ce31d90af215a194c33984310eaa1eac44c839e808718541f1802320ce3ac410c80431c5a4bc401a8f970fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x2012064d1f1201d027e35a8af7164e35bc80740938d6a023412d861501261174702901503320f04743809d18762c9c3d0823723be004a049c6b5012606641128e05085a36f2049c22515ee3812046cfe308ba023203fc0c501223ff47ef845d05ee066474180c1200101e61b080090d6a01fa03ac83b108e01e2027c09300320024012809f00ea013a060c43106bd027e07d8bd506fd024e004820301f6075c03fc05900ed013e049807f0332013a049c07f0032002401280b925ce02e40128e051d0e40447f182f70796030203fc019073a195c03f843f161a1c1c1ac8af1173101fe32b807f006a157c151407f801201de0628f6d1cce3d8437e90c880d3194c3258fe6804b19448d581228037194c3259078801304d4004801b1e5600947978f1d00d202cc96a80cf1cb101a6004801b1e3a04d479580251e5e05e4021c1531e65009678e80250ca6074479940258ca605e488b911b004a3b9c96a840907bd009632982fb053a05d200dc6150012009409a801b009e4b5435a8513158a445c4458881223621448b191350326063c14881c3037a08dc0218a731e4a07e479340439e4609b472f401b958a3c7c35a804f25aa006a012c0090d6a185401283610ca60024591402580b20d8444580c51dca33bc728401b861e396a004c1350086006400d8009214641b40128357216a117430a83971d6e4b540588b4f06ce44cc86181e701ea0f5486086ab1689009683680591d6e164c30a865702ce33bc423883b004a42ec1eb82cd04d900961df813d074e082c1c54009826a006c021801900d20d5c30a807f00ee2cfc3d587f310a6055c0128eb3013e03d400490b902920f542b99181023642dc14687ca804b10d41f88d790712026c85983b9004901de834845d00c210ac0ab906b231e213c0f58805077245bc11b8d5300ed01fe832909f04360bbc22e885303f62c6c75792d50162042c08a80f500120c942b94069826a006c00c80430c2a195c13980c90c9e086c59f80930d5204cc86e83bf00d201fa049c6150c9e086c32b813d02fa024c402417d80b205f475a413d8f1a00d409e417d8c2a08fa064c65700b23a7c21a8167019241bc35c83d7022641ac6b183672359032602c8e9f0eaa1dfc0be84c5019109ce30a805920ca3abc327821b00d2429c358823e804b07ac012420b8d524c0203fc6b104ea0f5c85f401b8d6a006409a8043041609cc00d80c501224b5430a8c7d050611749b292f105560e5c03f8ed8855701fc8484283a11609b4769401b84e603140488d9118fa4b5400d86151d4a10d407a8b4f2266358c0f3908906de07ac6c1427383a609cc83c80c501224b541878ec284e7074c062809125aa09cc22e921f00363a82139d075061e3afa137c45d17f909ae22e889c8417082c06280590c2a075c7c78995014204f2105c1350416031405c80590c2a04cc35c81d7132a028409e8e6b043e3e4211fc64f0591087e21a835c8417082c06281d71f51082e06280b902661ae40eb8f87239e3eaa0e9c6510da901fe0f5880501ea01fa0e8c21b00d105d602c8e5882c3066472c415b8d5a3ae2073c45d222e2854428912101cd04f68f58e01246504d603a80428143194c6ac40698c32361a021c01900d20284021813525c63cac3288f33085631cc41a911b10a2222478e821b19c61c74072413580d20284799801900d202846eb80431e3a18ec10d8651199e3cd48d4835d069a087c5e2810d084e074c0e882eb05e2466a021c01900d202846eb80431e5e195c41084530f5e4b8c16c8f2a81db0f046968c4d044a210426286a902b5031e09a80ed104102860b0801900d2010c050845d027a031c85186510416430435c8175187609ca105c28304e5031e00c804300d20584050813d0c9a079406386b904b6429c3588260818f010c0b0806900320284326813d03ca040412d90a50d5a35dc6ba864d08ba429c135842f084e4514949854b09da031a09ece2b1c6610ac32692dd10a630ec13740c7818e20a2050c16100d20064021839d027a1ae40898e2f213e42d41e0864b20d2086c11f90b30bf6082c12884c509a60aac050420b875e0dda09ec16100d2010c00c820b05c642dc84f90b511c241a409e81991d650b8e32b8113104222dc3548453084609ac1e082d9a48a04d2135d0a3214a192c3aa8a8720c9082e71a8e2f1c66195c08988b7122a1aa42118755150e386a0c0c6ad216d058631d816082cf194c0b341618086082c03480190302117430a82d90ca2010c19c835102c209aa16cc0431c3638cc0cc81fb1b8509ce12d90c284df096c71b41818086082c0218069003209bc13987af216a08fc034804304de09cc16c87af216a3604329818085b31ebc85b42a398ae107c23b84df18b61eca139c7af20d109be02187af1c5d09ae85d83f71d69094e10c8eb283030664759821b021a2f141ae834d05d60bc40e981d10866466a034c253030201a4021801904d61ae4137827305460b6435a837885b31ad417b810d1e7d0a8e13786b91bb21ad40908285833236e2139cdd51e3e0f0413786b90d6a0dda137c403158909ae31d8068830301a400c818104a5098622e8b8f2525060635c80b90c2a062c324818084a701a4021801904a618ec17a86b90d6a194c17b810d1c8a0de4869425380d2010c00c80b924520bd435c86b50c2a) (q (ReplayFast.packedGroup 6 0xe541ec8479077212b42758707045e383406e81950eb6247400c8aeb147a2db40368d0a832b0e9c8908a1502ce060e06280a082d31ebc16d863b09be02f436380d71c1a0dd467b802f087e4bf205ec4df00460f842c08399072a17a405e400b80de06a402c800a803300640ca8190817b2edc8cc408189be02042c0850507de2e92040c3eb08720e52037c06909be18ec3ce86a90bfa356c963834b017a060c011808100de05a40ec4183869631f207cc4df00460e6c1cc84a507fe17342e280f90a62113468391da83031ad40c04169818a0d440b440bd80d2008c11f8651017a42b40738f32817b01a40c18d231c8202f4876418380d23d6c7ac81831bc108fe85a90f71c8a060c87c42098d1a1a54253848483b3082483340e396aa18a2005c0e303ae002a071c1e103ae03d40ec406f9102454c071822300de064c70d82911c4d038e74f8eab01c637020cac24f0f1e458c00f864f043608fc15a8a3b032a043413c8e58847f082c14e8e6084770664006420b85ee3cc2104cf1d25ce41a20ffd0851c3e038c8334191a15a3d245f290ec831b247493f8e408103222c3c7888110f2454c2fe861d0436007c93f8de3190a37741a6835d0102174c2498257052a0a4c11d417782ee2204105915310ee064427481ff0c66112c1dc844d0c56161c3858d45031906461048c4908ea0642104cdc11d3e0824755420b9c4642440378ea68407080c1058d0b264e398a105d25f18e20e42101c88122a6086c00f927f04fd07ee5f08f2e83f309c485441f397c23cb20f5c65317c1067e17b8d96808318440e783c724aa01040cf862a83cf10c40db41e5a15242e415f90b283a30164119403d887a10e401e8a02833b184450a887f220e4484844907f1c42073c0ce83c724aa010431582a9033f13ac2f98a9c830b06940d1828d042602020bec381033d05d62bd83d882df1ad48a641658d6a46a209ec44f001104d652a8008824f2d740b24123806a0df208dc3cf001104561d8800880d707cc03540818d5a0202034c0691df201a43298f05022a3c0477d86b505ee222c3c78d9d0245045632980691e0a045431d81551dfa3bec2a1842b22d104560348ef90ca601a478386ad1e0a1d54636888b112a1e3c08a8f0102363bf4448812380b2394a08dc0691e0201a43d78ee10fa60164433411580d23c1c782875518da22544648e531df60bdc468854f03323b82089cba9251e4472085d1911191041e1948b1a811b11748a2407789c60fb4045406980d218ec0118077201600247e983dd1fc2194c5f282f7201a461c18188072012234c2a1917080ef041c046806909be1ebc35a80b922c201da083c08d080601a40118009069606ea048c3c722f902360348009011a041c01280911faa00ec7f140918d760242083c0250216041c35a80e682171ad401280e71fa9041e1a98fe2811b01a404686bb1fe20094048c09104c102360128ff100fe039a034c023011a3f8403486bb0c22041c324818b01720d0a083c08d1fbe01a430886bb020e195c0c580b9011a3f72083c069011a3f9c7f1810b00c234ac21586ad1fca0f0489e8fe9020e37f204fc4d51c1901a6034809e80eb45d403a409f813e0024046807f1fba3f7c7f582af022617cc35c8fe926e22b4442281c3022a3f8c0628f611042114c11283a5191237f208ac45d25260894275804b1bf9044e7ef810b1fc6195c0628f61081218c40c5410b88ba29047f3409f801202347e640938ca20982046c023011a00240858fd2811b002403480930c221aec046809f047a2c9c01181bb1fe2195c0c583b50c6203ec0b7409f811a024c30886bb1f9e3f5432b8126811b024c22e8113047a2c9c22e8fed1fea023404f8d2b085603ec1dc8c1d1669044e7e78fd11fb21ad4520410b847a2c9c7f740938046024c80680231fa62f947f7408d9fda02347f9409380fe01a4049823d00763fd492f911d019f087437e81991d01032632b8336813f3fb45208ff4812701a403f8fcf1fa23f6417b9117223621446ce81571cfa01647ea407f8d6a460a03ccfad1f8a3f2c3568cb0809f124c8cd4007800e3b0200ccea3210648d418540098012013c03c8ff100fe3bec00c808d1fe619447ee845d012637fc40282371fea30e42158f6316664b5494a409383ca3fd2046c0611fe901e60278009003201fc32b808d1fba027c03c86b907ae044c7fa8ff30dfa016403a83b71d0101e67fb80fb01263fcc4028ff5046e445c88d862d00f1027e04680190012013c03f8dff013e1ae4089837906ce460a04fcff701f637fc1e08fdd0cae0cdc636802f226a3a048ee8ff48127195c3c68c6d005e44d419f408d809e00241a1407f8012013c77d801900fe02347f8409197aa03ea046cfed0ca22f5407d80e680ff00240278fed04063fd47ee865301f6222c3c7805903ae3a0437e8d9c80f30164740404f809e0024782804f00123be435a808d00f23c0403f80191a6e033c781408d8012013c03c8f0100fe00646e886b518ee3c1203fc009009e3bf403c8f0100323be432a86b5017201cc26f839b0732108c1dc917708a601fc18c92bc80ff18ec26f8009009e01e47808615086e0612027c00900f200940278019018a024435a807f011a024c96a82f70d6a002403c80250032027c22e8e872192404204fc6b526ca027c06480cf8632) (ReplayFast.packedGroup 6 0x2c0578dd71dce4b8c17d8653199e33440b28f3518da4d5c1129135098e0e2417688d11e6502be0c1816703d208f45a6818317c209d435480af03f6195c04041e98306386c0b38f1d03d2065e270870f17b2055410186b9032e0cac5a041e98046419c1e0812d11160de411682250f4645d42f7845308ba349483481c3066e068c425802f046101be329806e830700440c1870f02aa0e14101832b0b4a32ac2bf80590ac1060e0088023030607a432a86b500de295c0628dcf18ee3bc20f4c0110306008c096865103d22c8c22e8b4501da37a20c1c011053e1ad40c18653004601ba0c1c183057603142f18be1001a373c017822d04850aee06285e317c21fcc7288dcf19663bc214fc011004604b414f81e90306178c155822d018a00340178242853f04b40088023045e060c14f42ab818a37a2151c6bb015d0a7e2f187f3018a39ac6f48cb31f1d09b612b8543175219545f0826d1116084c3c78b9d041d011635690ae80230664008401398fa41a40969067011a375463b8f2480230a4c08081d700220d5c0118081002601148578f2d04df1ab45f040138016004c0fd8f351cb24b8c17e8c6c83f711740768be1029f1ab471a40138026386a040c357030207ec834401180460044912814f008a008c14a81651cba222c17b842d0f1e365c6998080808b003c0968f211d46355c70f842d013a452c57b888b0bc615142a584570f5a1fcc8ff804514c60c5c8e5813a829f41fc01d8f44802300440a78ac50e761174615842d1a81053e0a7826f052a05946dc888b05ee1e3c6cb8de0852b0b7c5f0426f825a37541378dc0829f0f04076845d02ca178c3f98a63029d004e09683c101da178c22e87f314c6395a008cc7d0d6a008c008888b17c21e3c72f819f1e9d0046007908d1e4635747108ea507820274445822526ae1e8c22f84590992131c00980110b820734179429382aa076c101428f854a03cc10142838c96428a13fc29f05c2069208cc5c50b4a046213ccf3503c63e7a13bc36f06da0a841148d6684e70f0471142718caa10b43c389e884db095c5a485430fed095e0a0802d068e2292127c2a10452069a123c2f711a108fe83390ab1d623cb418390ac80eb01d41e84235885a34ca119cbe125f108be0f4906682d305a419e8aed217508ae1bd90b28147028c316420389c21e420ffc42d255a366a0f9ca57057507a60628f8883b3002c67d41d188560cf20cac0c500e1064683580c51f19063678e815720d905de02c909e82eb41946c58f2b046a364a0b6c1a91a2238ac93190a082d310ac2168bc2829f2cdc7314105942a441c2f18845252609dc66040ffa12a3ca4847845d26c903e611b824d048e456402e81c31095030e23181f503a101c60d08f8880db19541384053855e2b440e180198466068a005c0190362002c63d8019087e181463e93430d52108c31d80230332014c036807103e601be0628be11dd501b6005860518f6006421f8c7d26861aa426f82990772108c07c805398fa003414780c503f500f663d8605034e331c8a740198016137c14c8c7b094a008c00c803d00a60ffc05e85cd029d014e037800b18f606a426f82990c0a356c2528019007a1ffc9a185ef0c76030c0d080531b52008c2c480d301ba01b463e86a9084603fc038810518ce025a082c0710eb63542038c0711f1103fe01181f880df002c63d81a909be0a643028d5b094a006401e87ff268617bc31d80c30342014c6d4858901a6037406c82a100da31f427583b9084601bc1d39177108e114c8ba8097046e47b4976406f8ffe002c3028d5b007a137c14c8c7b094a4d0c2f7863b018601b400c83b9035200340298da909d60e9c42280c500dd014e036805300ed03e650a914b2242150c16b83a68033002c30284df18f60a64252803d00da11342c480d90542006406980dd191e001401b812f05fe0d242908073268617bc0118345041102060c8908280e30b540628853215a2bfc857406f83d242da036c4df05b61ebc706834b017900f600584df053231ec252803d09be01b201ec00b0c0a31ec01e85090101009616d807300dd002e00581b101fe002c0f080250342006426f802301f2142427e85e923322e242b08a670729009600581e1003213ac31d807101f603fc26f8023256217f43ff879d23f20ee41f48d5b0bde108c22680c30b12068406980b101ba00940828a15046e448404b83a708a63f849a49004829f0684706407180160684038412d8d6a0c72038c00b03c20064275863b18fa03fc26f8023150a09d409683b907320e542f48d88803316041ec84a50031014e26f805302da1424075817500e104b688b8a151102446c8909153074e07fc3ad88231b2e0632082c025142a041489083a70a9e4012082d14b1fc608ac7f840ff801606c40d0835a80df10fc23c870680a70db4706814f05ba0362005c06900de002c02981050b9e171c07f8351088615841fa410580a6002c037806909be02f406980ff06a2052c07c85e9097e367c8cc40ff89be31f431d864704ea080c0bb40538c76137c02983eb073217a4096405381fe18ec02983f5097204b2029c00b020a137c00280532301041626f801906b601b41fa83950aaa0412036c44d0b12460200cc3d9191e1412005c63b00de01a403984df00460b6c3d7805b00162a1413a81690872))) (q (ReplayFast.packedGroup 6 0x647589067215e3e5c32986ad17c23cb40f0808321510066147800f00320784037805304e901be037801880f3178c42987f303fe08aa037c011001e07841ab800500ce010602981a9142a448402082a9057a2b440b581c324822f5c92b404197be36ac275807d074e0ee496c4019804e0a3c007801904ea051402940198022009c0b38255004e0a3c008800f0032030c0a281c3008208cc5f083bf1e6a30bc79b40278526009c35481a103ae0044040812d02b6059411e80a30599009e00881d706ae0684011802700db3cb45f09066804f003c0d081d700220d5c147801900a602040e181f5142a041443f8f351e6e2c0c79840118172009c028800f0362004403780050332014c0268275038601b40434027804601bc0139225001e00440298023051e2e9c00780c500f206843ad818280f3222c8ba8be1004600647a581c32605009e008865300de003c029828f04ea009a029c0050606143c91380f6804f003c008806f01ea009c0d0807101ee008c00580c5111645d402988ad03862b4498182a9103a01e2038c5cd013d014e07a81f508c6287c6d140278032070c0fa8be115a20aa41578bdf09d6143c6588f56802301bc0118011004e41fc35a90831752153c0cc8f88804f02e40378c7d004d01461278155168202ba013c00f002206c4037800500a204b402681c303ea03e2008c06f001e008c008922520fe02e40118ea3085a1ad40db8d3300e2014c8434011817201bc00780ff03420a3c0968011034203dc07a888b0bc645d43f980c5001a39ac7c98a6326060ee401340f78606191c28780f7263503fe007800500de00dc00c8293038607d40968c7d01f32b4415482af17be143c07f406f817201ba048c6310bfe17a40f0802301ea00143c48145033607c4068858506c60af45ef8dab0a122a02037c09101f2008c35a81e103ae01ba07cc0910046075c117409180b20242057c4e1054a29f2048c28f0122003c0f0801903ae070c0a282750ca6021a048c00f03c2030c00c81d70386051414789ad26061fd443b80c51f1a2c0c7c84087818a2b445f082af1de901d635d8611031501060c88ad102ba32c200dc10b033d003e048800e802710ac4138833106a448442891fd02561032007c041001e002c0f081b10342004c8328f951d5e427c09290a28027003c0f081b1034201040028023002617942f486030bfe006c03a8a150bc602bc0f287f310a605a40ff8eb08027003c0f081b103420104011828f0036004c75890a901063e5a00dc27502b608d40c04013801e06840d8827f051e0784020800b0046004c2f1801b0fe6114c07c81110232021c0b68e31071e38ca0b6c85918ee298c75b41198c121a54151868f06aa177c04b41118bc6214c3f985f3045a0f0c9598e2e815f3e1474f826503ce41b2020c0410123003c0f08c7c808302e402040758606191c08c931a8083002c0d4807501221ad450a887f2242222c40b9175001e008c0d881a104fe3534088828d018a0a2c7d18ded1f4e0aa4157804104b1024600781a10362078403a802301221ad40fc85e3018a1fcc51f8a631ce1024635a8023001e06a403a820103c206c40d080910bc603143f98a3f001a0ddc53186bb170a02b473d4091825a178c0ca87f302d901d603a800f001606c40d08d4d00161ad4445878f012203141078e6f043a3ea2048c00b133101d600781b10122003c0f08023015e0a8c35a80750eb606540628183815a3eda03ac5e30fe605b4062800d030601d46fc41838bc61fcc1e08c7714c639da0b6c2ab078203141c482cf001902be2f980af0d6a178c3f98853018a008c7c4800d03fe39c2057c6b50be6178c11687f310a60aac062800d03fe36ea048c1a1001d01d617b80ac802709d4166818125d634ca007c00f0bfe180c2f48023001602bc0b380750122004c0b6906721561d6c57c8e2c82db060c2f4888b06f21e3c70d81e31bd502460118dd71e5a05941bc4075a14a1ab40b64013801e18c40b385ff0c0617a4011800b0352024413b82570a86004c11e8075215638b48568387215101d603a826106f238ba048c167004608fc0488183825a08f403a40af8172003a048c5e30fe6006c22e80879c5e42d46598eb28037006c57b82251482021a00dd09f215208947174011818a1944006400f8022002c0d4800f20ca3cac6888653169a09bc852400f8022002c00d800b0022003c0d48201015e008c0ce8f3d1bb23ce47a0809103063d0a0cec00b0022003c0d48201052a02be35a80231e3e41dc8398e1d078e346435d86110316006c32b82610339003e00786530016004435a800f015e0bdc0d280ad1e8506960058197002202bc7a0800f0307002c17b83030a86234479f40af8d6a2f84007c1970022002c007865120ea013e0eb8998801f002c00889990016004470e8f1f001641ec35a8023001e1874445911722ea205c44480af20fa0abc98181b3038607340e58241034a068c146821320f20a2c3aa835d05d2013c33540af804641cc35d830304c2157c83a40118306004401180af03d207ec3ad8e2d1e5a42ac0e78653067507ee0f481a9015e08040c1800b03f63cc46eb92e302ca3cd40e78653185e0de435d8f3683f706a4100823d03d601d6354831f00ea053a057c183004607a40cb80af215e3cb435681ea815f00440cb81e90306) (q (ReplayFast.packedGroup 6 0x6636b9261185d004e148863b20a9000e011801300063ac400c888b0f1e0ae479681990eb6461a001c01900fe000c009821924be07847964003802642a4009807f000600640a990ac8033004c35890b10d5a07b48574013800601fc00c8013004e010c02c86b9222e446c1bb83bf05ea014410c829d24be01bc105404383c2009e00986b9000601fc00c91172236009c021804504363ccc13081e3047501162f188530fe6497c9198f2f25662e72021c04324be0984129404386123cba013c07f003206c400781a10162164c1b8401980321aa4009802702aa2c645868ba4804f009c00c8013000601fc02f84e1070a05542d285610296460427086a90086191c022405f83320062022c3af008a05e2021cdd71c5e027c3c7817f1c65009e0d88019800601fc0098019070a078401381550abe154c27086b1035a191c7d08179178238da013c6b11879006635e84e102aa150c013801900860ebc7978163216617ec128402782aa150c27086bd004e010c32383ae808708648a1827123d228841de8571061a0424016c47f0999009e75986b11d76164c75b842b030e13d415b40198d523acc72c823d013e164c05a4013800601fc009801900b2078401691172236009c028821924be08e4773402d9102454c016821903260a3432b88b708461b3a016ce590b26497a00cc01304ea010403f80130006056c10c81e102ca496c69e8801051a1b3c21a82cc8027000c03f80130032010c01681b11e5d00b688b911b03c60034016805e8087000c03f8013001e026c058808300f6010a04dc00300fe004c0cc801880f7000c03f80130362006688b911b00323acc10c925f0fa60ecc797401980f600640a98eb680f7285488391172236178c42987b5108a08f492f845d011a330496e918724ea139460d8217042a01ec2b38597077a0eec19882c3195e32b44164013800609d40c0801300a6053a009c27500260b32041c45d021d01fe00781a9010601fc7f881bb0d7201ba03fc08300fe000c00781591fe9020e03f800f00d23fdc88b919501060ac45e5854308463fd41ae80cf22e1020e00780690362003c0708e8080ff01fc00781b100d101fe354800f0352020c03f840300de06ea03fc003001e3a047f8842d1a6601fa041c00f01f5017e0a091172236178c3da823d24be461c10982e700be2d8c04d8332803f13ac2628368803322048a991172236178c42987ab04324c9c5fe842d008e01244f4829d24fe064c0e28455015204242b58313027204ea001c00f000601a40058f2b0106428c00f817b0d5200640e4806f2141020e001800b1e56003c034909d213e428c00f817f0d52028a020c02f01ed000e00180410016020c0078fed06221ae403780f921420ad475740838622427c04182c081f31ae432b82b108f62f2c0378b0d0ab2154c5488d3b09a612fc07e825c8083000c005826711161e3c160800f1fda010414e406f8bf601ba001c1e1000503de32b8150800706c4001407d8a9e0bec18a81b680071844007807d0c76427c75790a3024a0684001407d8016427c75790a3003201f2070c00f01f6003c7f8807d1fe902be972811d1dd102b61e08d2a81471e3c04fc45d108e215444b867f163502465a583652295021e2af8504810701f4851401b8eaa006a040c6090bfe07bc5c586a319b6190203ec4311102445c8a5889522360b4203cc6ad197d01d6328854f2285001e0038dc480df195c156406d83ea368c23140678d6a386a030c6b906f1013e1df8272808b1174076403b80b2014a008c65700e9003e0cb800b0022003c00cc6b50d5a4292007c0110046002c007909d0016008c839800b0046031401d8fa303423ce2007c0110016003c2f48019050601140d88f2b04c205da022c00b001e004400c81891d5e362c8328175219201060d08d4c803302e4007c00b00220064832800b00320044022909f0ca2003c0338be100823caa022c00b002200640f08f2b03d6419200cc00b002200640e9800f00ce0114027804180820012027c00b03a63c7c79d80c505ee014c77480ad03e5011600581d317c2041483a401980220064329800b009d00660f08011001600645f080c503ae3ba200cc01103ae0762008c00f0046004400c86030bfe01b4166831f008a09d42f3806f02b606c40b2806102be0602037c3bf04ea17842f48d2709d6130c2a1914303020784318814480db0064008802300da42b43259117223601bc0d88f2d0046192c833823d230e1d6c3188113215101be00c8011004601b4856864b110e223430190af0bfe42ac88b919511122bfc3f987551afa35ec2f481891d621c8c21a8389098a0d7433484c10442187c31185430d9245c414b8ad080db00642ff85e90022059c445878f00da06c402c807904c201bc83481e3001901e67978f3303a23cc2037c26120d242cc92f83db067901b600c801102ce17fc2f4816900da3acc03c906880db003c00581a90121014672c81e31cd900660088023003206c4028824f00de01b40b28181008a04b411e845d00fa043c070407d84ae150c083899101360a6a036c011003201bc1ab81b1004601b4008801900de0d5c2f1885300fa01440d88081031a2f847738da11e6501f6008801900de0d5c2f18853049e01440d8808104da0632037c0590031009e13c906e803300440118027051e) (ReplayFast.packedGroup 6 0x1fc675418f80fe0a720c6c07f1441062e03f82a6830f01fc391418580fe4d5a090c07f0241060e03f8280814b01fc052418180fe2b620bfc07f26c905ee03f92dc82f301fc5e3417780fe27a20bac07f17f905b603f8c3a82d301fc47c416780fe2f9a0b1c07f185d058603f8d3482bf01fc62a415d80fe45da0adc07f1ac5056603f8cb082a701fc598415180fe2d2a0a7c07f2295052e03f8ae2828f01fc445414580fe221a0a0c07f110104ee03f9116827301fc336412b80fe102a08ec07f081d046603f8668822701fc335411180fe19ba087c07f041d042e03f820c821301fc10841078bd2024a072c09300a9035e3d780af9f02020e062903880c301840f0806880c301fc355888b22c60184148819300f335cc10d855680c31e3c80f80830fa61ebc7ba40138026018400e8fd480ef01fc81280af003a3f547648e968027004c81f401d803a065c82a406180464124819807700f20e140aa84e10a1e415c359806101ea00148c080d7064e347203cc07900ee3a5c10c902480f3415403c807f01ca458c0c781c303260a3403080f504f6495a072c07f20aa01e444540d580fe2e7a030c07f1c2600740309054803b007482940138026414a057c2f7206501e63579032803b01fc3568013207e178c3f9801d07122dec03bc0d504750076009903f004641241e083bf1c26414400e8079051a29a47ea865b2065007603f8013207e1ab488b88890eaa008c82484c5003a0f041c18e1306ba084c2318fd501ca409200ed03300fe1ab450a9121004641241d384eb097a150c1239024802701fc0119049020e03540068d5b20ae1ac4009863b20aa4dc44438845111a02bc0e181a109be31ec1cc84230772129400e835d074e30bc10984eb20a21d8446e852100ed004e7ea903300262ac48124107817240ca07fcbdf1542490207ec07f24e103e603f915881c701fc52340e18e72086c88940af8c0a061203ec07f0bc501ce03f80e280a301fc90e400980fe2852001c009000601fc20180230332065c05b8165015e3bac03e8f20800701fc001840300e601440cb85f3016e059407e8881222e29ec89a88512566396a039c07f0006003c02a80231e72376c35a842b166e2b6c1d6914b077213140488f470a861f3c1a784bd15d249a2004c00300463cb46eb8f2b18ee065c0b2400380fe000c039863b016e0594440889502c21d544648f1c80070024070800308063b9c0cb80af016d01ce00480e100e60142070c0e100130024005805481c3038430280231e5a3c8453d82f7018a397446880f91dd503f6357805100e603f2028c05101c3065c05b405180fe014405786af222e446c07080fd0332067c72f8db918ee396a07ecf231baa31dc78f40e180a202bc007805501c206647918e571032084c91880fb854202a2070c07f0c0a1d5402880af0d5e445c8ca911b00460bdc0cf874f0ece066472f8269268631ec11b85ef0a420822057c07f0d5e445c88d800f00aa000c772800d015e067c3028e51049e02a2028c07f00061ad40cb80b700a2445c88d87af1dca067c0128e5080a301fc35a800315fe445c88d805101c23b946e7819f048600bc72840e180fe1ad488b911b006a03246ea819f0509014603f86b5222e446c78f819f00b2396a001c0c500a23cbc00180550012065c78e816505f6038401780fa81c30144797800300aa002432b8f1d05f6065c0b280e11e561b7407dd0c91cb1038603f80f71e62038419b8dd681ef01fc3c6400380fe000c78e4051818a03dc004805500a23c7207bc0c5032e059403f807d1e3903863818008816f038477980b703ae3d4205bcf2702ca02dc7328f3505ee43247ac40e1818a3cd205bcf2700fe3d640b2819900fa3bca01dc07f02ca0e747a0803b001e3c64042888b0f1e02dc0ef87031eaa00a41df9357098a12fc27e885f01be20fc0dc8213046e083479340b780fe3d7461d884502ca337c66e8de3078208948fe9357243a166424484ed0ada218a042c25b06cd00ee03f80091e3201a47a0888b0f1e3c9c013804302063d7473286bb00760de46f140559e1a01fc04280551e361ac4445878f1e2e3c2c0cf80591ca902160428f191e1602dc03480f71e1902de07080b71abe3c3a070cf0b160e3b8c07080851e3217a478682f701ee01a478b88d101f3150c127825681ef473c78b40e1810a3c647898e551e2e29ec78540b780fe02145838ee31e26008c78880551e361ac42f187f3016e39542168a631ac60e341dc83c11e2a13146e9800524ae07d408b40b7960e0664771408580fe2c1c7718f1300aa3c6c35886b9010a04840cc8e54810b18ec787405580fe008c78880551ba61aec3238f0d0d6a137c1bc8f0e80ab01fc0118f11016e3c3c02a8f15077e191c78684c50d6a4d5a02acf171e1600ec72a821d0606021478685431e320bdc02a40b781c202dc03440e19e1618ec78c86ad0d76008c7888f170436137c25f8bf906ba13ac8908d1e819f01fc1bd40b589aa1972054d207169e01741598615169e07740df40a384b60452050c00b20c9027e7958cc1213d021e04384fd0f65026e12492d316c9020e81b82231d2101fe63e807f03ae028203fc0c502cd01ee69f8f7280bf003c162806880a31954001404588ee00d42ae8c568087194c013888b055e0bdc3c78817028e2b0a013c6530005)))) (q (q (ReplayFast.packedGroup 6 0x647bb80cf077e1aec0b18f828033356c00c8f82803f003c035801f18f600f46ad84df2562108c15092c7077202040ae814b00ba114c02a824d182205ac5478096803f003c7b98f77219e084c2318de718ee3dfa00ac011003e2e3405c80c5040e00547c6803b85ee433c10980fb034d005606280b90022008400f8207002a03ec01d4043971a1e0c0ef85ef1abe06ca01dc1a7007a084c6a690cf1f0d00560ac80cf1a6e056c0bf83bf028e05042cc85ef0052109421487a310ee1e0c0e1862b026e00546fa40218022003c05c80c500463e247bc8b8d1f62007c7db86b30eb6065c7da8b27219e08dc1098b0526ea069c0e1828d0032073c0b1401f816607840424011818a007c00880691ec206c435a8e6705ee43247b64011818a007c05880b90022046c062801f016200ec7c98f73055e1acc0b38f8d030602940e18de901ea495c02c8071004207841f98ba5017e055412f403b803e0314103811b05ee00ec0868f7e80770bdc00f80c5040e04340218fc8803f038c05c80451ab6066401d801f0046191c18184c509c2150c2af804b1d7a0b4c866404b8046012c7668ec7052206dc765404b831a0b4c8714045822a066401d801f0046011403380771d2a03e442a883b009501de00583e71d79019e0118113035101160718115033200ec00f8023008a3a540218ece808b045401d801f004603e442a883b0096011435c8155070a07fc2af804321c9012e081880122a601da022cba7028d00ee00f80b900463f840cc8ea3007641cc05190230d6a011484382af030602940e18e1f021603d40258004808b008c3238303098a150c2af818d20fd00ee011800b1ab60454811401f8236011400f80d300d1007e02280af0306071c00f800b00ce38740d08f1f03ae041483a401f808a00ec01a855f060604c403e8009108a1fcc2f984c3003e130201dc0af01ae060c0d581c70386011411b811b00ce00ec7108005021603d4029804b8096045c28480a680cf04b4085806680770e040c181c7027605144288813019210b40ba817b08a6021c0488aa50075021e148808705160b9c05b40c9833237040d081051cad02de216817702f6150c6198b2c815f011408d80c501c61ad40cc8e8f015e40840648e0b000a042c960811700fe004c2628291085a01e49164045823602dc07180e10d6a0f9c32b88b7008a00240e440e1823602dc07181a100aa004c07080c1023a03e68b1878f262209f40c740c180aa072c060817d0391038608d80b701c6068402a801308ba0f9c0cc80b70236004c071810b000a01fc08b829109be07240708e9a81c7068403440b781ae038c0d0823d00d2059405b8183028e0a440d59163102e064c102828a81c7035c11b80e305961ae41b58aa52476479464340e381ae08f40348183038e042c0cc83e71b71035e08f810901f2047c06b80670332002c6e08e1d01c60abc71486bb060604842af8e208213062c14482872216042207cc11f01f2042c0eb805304ea062a07cc10b023e04b407180f90552070c07a800517be141c0538116823f035c08d80c5164e382c00281a106464b0402a801308ba042c08b84c509be04ac810410b800a13840aa811f2301035e06b811b018a2c9c0cc86b51d1e032481080af8f5e02bc00940c98782014400992c10191035e06b811b00d22c9c069c1e102a101de35a80231fa6066474a931700fe18ec35c8155207a07fc2af8076815b008c63d84df053212941ff80bd18ba076c0694095815a025408540ad80463c748368e1b0262419c05681d9804641fc8458ea519d238820e9ce2b1e56419456f8eae83a3008c063906682a3017c7e6411380163fea044d0a521461d5408940098012448441088b70abe114c21183a9011205420c3c0231e59047622e884710aa051c44b811d0d5219fa0a9c14122a6088c21a818703261b140a941cf947e3e8a09ac0f5026907362e391e2839706646df41c983323a4a076c0ed075105f631d807f00aa1ab4073408d88ba024c520845d0d524dbc046854f1efe06640be41c59d3206647be406388ba10ac0ab8a41159a213435484eb226a018a043c29101a901160228086837707d40268004816b173405a40438d62010a040c375010102a6054811a8373003c009404b81fe012a0dbc6ad03f906ce01187888317062c013406d83ea17fc30486410d4601b20afc4df01ce1aa425f815f098106b63618c5680bf003c7f1805f1fb906a60118fd2834b42ac8578eb12162427485489ab0d560142095c42d071a44dc0954051885a01420cfd0af2162058c855415f89d6150c0af408398f6108c31d80830d5a067c0d081b71ee9067e31d80830d5a008c0cf9030833b009c83440eda276047206bc1c70305031e0139030815f06840cf407f815e008c8268083208a06747ed807f1c3206840cc81d700aa001474e8013085a1174625905b0bfe07d4026407f80fe008c8268083208a035c00991c9018d035e011904d01064114060c45d01d9020e0418f810332035c0098023209a020c7c081a100aa117482f902b1d3a10c413580c1109a30a444a87371191067e0738054833b40e40ce905f20560bdc086419d8d6a40e203fc1a100a9006603f8018812301fc048408d80fe0232064c07f0191041603f810481cf01fc07340ed80fe03b20cdc07f2525065603f8a868323) (q (ReplayFast.packedGroup 6 0x31449038059017603f43ad81871c5a3ac404e8a4c807f157c02d85590cae4a2408a8197181e185401f85e90c0a12fc26280a9169e0b94002877302e2105c34592410542032c34b832f0426001c08a819704ea008c6288141030a225404440499a76129c163403f8ab2195c01f8047822a026c6a5403f8c2a04543c1804717e600fa023c245049204540d1884b044e47b201fc55f0ab24a2407740398c2a07042f984710b661d12019c0070349006e836906500363a7a015c097013200ac484402d800e40ba013c00f0021005e00d821d043e005a00dc0170d7a10d400680390036150c019803f004e054c023855f005a3dca023c05f002500ce21a812d029d009e08d801b086a003401f815b19d2009c38183d31c4100b60078a0506b9006e00b802d09821aa401981530036001c027401b80363f8a019c6a90806005c0a9805f006500b600b8435098a0e343f98afe802f005c02384e1005900fe0fb855f0d6a41a2016c435005a0e244199121002e1fcc41a8851007e1ae4559403f801a3e44029816d069e426a016c017086a0f041df803f0ea600b48498e2700a20444109822308c63fa2016c03f0ea60efc1e083b9002e10d435c80ab097e16940248111044600b4201857d0ac2065c0858dfc805b02ac00680270d7200e4037804d005901260558543001a2264444885302ee009c2fd8251009202aa01fc3bf002e003401f88991112214c02880ab0a8605dc013923f0093012409d40519132214c44a800d1f22014c1a7909b02f241ba01fc017007e214c028804680a7150c2af8177211901461df83c10772003401c86b90156150c0bb802d0abe01360858e20809301243588f928093157c026403f802e00fc023c00720dd00fe1df803f02da191c84a403f807200341dc83c1077e1ae4016843502d2042c029402d9bd23e34036806f0161009e844855f1f19005e21a821d002e01243d487ab101222646cb88910e6e04ea00bc027086a003400b88911132226c3f9878f0712365c1de830d0059005e18d821d086a011c9678017007e0602023c31b086a1ea441a8046802f0c6c21a8017008f0e2401fc3bd005b15c40164017863615c421a88352236005c6cb4027843a10d4006838d02c220d43d4911b11124b3c0248d9711220c6c2bb80178e6e056c34e854d114d00460039036801b0404006840305f210b42a7884d112a00fc0078011004e005c8638075029e22ac262852307761aa426084bf09d61694076856108b6158c266887b10561df43bc81191ad100fe006842d05f2213489a885b10aa1e3c01982fb024a1f240c78237000e42ec81b92d31fe900ce003901f20da013c08d400d80a20bec006821d086a365c40488010f561fcc44a8047009235e41c4838d112204e424c8571077a1d5413184cd246e2192006c05105f6040402d80390702008c0038027216a40dc08d804521861ac40ea80f1219e08dc10992d321760efc0ad803f21ba033c00693750bde00cc1fd81bd182a2932028c05100bb001c8364051800e0142029c16d1c51014621a8101007241a4027811b1fba407c1118abb06ba386c83784e102aa03d42a98e0c809f10d4007901f008a04c40ad906b19d21c0c70d404d8d62423a025c00720cd011665280848087062408d8e91108a0efc0d8805519820164009403b800e407a01ac00703a1008600380831f9d007e0038026803b1ab403f401b856201a2006c0f70be6033a003c01f0022001c0dc801b001a06840078055052601fc3578199004211749b792e9017200740dd80c1085a410a010c011001a068400780070036007c0be81b8803b003400881a1001e001c02a801f0372006c0af800d00220a4c007800700fe1abc0d08055003e06e400d80b9003a0014029804d01fe13ac0cd401d800e0044007800d0036007c0dc81a100aa0a4c03f86af08ba066400e82f7219e030410e905902fe410a00ed0211d1e013c0284007802202e400e803b000d0076008800d04b60a4c13a400781720044021800d04b6006c149801f00061abc359909a80072e3405681a1033204ec03e8851108a000c00381d920e9001e0118cc108ba05ec0278007113a4d7a001cf2300063c9200dc0b90022006c021800d003a02b4149802304b62e9c0c4861501520a840a181a701b2084c2628c09004649dc840819120e5006e00680110526066400f800f0046006a00ec00d00220a4c0cc801f001e008c5c6801b803a3a5403f90230036412a00fc00d0022005601a910e801b004400780b9018a008c010800d002a187400f81e10d6a01142f986b90d76012c1df817f02b6056407b8453084613ac01784190ab2154c05a808b05ca03d41fd805d034600a41098c091ee501760e18c15025201ca025c05b0c3a003c0118f771f563eb46a691af00861c3439283fb1bda0f1c5f54045801e033c0998f76803f31ec01282db09be10e470680f501790056008800d002a31ec01282db09be001470682990033105429f85050a121eca00ac6b50022031400a800f1eee2e347d340158022016c006910f00660164010800f0172031401180151efa3e3473a8eef00860bdc6f983fb147e027409e8a4c802b443c0198059001e2e340618e691bce33a47bf400d818a00340088021001e02e406280151ee6065c35a82f700fe007c7be90cf0426069c0d1828d0386) (ReplayFast.packedGroup 5 0x9e0eb800f004e00c40198657005e0d6422080388063000400780310076065c03f8c2d004d00ee17b82fb1ee900e662e81ac804f000401340378cae0104091800c8063003c00dc0010075002e01c8031000e002c01b81b1003500e601b8023009500de00f80318002004401881b1000200dc31d807f00723f3403c803d000200c401c8fcd03623a3c03c80370c76206403f4039806e00c40d88039007e000473e863b14f601fa01fc1b10062000401c8e7d043a00dc31d807f007b004c19a8bca8073000401b863b00fe00e40098bcb0d5a1d542118194807300dc0d880010c7601fc8e78a7b1d2100de0d88033800e00aa018c00700610036000802320963a6c821800d1efd00ae000802a80630004018863b00fe06c401988d908463a4480f8a77206d00ce26f8031800240dc00081b1005740bc014c0011d22005c0e84015800e40c2000c045022a2e3400040039d3e005c8364001822a1854011800100062fdc3c181df0bd206fc2618e0f01be217a001c115032e02a45a780050056005428487730052000c017819900b600c42e7875f00a100c601184851a85000e00a85090052179c0238237022a17a427e802b000a02a4000819704ea185415092a5006200dc0a180d101ba04bc173803301e2000a019c6150002005428484fd0052179c2f492a5006204543028197004600ca018cdb50d860122014c0a9022a00a415080ad007900a608a81970152212c0e1801509d609d4011800718a203f40cf40158002130c2f48115097a00a401881b501d203340d382130152093c11b802b09be13145a780eb0c2a17cc1aa803902e2005402f40398b8e16d455740318be604549038030805704549038001049600ac26185f3006300e40e6804680570454608824b110602a4000850901be011c2f385f30982015c15080d08003014c08a92070002352409a400180a6013c01f8115000200ac05680a9022a00fc0278053000200ac02684c50062065c13a8023000e31440d2807d030a211404f402b8c2a07040de80a90542001401b802b029a03cc2b085e70b523612015c0d101b2036c25b931b1a2e171c0154001822a02a41508053000a00fc0cb8c0f046e092c01b800103b602b4026832f098a084c02fc0070046314404a909f03a6428a029c115032e303c0cc805b022a02a4028c22905420524197404f822a065c60785a5009e00140cc817300b615fc054822905420cba027c005007e12cc2d280a9009a158401b857f19da220a026c11503b60a8406c403f822a18542ac8553007e01340ef8c0701be06fa026c03f022a12cc54b84eb0abe001c01183fb00b64a2408a819704ea))) (q (q (ReplayFast.packedGroup 4 0x5a004c01b000a000400786090cae0ed403f800d239e00540158041001100360048015006d0026000800f0c12195c1da807f002a008c00c904b20864184355800900b2003200cc019002f001c00b40198002006400786090cae0ed403f80050036473c01440198002003c3048657076a06bc0cc80010036001401d810c802f00048178015800218ec03f80050046006c00b8013002a412c8e780c6802f000400d863b00fe003c35680050276446c0938079021e1ebc01d40158002002c0be400f8002008c00a8001001e005c35d800b00aa006404980130cae048c03d4019800a000400580550032003c00b86bb012604340098657024600ea007c00f000200b4000863b003900660008010802f000400880230002003c0028017204640f4827821b0c7601fc355910501a9005e000800b00aa003c0028189002e001c817903b0c7601fc0738013004a018200bc0010d5a01fc31d90470d6640ba007c0010046005400080110002005c0078019206a03140e24019802e001403e80070085003e000800b00aa018c009816f0d5a1ad403f8065005100160058069001e000401384df18f60a6401080130f5e009416d800500323832010c001001601a40078021004f003c000819700fe009c00986ad000e00be000800b00aa008c817808d2061) (ReplayFast.packedGroup 2 0x174004c01f000b00040048013003600540028023001e1ae4008821b001a40f48188bb905ee1e3c087400d801e0034000800902de1ae4009800b01c900460068001001205bc35c80130016015401180932095003e0088007001d0046000801c801f00040048013002a00ba006c001002200040048013027e)) (q (ReplayFast.packedGroup 1 0x4006800f02762144003819d020e055c0479064801f001c0048005025a18ec0058001001a067403190648017002c00480071e3900060008034801b) (ReplayFast.packedGroup 0 0x240028001000e002c00180a0801701640058009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43142 : (runProg 6 (evenMask 217) (s43142,get4 s43142 0) p43142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h66 h67 h74 h75 h85 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s43142 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R Z7526 u118 118),(R u65 Z29 65)⟩,⟨Z1040,Z4662,Z1040,Z1040⟩,⟨Z1870,Z5743,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6796,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3765,(R Z7654 u85 85),Z330⟩,⟨(R u9 Z1264 9),Z4923,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u119 Z2022 119),Z5942,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2828 119),(R Z6948 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z618,Z4018,Z618,Z618⟩,⟨(R (R Z1515 u89 89) u125 125),Z5266,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u75 Z2224 75),Z6314,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3047,Z7087,Z3047,Z3047⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4350,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u112 Z2385 112),(R Z6501 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7420,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3613,(R Z7568 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1111,Z4736,Z1111,Z1111⟩,⟨(R Z1923 u97 97),Z5771,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2646,(R Z6821 u85 85),Z2646,Z2646⟩⟩,⟨⟨Z357,Z3828,(R Z7691 u89 89),Z357⟩,⟨(R u74 Z1350 74),Z5070,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),Z6045,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2872 119),(R Z6972 u85 85),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z654,Z4122,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5322,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R Z6353 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3094,(R Z7109 u85 85),Z3094,Z3094⟩⟩,⟨⟨Z931,Z4438,Z931,Z931⟩,⟨(R (R Z1786 u33 33) u51 51),Z5516,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R Z6584 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R Z7442 u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z267,Z3645,Z7591,Z267⟩,⟨Z1165,Z4808,Z1165,Z1165⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨Z2677,(R Z6851 u118 118),Z2677,Z2677⟩⟩,⟨⟨Z404,Z3860,(R (R Z7724 u89 89) u118 118),Z404⟩,⟨(R u32 Z1414 32),Z5143,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z6096,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨Z2959,Z6995,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z702 74),Z4194,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1582 32),Z5410,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6404 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u61 Z3118 61),Z7134,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨(R Z988 u67 67),Z4514,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1822,Z5624,Z1822,Z1822⟩,⟨(R u48 Z2471 48),(R Z6719 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3397,(R Z7474 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3708,(R Z7625 u118 118),(R Z295 u66 66)⟩,⟨(R u32 Z1219 32),Z4899,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u55 55),Z5862,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨(R u75 Z557 75),Z3882,(R Z7771 u118 118),(R u75 Z557 75)⟩,⟨(R u96 Z1456 96),Z5186,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z6160,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z2997,Z7068,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z762 75),Z4282,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1642 32),Z5440,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2345 u125 125),(R Z6469 u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7399 u85 85),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z1019,Z4578,Z1019,Z1019⟩,⟨Z1851,Z5706,Z1851,Z1851⟩,⟨(R u49 Z2499 49),(R Z6743 u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3463,(R Z7503 u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3524,(R Z7534 u118 118),Z159⟩,⟨(R (R Z1063 u5 5) u17 17),Z4686,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6801 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z340,Z3773,(R Z7661 u85 85),Z340⟩,⟨(R u9 Z1273 9),Z4932,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2032 48),(R Z5981 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2833 119),Z6953,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4050,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1519,Z5290,Z1519,Z1519⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6319,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3051,Z7093,Z3051,Z3051⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5480,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6524 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,(R Z7425 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3617,(R (R Z7573 u85 85) u118 118),(R Z193 u66 66)⟩,⟨Z1138,Z4753,Z1138,Z1138⟩,⟨Z1929,Z5784,Z1929,Z1929⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6827 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3832,(R Z7697 u89 89),Z378⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R Z6053 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2893,(R (R Z6977 u85 85) u118 118),Z2893,Z2893⟩⟩,⟨⟨Z664,Z4138,Z664,Z664⟩,⟨(R u96 Z1558 96),Z5351,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6360 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R Z7116 u85 85),Z3103,Z3103⟩⟩,⟨⟨Z936,Z4454,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5538,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6620,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R Z7448 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3656,Z7597,(R (R Z272 u2 2) u5 5)⟩,⟨(R u119 Z1192 119),Z4833,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1972,Z5814,Z1972,Z1972⟩,⟨Z2681,Z6861,Z2681,Z2681⟩⟩,⟨⟨(R u74 Z497 74),Z3864,Z7735,(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),Z5147,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2153,Z6116,Z2153,Z2153⟩,⟨(R Z2968 u50 50),Z7003,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z714 74),Z4214,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),Z5415,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u61 Z2305 61),(R Z6432 u118 118),(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨(R u61 Z3124 61),(R Z7140 u118 118),(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨Z993,Z4530,Z993,Z993⟩,⟨Z1831,Z5649,Z1831,Z1831⟩,⟨(R u112 Z2475 112),Z6725,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,(R Z7481 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z300,Z3716,(R (R Z7635 u85 85) u89 89),Z300⟩,⟨(R u96 Z1235 96),Z4906,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z5866,Z2007,Z2007⟩,⟨(R Z2755 u50 50),Z6933,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3886,Z7785,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u61 Z1473 61),Z5208,(R u61 Z1473 61),(R u61 Z1473 61)⟩,⟨(R u74 Z2182 74),Z6296,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3006,Z7072,Z3006,Z3006⟩⟩,⟨⟨Z766,Z4298,Z766,Z766⟩,⟨(R u96 Z1646 96),Z5454,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R (R Z6475 u85 85) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u61 Z3223 61),Z7403,(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨Z1024,Z4594,Z1024,Z1024⟩,⟨Z1856,Z5713,Z1856,Z1856⟩,⟨(R u113 Z2508 113),(R Z6781 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7509 u85 85),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3543,(R Z7541 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4710,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1899,Z5751,Z1899,Z1899⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6809,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z3799,(R (R Z7673 u85 85) u118 118),(R Z347 u67 67)⟩,⟨Z1316,Z5001,Z1316,Z1316⟩,⟨(R u48 Z2041 48),Z6000,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2837 119),(R Z6960 u89 89),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u9 Z631 9),Z4066,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1530 32),Z5306,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,(R Z6330 u118 118),Z2232,Z2232⟩,⟨Z3075,Z7098,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4390,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5487,Z1750,Z1750⟩,⟨(R u48 Z2402 48),Z6545,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7431 u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3632,(R Z7579 u89 89),(R u65 Z231 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4767,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1934,Z5788,Z1934,Z1934⟩,⟨Z2669,(R Z6833 u89 89),Z2669,Z2669⟩⟩,⟨⟨Z385,Z3848,(R Z7703 u89 89),Z385⟩,⟨(R Z1383 u11 11),Z5103,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2079,Z6062,Z2079,Z2079⟩,⟨(R u61 (R u49 Z2904 49) 61),(R Z6983 u89 89),(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R Z669 u73 73),Z4154,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z6380,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 Z3108 61),(R Z7122 u89 89),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4470,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5582,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),Z6668,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,Z7455,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z281,Z3665,Z7606,Z281⟩,⟨Z1201,Z4851,Z1201,Z1201⟩,⟨(R Z1976 u118 118),Z5837,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u61 (R u49 Z2698 49) 61),Z6886,(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3869,Z7742,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5164,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2164 105),(R Z6127 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z2984,Z7010,Z2984,Z2984⟩⟩,⟨⟨Z724,Z4234,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5426,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2317 u41 41),(R Z6453 u85 85),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R u61 Z3130 61),Z7149,(R u61 Z3130 61),(R u61 Z3130 61)⟩⟩,⟨⟨Z1001,Z4546,Z1001,Z1001⟩,⟨Z1839,Z5662,Z1839,Z1839⟩,⟨(R u112 Z2479 112),Z6734,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,Z7491,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z320,Z3756,(R (R Z7641 u85 85) u89 89),Z320⟩,⟨(R u96 Z1242 96),Z4912,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z5870,Z2014,Z2014⟩,⟨(R u119 Z2815 119),Z6937,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z590 u11 11),Z3986,(R Z7803 u118 118),(R Z590 u11 11)⟩,⟨(R u61 Z1481 61),Z5230,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R Z2210 u41 41),(R Z6302 u85 85),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3021 u51 51),(R Z7077 u118 118),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z774,Z4318,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5458,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),(R Z6485 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3255 119),Z7409,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1029,Z4614,Z1029,Z1029⟩,⟨Z1860,Z5720,Z1860,Z1860⟩,⟨(R u113 Z2514 113),Z6785,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,(R Z7514 u89 89),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3564,Z7555,Z184⟩,⟨Z1101,Z4726,Z1101,Z1101⟩,⟨(R Z1918 u97 97),Z5757,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2616 113),Z6815,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3816,(R (R Z7680 u85 85) u118 118),(R Z352 u67 67)⟩,⟨Z1329,Z5056,Z1329,Z1329⟩,⟨(R u48 Z2048 48),Z6024,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2862 u55 55),Z6965,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z647,Z4082,Z647,Z647⟩,⟨(R u32 Z1534 32),Z5310,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,⟨Z3081,Z7104,Z3081,Z3081⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R (R Z1762 u66 66) u97 97),Z5504,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2406 48),Z6564,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z7436 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z247,Z3639,(R Z7585 u89 89),Z247⟩,⟨Z1151,Z4782,Z1151,Z1151⟩,⟨Z1951,Z5803,Z1951,Z1951⟩,⟨Z2673,Z6842,Z2673,Z2673⟩⟩,⟨⟨Z398,Z3855,(R Z7710 u89 89),Z398⟩,⟨(R u75 Z1405 75),Z5122,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 Z2121 105),Z6080,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z6989 u89 89),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4170,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1578 32),Z5385,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6396,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u61 Z3113 61),Z7128,(R u61 Z3113 61),(R u61 Z3113 61)⟩⟩,⟨⟨(R Z983 u67 67),Z4490,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1818,Z5600,Z1818,Z1818⟩,⟨Z2453,Z6713,Z2453,Z2453⟩,⟨Z3392,Z7462,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z288,Z3677,(R Z7618 u118 118),Z288⟩,⟨(R u32 Z1212 32),Z4871,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1984,Z5852,Z1984,Z1984⟩,⟨Z2736,(R Z6890 u89 89),Z2736,Z2736⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3875,(R Z7754 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5179,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2168 105),Z6148,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z2993,(R Z7022 u118 118),Z2993,Z2993⟩⟩,⟨⟨(R Z747 u11 11),Z4266,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1628 32),Z5432,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u105 Z2332 105),(R Z6460 u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u61 Z3166 61),(R Z7164 u118 118),(R u61 Z3166 61),(R u61 Z3166 61)⟩⟩,⟨⟨Z1015,Z4562,Z1015,Z1015⟩,⟨Z1846,Z5692,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6738,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,(R Z7496 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3761,(R (R Z7647 u85 85) u118 118),(R Z325 u3 3)⟩,⟨Z1255,Z4918,Z1255,Z1255⟩,⟨Z2018,Z5914,Z2018,Z2018⟩,⟨(R u119 Z2821 119),Z6943,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4002,(R Z7810 u118 118),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u61 Z1485 61),Z5260,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨(R u105 Z2217 105),(R Z6307 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3035,(R Z7083 u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4334,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5463,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R Z6496 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7414,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z4634,Z1036,Z1036⟩,⟨Z1866,Z5724,Z1866,Z1866⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6791,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3505,(R Z7520 u89 89),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3519,Z7528,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1041,Z4666,Z1041,Z1041⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z334,Z3767,(R (R Z7655 u85 85) u118 118),Z334⟩,⟨(R u9 Z1266 9),Z4924,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u119 Z2023 119),Z5956,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2830 119),Z6949,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u9 Z619 9),Z4026,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5267,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u75 Z2225 75),Z6316,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3048,Z7089,Z3048,Z3048⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4354,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5477,Z1723,Z1723⟩,⟨(R u112 Z2386 112),(R Z6504 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7421,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3614,(R Z7569 u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨Z1114,Z4737,Z1114,Z1114⟩,⟨Z1924,Z5773,Z1924,Z1924⟩,⟨Z2647,(R Z6823 u85 85),Z2647,Z2647⟩⟩,⟨⟨Z359,Z3829,(R (R Z7692 u89 89) u118 118),Z359⟩,⟨(R u74 Z1352 74),Z5071,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2065 112),Z6046,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2873 119),(R Z6973 u85 85),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z658,Z4126,Z658,Z658⟩,⟨(R u96 Z1549 96),Z5326,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R Z6356 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R Z7110 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R Z932 u66 66),Z4442,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5520,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6592,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,Z7444,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3647,(R Z7592 u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z4811,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1963,Z5811,Z1963,Z1963⟩,⟨Z2678,Z6857,Z2678,Z2678⟩⟩,⟨⟨Z405,Z3861,(R (R Z7725 u89 89) u118 118),Z405⟩,⟨(R u32 Z1418 32),Z5144,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z6110,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨Z2962,(R Z6996 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z703 74),Z4198,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5411,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨(R u61 Z3119 61),Z7135,(R u61 Z3119 61),(R u61 Z3119 61)⟩⟩,⟨⟨Z989,Z4518,Z989,Z989⟩,⟨Z1826,Z5627,Z1826,Z1826⟩,⟨(R u112 Z2472 112),(R Z6720 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3401,Z7476,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3710,Z7630,(R Z296 u66 66)⟩,⟨(R u32 Z1221 32),Z4900,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2002 u55 55),Z5863,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2749,(R Z6896 u118 118),Z2749,Z2749⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3883,Z7773,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5187,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2177 74),Z6164,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2998,Z7069,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z763 75),Z4286,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1643 96),Z5441,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,(R Z6472 u85 85),Z2348,Z2348⟩,⟨(R Z3207 u125 125),(R Z7400 u89 89),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z1021,Z4582,Z1021,Z1021⟩,⟨Z1852,Z5707,Z1852,Z1852⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6745,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3464,(R Z7504 u85 85),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3525,Z7536,Z160⟩,⟨(R Z1064 u17 17),Z4690,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5748,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),(R Z6806 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,Z3774,(R (R Z7662 u85 85) u118 118),Z341⟩,⟨(R Z1276 u17 17),Z4934,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2035 48),(R Z5988 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2834 119),(R Z6954 u118 118),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u9 Z625 9),Z4054,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1520 32),Z5303,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2229 105),Z6320,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3052,(R Z7095 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5483,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),(R Z6528 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3322,(R Z7426 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3618,(R Z7575 u85 85),(R u65 Z221 65)⟩,⟨(R Z1142 u85 85),Z4757,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1930,Z5785,Z1930,Z1930⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6829 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3842,(R Z7699 u89 89),Z379⟩,⟨Z1362,Z5093,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R Z6056 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2895 49),(R Z6979 u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z665 u73 73),Z4142,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1559 96),Z5362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z6364,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,(R Z7118 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z941,Z4458,Z941,Z941⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6624,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,Z7450,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z275,Z3660,(R Z7600 u118 118),Z275⟩,⟨(R u119 Z1193 119),Z4848,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1973 u118 118),Z5815,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u61 (R u49 Z2686 49) 61),(R Z6869 u118 118),(R u61 (R u49 Z2686 49) 61),(R u61 (R u49 Z2686 49) 61)⟩⟩,⟨⟨(R u74 Z498 74),Z3866,(R Z7736 u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),Z5152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6121 u85 85),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨(R Z2970 u50 50),(R Z7004 u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z715 74),Z4218,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z5417,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u61 Z2309 61),Z6440,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨(R u61 Z3125 61),Z7143,(R u61 Z3125 61),(R u61 Z3125 61)⟩⟩,⟨⟨Z995,Z4534,Z995,Z995⟩,⟨Z1832,Z5652,Z1832,Z1832⟩,⟨(R u112 Z2476 112),(R Z6726 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,Z7486,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z308,Z3719,(R (R Z7637 u85 85) u89 89),Z308⟩,⟨(R u96 Z1236 96),Z4907,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2009 119),Z5867,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2756 u50 50),(R Z6934 u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3974,(R Z7788 u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u61 Z1475 61),Z5211,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3009,Z7073,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z767 75),Z4302,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1647 96),Z5455,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R (R Z6476 u85 85) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u61 Z3224 61),Z7405,(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨Z1025,Z4602,Z1025,Z1025⟩,⟨Z1857,Z5714,Z1857,Z1857⟩,⟨(R u113 Z2510 113),(R Z6782 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,(R Z7510 u85 85),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3559,Z7543,(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z1901,Z5752,Z1901,Z1901⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6810,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z348 u67 67),Z3800,(R Z7675 u85 85),(R Z348 u67 67)⟩,⟨Z1322,Z5007,Z1322,Z1322⟩,⟨(R u48 Z2044 48),Z6008,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2838 119),Z6961,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z634,Z4070,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5307,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2233 75),(R Z6331 u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3077,Z7099,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4394,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z5491,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2403 48),Z6548,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7432 u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3633,(R Z7580 u89 89),(R u65 Z233 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4769,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1940,Z5794,Z1940,Z1940⟩,⟨Z2670,(R (R Z6834 u89 89) u118 118),Z2670,Z2670⟩⟩,⟨⟨Z386,Z3849,(R Z7706 u89 89),Z386⟩,⟨(R u75 Z1394 75),Z5104,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2110 105),Z6064,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u49 Z2908 49),(R Z6984 u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z670 u73 73),Z4158,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1575 32),Z5371,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R Z6381 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u61 Z3109 61),(R (R Z7123 u89 89) u118 118),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4474,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5586,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),(R Z6680 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R Z7456 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z282,Z3668,(R Z7607 u118 118),Z282⟩,⟨(R u32 Z1206 32),Z4854,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,⟨(R u61 (R u49 Z2699 49) 61),Z6887,(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3870,(R Z7743 u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5167,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2165 105),Z6130,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z2985,(R Z7011 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z738,Z4254,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5427,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2326 105),(R Z6456 u85 85),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3158,Z7150,Z3158,Z3158⟩⟩,⟨⟨Z1003,Z4550,Z1003,Z1003⟩,⟨Z1843,Z5671,Z1843,Z1843⟩,⟨(R u112 Z2480 112),Z6735,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3452,Z7492,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3758,(R Z7643 u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z4913,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2015 119),Z5871,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2816 119),Z6938,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3990,Z7805,(R Z591 u10 10)⟩,⟨(R u61 Z1482 61),Z5233,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R (R Z2211 u11 11) u41 41),(R Z6304 u85 85),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R Z3023 u51 51),Z7079,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z777,Z4322,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5459,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),(R Z6488 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3260 u125 125),(R Z7411 u85 85),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z1030,Z4618,Z1030,Z1030⟩,⟨Z1863,Z5721,Z1863,Z1863⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R Z7516 u89 89),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3566,(R Z7558 u118 118),Z185⟩,⟨Z1102,Z4730,Z1102,Z1102⟩,⟨(R Z1919 u97 97),Z5758,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z6818 u85 85) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3817,(R Z7685 u85 85),Z353⟩,⟨(R Z1330 u10 10),Z5060,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2050 48),Z6032,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2864 u55 55),(R Z6966 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,⟨(R u32 Z1535 32),Z5312,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z6342,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3086,Z7105,Z3086,Z3086⟩⟩,⟨⟨Z924,Z4426,Z924,Z924⟩,⟨(R (R Z1763 u66 66) u97 97),Z5505,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2407 48),Z6569,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R Z7438 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3641,(R Z7586 u89 89),Z261⟩,⟨Z1159,Z4794,Z1159,Z1159⟩,⟨Z1954,Z5807,Z1954,Z1954⟩,⟨Z2674,(R Z6843 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z400,Z3856,(R (R Z7718 u89 89) u118 118),Z400⟩,⟨(R u75 Z1406 75),Z5137,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 (R Z2130 u97 97) 105),(R Z6081 u118 118),(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z6990 u89 89),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4182,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1579 32),Z5388,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),(R Z6401 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u61 Z3114 61),Z7129,(R u61 Z3114 61),(R u61 Z3114 61)⟩⟩,⟨⟨Z984,Z4494,Z984,Z984⟩,⟨Z1819,Z5608,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z6716,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R Z7463 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z289,Z3680,Z7620,Z289⟩,⟨(R u32 Z1215 32),Z4875,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1988,Z5858,Z1988,Z1988⟩,⟨Z2742,Z6891,Z2742,Z2742⟩⟩,⟨⟨(R u75 Z544 75),Z3878,Z7757,(R u75 Z544 75)⟩,⟨(R u96 Z1450 96),Z5183,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 (R u74 Z2169 74) 105),(R Z6152 u118 118),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z2994,(R Z7028 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z748,Z4270,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5434,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u105 Z2334 105),(R Z6461 u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u61 Z3167 61),(R Z7165 u118 118),(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨Z1016,Z4566,Z1016,Z1016⟩,⟨Z1847,Z5701,Z1847,Z1847⟩,⟨(R u112 Z2484 112),Z6739,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3458,Z7498,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3762,(R Z7649 u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u9 Z1257 9),Z4919,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u119 Z2019 119),Z5922,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2822 119),Z6944,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 Z600 75),Z4006,Z7815,(R u75 Z600 75)⟩,⟨(R u61 Z1486 61),Z5263,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u105 Z2218 105),(R Z6308 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3038,(R Z7084 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4338,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5464,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),(R Z6497 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7415,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1037,Z4638,Z1037,Z1037⟩,⟨Z1867,Z5727,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7522,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3521,Z7531,Z141⟩,⟨Z1044,Z4678,Z1044,Z1044⟩,⟨Z1873,Z5745,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6798,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z3769,(R Z7657 u85 85),Z335⟩,⟨Z1267,Z4926,Z1267,Z1267⟩,⟨Z2025,Z5957,Z2025,Z2025⟩,⟨(R u119 Z2831 119),Z6950,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z621,Z4030,Z621,Z621⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5284,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u105 Z2226 105),Z6317,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3049,(R Z7090 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5478,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R Z6512 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7423 u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3615,(R Z7570 u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨Z1121,Z4740,Z1121,Z1121⟩,⟨Z1925,Z5781,Z1925,Z1925⟩,⟨Z2648,(R (R Z6824 u85 85) u118 118),Z2648,Z2648⟩⟩,⟨⟨Z360,Z3830,(R Z7694 u89 89),Z360⟩,⟨(R u74 Z1353 74),Z5072,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2067 112),Z6048,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2876 119),(R Z6974 u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,⟨(R u96 Z1556 96),Z5335,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R Z6357 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R (R Z7113 u85 85) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z933 u66 66),Z4446,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5531,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6608,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,Z7445,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3649,Z7594,(R (R Z269 u2 2) u5 5)⟩,⟨(R u119 Z1181 119),Z4812,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1968,Z5812,Z1968,Z1968⟩,⟨Z2679,(R Z6858 u118 118),Z2679,Z2679⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3862,(R Z7730 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1419 32),Z5145,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6111,Z2136,Z2136⟩,⟨Z2965,Z6998,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z704 74),Z4202,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1600 96),Z5413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u61 Z2303 61),Z6420,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨(R u61 Z3120 61),Z7137,(R u61 Z3120 61),(R u61 Z3120 61)⟩⟩,⟨⟨Z990,Z4522,Z990,Z990⟩,⟨Z1827,Z5631,Z1827,Z1827⟩,⟨(R u112 Z2473 112),Z6721,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3403,Z7477,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3712,(R (R Z7633 u85 85) u89 89),(R Z298 u66 66)⟩,⟨(R u96 Z1229 96),Z4903,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z5864,Z2004,Z2004⟩,⟨Z2750,Z6898,Z2750,Z2750⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3884,Z7774,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5189,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),Z6293,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2999,(R Z7070 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z764,Z4290,Z764,Z764⟩,⟨(R u96 Z1644 96),Z5443,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),(R (R Z6473 u85 85) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7401,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z1022,Z4586,Z1022,Z1022⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z6779,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7506 u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3528,Z7537,Z161⟩,⟨(R (R Z1065 u5 5) u17 17),Z4694,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5749,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),(R Z6807 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z342,Z3793,(R Z7664 u85 85),Z342⟩,⟨Z1307,Z4935,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z5992,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2835 119),Z6956,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨Z628,Z4058,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5304,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6328,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3054,(R Z7096 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4382,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2399,Z6536,Z2399,Z2399⟩,⟨Z3326,(R Z7428 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3619,(R Z7576 u85 85),(R u65 Z225 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4759,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨Z2664,(R Z6830 u89 89),Z2664,Z2664⟩⟩,⟨⟨Z380,Z3843,(R (R Z7700 u89 89) u118 118),Z380⟩,⟨Z1371,Z5097,Z1371,Z1371⟩,⟨(R u112 Z2074 112),(R Z6057 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u61 (R u49 Z2898 49) 61),(R Z6980 u85 85),(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R Z666 u73 73),Z4146,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5364,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z6368,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 Z3106 61),(R Z7119 u89 89),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4462,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1797,Z5557,Z1797,Z1797⟩,⟨(R u112 Z2432 112),(R Z6656 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,Z7451,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z276,Z3661,Z7602,Z276⟩,⟨(R u119 Z1194 119),Z4849,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1974 u118 118),Z5816,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2687 49),Z6871,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3867,Z7738,(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z5158,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z6124 u85 85),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z2971 u50 50),Z7006,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u74 Z716 74),Z4222,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1604 96),Z5420,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u61 Z2311 61),(R (R Z6449 u85 85) u89 89),(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨(R u61 Z3126 61),Z7146,(R u61 Z3126 61),(R u61 Z3126 61)⟩⟩,⟨⟨Z997,Z4538,Z997,Z997⟩,⟨Z1833,Z5654,Z1833,Z1833⟩,⟨(R u112 Z2477 112),Z6728,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,(R Z7489 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z309,Z3721,(R (R (R Z7638 u85 85) u89 89) u118 118),Z309⟩,⟨(R u96 Z1238 96),Z4910,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z5868,Z2010,Z2010⟩,⟨(R Z2757 u50 50),(R Z6935 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z565,Z3978,(R Z7789 u118 118),Z565⟩,⟨(R u61 Z1476 61),Z5217,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨Z2197,Z6300,Z2197,Z2197⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z768 75),Z4306,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1648 96),Z5456,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),(R Z6481 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3236 u55 55),(R Z7406 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1027,Z4606,Z1027,Z1027⟩,⟨Z1858,Z5715,Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z6783,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,(R Z7512 u89 89),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3560,Z7544,(R (R Z165 u2 2) u3 3)⟩,⟨Z1096,Z4718,Z1096,Z1096⟩,⟨Z1906,Z5753,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6812,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3810,(R Z7676 u85 85),(R Z349 u67 67)⟩,⟨Z1325,Z5028,Z1325,Z1325⟩,⟨(R u48 Z2045 48),(R Z6012 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2839 119),Z6962,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u9 Z637 9),Z4074,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1532 32),Z5308,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2234 75),(R Z6332 u118 118),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3078,Z7101,Z3078,Z3078⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4402,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5492,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2404 48),(R Z6552 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7434 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3635,(R Z7582 u89 89),(R u65 Z238 65)⟩,⟨(R Z1147 u118 118),Z4773,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨Z2671,(R Z6836 u89 89),Z2671,Z2671⟩⟩,⟨⟨Z389,Z3852,(R (R Z7707 u89 89) u118 118),Z389⟩,⟨(R u75 Z1396 75),Z5110,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 Z2112 105),Z6068,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R u61 (R u49 Z2911 49) 61),(R Z6986 u89 89),(R u61 (R u49 Z2911 49) 61),(R u61 (R u49 Z2911 49) 61)⟩⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5372,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R Z6384 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u61 Z3111 61),(R Z7125 u89 89),(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨Z967,Z4478,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u97 97),Z5597,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),(R Z6684 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,Z7458,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z283,Z3670,Z7609,Z283⟩,⟨(R u32 Z1209 32),Z4857,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1978,Z5849,Z1978,Z1978⟩,⟨(R u49 Z2700 49),Z6888,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3872,Z7745,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5173,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z6132,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z2986,Z7013,Z2986,Z2986⟩⟩,⟨⟨Z739,Z4258,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5429,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2328 105),(R Z6457 u85 85),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u61 Z3163 61),Z7160,(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨Z1005,Z4554,Z1005,Z1005⟩,⟨Z1844,Z5679,Z1844,Z1844⟩,⟨(R u112 Z2481 112),(R Z6736 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,Z7493,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3759,(R Z7644 u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z4915,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z5872,Z2016,Z2016⟩,⟨(R u119 Z2817 119),Z6940,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3994,Z7806,(R u75 (R u74 Z593 74) 75)⟩,⟨Z1483,Z5256,Z1483,Z1483⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z6305 u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3031,Z7080,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4326,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5460,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z6493 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3264,(R Z7412 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z4626,Z1031,Z1031⟩,⟨Z1864,Z5722,Z1864,Z1864⟩,⟨(R u113 Z2517 113),(R Z6788 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7517 u89 89) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3568,Z7564,Z186⟩,⟨Z1105,Z4733,Z1105,Z1105⟩,⟨(R Z1920 u97 97),Z5759,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2628,(R Z6819 u85 85),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3823,(R Z7688 u89 89),Z354⟩,⟨(R Z1333 u10 10),Z5062,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),Z6042,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2865 u55 55),Z6968,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z652,Z4090,Z652,Z652⟩,⟨(R u96 Z1546 96),Z5316,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z6344,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3087,(R (R Z7107 u85 85) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z927,Z4430,Z927,Z927⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6572,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,(R (R Z7439 u89 89) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3642,Z7588,Z262⟩,⟨Z1160,Z4802,Z1160,Z1160⟩,⟨Z1955,Z5808,Z1955,Z1955⟩,⟨Z2675,Z6848,Z2675,Z2675⟩⟩,⟨⟨Z401,Z3858,(R Z7720 u89 89),Z401⟩,⟨(R Z1408 u89 89),Z5139,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z6084 u118 118),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨Z695,Z4186,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5389,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z6402 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u61 Z3115 61),Z7131,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R Z985 u67 67),Z4502,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1820,Z5614,Z1820,Z1820⟩,⟨(R u48 Z2462 48),Z6717,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,Z7465,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z293,Z3684,Z7621,Z293⟩,⟨(R u32 Z1216 32),Z4878,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨Z2743,Z6892,Z2743,Z2743⟩⟩,⟨⟨(R u75 Z545 75),Z3880,Z7766,(R u75 Z545 75)⟩,⟨(R u96 Z1451 96),Z5184,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2170 105),Z6157,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z2995,(R Z7029 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z749 u11 11),Z4274,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1631 32),Z5436,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2336,(R Z6463 u85 85),Z2336,Z2336⟩,⟨Z3184,Z7170,Z3184,Z3184⟩⟩,⟨⟨Z1017,Z4570,Z1017,Z1017⟩,⟨Z1848,Z5703,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6740,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3460,(R (R Z7501 u85 85) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z328,Z3763,(R Z7650 u85 85),Z328⟩,⟨(R u9 Z1260 9),Z4921,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u119 Z2020 119),Z5930,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2823 119),Z6946,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 Z601 75),Z4010,(R Z7834 u118 118),(R u75 Z601 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5264,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6310,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3044,Z7085,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4342,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5472,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),(R Z6499 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7417,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1038,Z4642,Z1038,Z1038⟩,⟨Z1868,Z5734,Z1868,Z1868⟩,⟨(R u113 Z2551 113),(R Z6794 u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3512,Z7523,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3522,Z7533,Z158⟩,⟨Z1051,Z4682,Z1051,Z1051⟩,⟨Z1874,Z5746,Z1874,Z1874⟩,⟨(R Z2574 u118 118),Z6800,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z336,Z3771,(R Z7658 u85 85),Z336⟩,⟨(R u9 Z1270 9),Z4927,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨(R u119 Z2832 119),Z6951,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5287,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u105 Z2227 105),Z6318,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3050,Z7092,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5479,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2388 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,(R Z7424 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3616,(R Z7572 u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z1133,Z4748,Z1133,Z1133⟩,⟨Z1927,Z5782,Z1927,Z1927⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6826 u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3831,(R Z7695 u89 89),Z377⟩,⟨(R Z1355 u89 89),Z5083,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2070 112),Z6052,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2892 u118 118),(R Z6976 u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z660,Z4134,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5339,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R Z6359 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R Z7115 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z934 u66 66),Z4450,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5537,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z6612 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3373,Z7447,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3651,Z7595,(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1184 119),Z4815,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1971 u118 118),Z5813,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2680,Z6860,Z2680,Z2680⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z3863,Z7733,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u32 Z1420 32),Z5146,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2150,Z6112,Z2150,Z2150⟩,⟨(R Z2967 u50 50),Z7001,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z705,Z4210,Z705,Z705⟩,⟨(R u96 Z1601 96),Z5414,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨(R u61 Z3121 61),Z7139,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z992,Z4526,Z992,Z992⟩,⟨Z1828,Z5646,Z1828,Z1828⟩,⟨(R u112 Z2474 112),Z6722,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,(R Z7480 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3715,(R (R Z7634 u85 85) u89 89),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z4904,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2006 119),Z5865,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2754,Z6932,Z2754,Z2754⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3885,(R Z7782 u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨(R u74 Z2181 74),Z6294,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3005,(R Z7071 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z765,Z4294,Z765,Z765⟩,⟨(R u96 Z1645 96),Z5453,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R (R Z6474 u85 85) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,Z7402,Z3211,Z3211⟩⟩,⟨⟨Z1023,Z4590,Z1023,Z1023⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R u113 Z2507 113),Z6780,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R Z7507 u85 85) u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3540,Z7540,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4702,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5750,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),Z6808,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z346,Z3794,(R Z7665 u85 85),Z346⟩,⟨Z1314,Z4957,Z1314,Z1314⟩,⟨(R u48 Z2039 48),Z5996,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2836 119),(R Z6959 u85 85),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u9 Z630 9),Z4062,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1523 32),Z5305,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z6329 u118 118),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3074,Z7097,Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4386,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨Z2401,Z6540,Z2401,Z2401⟩,⟨Z3328,(R (R Z7429 u85 85) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R Z7578 u89 89),(R u65 Z227 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4763,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1932,Z5787,Z1932,Z1932⟩,⟨Z2666,(R Z6831 u89 89),Z2666,Z2666⟩⟩,⟨⟨Z383,Z3847,(R Z7702 u89 89),Z383⟩,⟨Z1375,Z5101,Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z6059 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2902 49),(R Z6982 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z667 u73 73),Z4150,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1570,Z5365,Z1570,Z1570⟩,⟨(R u112 Z2269 112),Z6372,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 Z3107 61),(R Z7120 u89 89),(R u61 Z3107 61),(R u61 Z3107 61)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4466,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z5558,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2433 112),Z6664,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,Z7453,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z277,Z3663,Z7603,Z277⟩,⟨(R Z1195 u85 85),Z4850,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1975 u118 118),Z5834,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2688 49),Z6872,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3868,Z7739,(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),(R Z6125 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2983,Z7007,Z2983,Z2983⟩⟩,⟨⟨Z721,Z4230,Z721,Z721⟩,⟨(R u96 Z1605 96),Z5422,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u61 Z2315 61),(R (R Z6452 u85 85) u89 89),(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨(R u61 Z3127 61),(R Z7147 u118 118),(R u61 Z3127 61),(R u61 Z3127 61)⟩⟩,⟨⟨Z999,Z4542,Z999,Z999⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨(R u112 Z2478 112),Z6733,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3439,(R Z7490 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z310,Z3733,(R (R Z7640 u85 85) u89 89),Z310⟩,⟨(R u96 Z1241 96),Z4911,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2013 119),Z5869,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2759 u50 50),Z6936,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3982,Z7794,(R (R Z588 u10 10) u11 11)⟩,⟨(R u61 Z1479 61),Z5224,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨Z2206,(R Z6301 u85 85),Z2206,Z2206⟩,⟨(R Z3020 u51 51),Z7076,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z769 75),Z4310,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1649 96),Z5457,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R Z6484 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3254 119),Z7408,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1028,Z4610,Z1028,Z1028⟩,⟨Z1859,Z5716,Z1859,Z1859⟩,⟨(R u113 Z2512 113),Z6784,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7513 u89 89),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z3561,(R Z7552 u118 118),(R Z167 u2 2)⟩,⟨Z1100,Z4722,Z1100,Z1100⟩,⟨Z1912,Z5756,Z1912,Z1912⟩,⟨(R u113 Z2615 113),(R Z6813 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3813,(R (R Z7679 u85 85) u118 118),(R Z351 u67 67)⟩,⟨(R Z1328 u10 10),Z5053,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2047 48),Z6020,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨Z646,Z4078,Z646,Z646⟩,⟨(R u32 Z1533 32),Z5309,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2235 75),Z6338,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3080,(R Z7102 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z920,Z4410,Z920,Z920⟩,⟨(R (R Z1761 u66 66) u97 97),Z5501,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2405 48),Z6560,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7435 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3637,(R (R Z7583 u89 89) u118 118),(R Z244 u85 85)⟩,⟨Z1148,Z4779,Z1148,Z1148⟩,⟨Z1950,Z5801,Z1950,Z1950⟩,⟨Z2672,(R Z6837 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z391,Z3854,(R Z7709 u89 89),Z391⟩,⟨(R u75 Z1403 75),Z5114,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 Z2115 105),Z6072,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R u113 Z2921 113),(R (R Z6987 u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z680,Z4166,Z680,Z680⟩,⟨(R u32 Z1577 32),Z5373,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),Z6392,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u61 Z3112 61),(R Z7126 u89 89),(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨Z980,Z4482,Z980,Z980⟩,⟨(R (R Z1817 u67 67) u97 97),Z5599,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2437 112),Z6704,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3390,Z7459,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z287,Z3672,Z7610,Z287⟩,⟨(R u32 Z1210 32),Z4858,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1981,Z5850,Z1981,Z1981⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6889 u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3874,Z7746,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5178,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2167 105),Z6140,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z2991,Z7014,Z2991,Z2991⟩⟩,⟨⟨(R Z746 u11 11),Z4262,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1627 32),Z5430,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2330,(R Z6459 u85 85),Z2330,Z2330⟩,⟨(R u61 Z3165 61),Z7161,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z1011,Z4558,Z1011,Z1011⟩,⟨Z1845,Z5686,Z1845,Z1845⟩,⟨(R u112 Z2482 112),(R Z6737 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,Z7495,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3760,(R Z7646 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z4916,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2017 119),Z5895,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2820 119),(R Z6941 u118 118),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3998,(R Z7809 u118 118),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u61 Z1484 61),Z5257,(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨(R Z2214 u11 11),(R Z6306 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5462,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R Z6495 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7413,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1035,Z4630,Z1035,Z1035⟩,⟨Z1865,Z5723,Z1865,Z1865⟩,⟨(R u113 Z2519 113),Z6790,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7519 u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3572,(R (R Z7567 u85 85) u89 89),Z187⟩,⟨Z1108,Z4734,Z1108,Z1108⟩,⟨(R Z1922 u97 97),Z5760,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2645,(R Z6820 u85 85),Z2645,Z2645⟩⟩,⟨⟨Z356,Z3827,(R Z7689 u89 89),Z356⟩,⟨(R u74 Z1347 74),Z5068,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z6044,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,(R (R Z6971 u85 85) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5318,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6352,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3088,(R Z7108 u85 85),Z3088,Z3088⟩⟩,⟨⟨(R Z930 u66 66),Z4434,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6580,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3353,(R Z7441 u89 89),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z263,Z3644,Z7589,Z263⟩,⟨Z1162,Z4804,Z1162,Z1162⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨Z2676,Z6850,Z2676,Z2676⟩⟩,⟨⟨Z403,Z3859,(R Z7721 u89 89),Z403⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z6092,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨Z2958,Z6993,Z2958,Z2958⟩⟩,⟨⟨(R Z697 u10 10),Z4190,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1581 32),Z5392,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),(R Z6403 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u61 Z3117 61),(R Z7132 u118 118),(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨(R Z986 u67 67),Z4510,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨(R u48 Z2465 48),Z6718,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,Z7466,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3707,(R Z7624 u118 118),(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z4881,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1995,Z5860,Z1995,Z1995⟩,⟨Z2744,Z6893,Z2744,Z2744⟩⟩,⟨⟨(R u75 Z548 75),Z3881,Z7770,(R u75 Z548 75)⟩,⟨(R u96 Z1452 96),Z5185,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z6159,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z2996,Z7034,Z2996,Z2996⟩⟩,⟨⟨(R u75 Z761 75),Z4278,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1636 32),Z5438,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2339 105),(R Z6464 u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R (R Z3205 u118 118) u125 125),Z7398,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z1018,Z4574,Z1018,Z1018⟩,⟨Z1850,Z5704,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z6742,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3462,(R Z7502 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z329,Z3764,(R Z7652 u85 85),Z329⟩,⟨Z1261,Z4922,Z1261,Z1261⟩,⟨Z2021,(R Z5934 u118 118),Z2021,Z2021⟩,⟨(R u119 Z2827 119),(R Z6947 u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u74 Z606 74),Z4014,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5265,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2223,Z6312,Z2223,Z2223⟩,⟨Z3046,Z7086,Z3046,Z3046⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4346,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5473,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),(R Z6500 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7418 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1039,Z4646,Z1039,Z1039⟩,⟨Z1869,Z5739,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z6795 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3515,Z7525,Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43142 ok43142)
