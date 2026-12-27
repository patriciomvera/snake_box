import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s22644 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 7379535384781250838556) (lf 1204357) (lf 1204357)) (node (lf 11879686289) (lf 1157562554597195818) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 127556637229126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204713140467)) (node (node (lf 5301854223) (lf 8043618180232095678508) (lf 5301854223) (lf 5301854223)) (node (lf 1548349) (lf 7305676339897124077576) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 945849388021465130) (lf 67626072694811) (lf 67626072694811)) (lf 3277083)) (node (node (lf 50029859676187) (lf 9372062998708729348180) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630403) (lf 9529868302) (lf 1630403) (lf 1630403)) (lf 1056849) (lf 3277139)) (node (node (lf 1384489) (lf 141296774578190) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 6272631656766815633428) (lf 14027432139) (lf 14027432139)) (lf 17114734767) (lf 1144052856904466556))) (node (node (node (lf 581641) (lf 9150566931048665137180) (lf 581641) (lf 581641)) (node (lf 103366442524836) (lf 1157540566243360838) (lf 103366442524836) (lf 103366442524836)) (node (lf 121510330671253) (lf 16778215540) (lf 121510330671253) (lf 121510330671253)) (lf 114852675792889672658288700)) (node (node (lf 7674638256168252850316) (lf 9371864822732938641460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 909801899304763400) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 909835984165224518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)) (node (node (lf 15944730714125) (lf 1157502079175065608) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 693632415725469710) (lf 47834058006599) (lf 47834058006599)) (lf 9445732885817342951584) (lf 3211625)) (node (node (lf 1400875) (lf 11408850977) (lf 1400875) (lf 1400875)) (node (lf 12322848423588720623630) (lf 891794097865015316) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16577880275) (lf 9372026932528314974224))) (node (node (node (lf 110512261243017) (lf 7379535385880762466334) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 7231754255613330292744) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 7748515306650433257508) (lf 135804653068499) (lf 135804653068499)) (lf 1056893)) (node (node (lf 10182981059645553180693) (lf 9371927874227233570870) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 17114325179) (lf 90169349013516) (lf 17114325179) (lf 17114325179)) (lf 14832853149) (lf 3506491)) (node (node (lf 52231030431771) (lf 725157614727577612) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877768) (lf 9076563774274997141518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1621357445551554600) (lf 3211639)) (node (node (lf 103915460059301) (lf 16510099574) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 107763145932836) (lf 5436448841) (lf 5436448841)) (lf 140204444672243) (lf 7822338305145354944536))) (node (node (node (lf 112710479126669) (lf 9150566932148176764958) (lf 112710479126669) (lf 112710479126669)) (node (lf 67623924949035) (lf 7453151213295266594824) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 1044928579018047530) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 7822122132367603810436) (lf 7896161336625625464904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 8560199054298754662412) (lf 1564857) (lf 1564857)) (lf 14967070927) (lf 3211591)) (node (node (lf 1319065) (lf 725160913396727822) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9076707889463073259534) (lf 1663051) (lf 1663051)) (lf 199019792515114) (lf 3506557)) (node (node (lf 11745452175) (lf 90170758955044) (lf 11745452175) (lf 11745452175)) (node (lf 1522266157846528083) (lf 137450362978346) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 113643749955258445145505848) (lf 9297870667660967264284)))) (node (node (node (node (lf 9463472261) (lf 8043618171436002656284) (lf 9463472261) (lf 9463472261)) (node (lf 168228903354419) (lf 17247928370) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158293) (lf 115462277578826) (lf 64327135158293) (lf 64327135158293)) (lf 139105067032763)) (node (node (lf 113260302041231) (lf 9372080992216517935150) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 765686711228645384) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1125993373519216682) (lf 138003542139091) (lf 138003542139091)) (lf 3359007)) (node (node (lf 1270064576834273307) (lf 9372026973210245202010) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1459212463857270853) (lf 115458251046926) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1827033) (lf 3424597)) (node (node (lf 10920940896786848227336) (lf 17248190484) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 112713566560397) (lf 7748371182666264117268) (lf 112713566560397) (lf 112713566560397)) (lf 17047617710) (lf 6862891436130552741904))) (node (node (node (lf 4899086345) (lf 9372080982320913285148) (lf 4899086345) (lf 4899086345)) (node (lf 846777897163456660) (lf 1157562556476244038) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 972894631594852500) (lf 8560199061995336056858) (lf 972894631594852500) (lf 972894631594852500)) (lf 16980598973)) (node (node (lf 14161191059) (lf 9150539922645040398388) (lf 14161191059) (lf 14161191059)) (node (lf 4228341815) (lf 7231763265011608305676) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 9076743949046417866822) (lf 6241869901) (lf 6241869901)) (lf 3506477)) (node (node (lf 85837127663781805736280084) (lf 10805641224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113263121064130) (lf 7453223274187839537166) (lf 113263121064130) (lf 113263121064130)) (lf 1908965) (lf 3506539)) (node (node (lf 102266259734699) (lf 2105394) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448519) (lf 90170288537626) (lf 14027448519) (lf 14027448519)) (lf 68727597867061) (lf 7379400274593406222360))) (node (node (node (lf 900812294652502148) (lf 7896044219945569435678) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639145) (lf 9076428662987640897544) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 891802893958037540) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105597)) (node (node (lf 99516339626131) (lf 8043681238323460374586) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226783) (lf 111060070252556) (lf 12819226783) (lf 12819226783)) (lf 14832738461) (lf 3375425)) (node (node (lf 105014032031887) (lf 17248124940) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595147973) (lf 945833992576712718) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803273) (lf 3424633)) (node (node (lf 11611234445) (lf 1157518573057687578) (lf 11611234445) (lf 11611234445)) (node (lf 5436416017) (lf 127554355527716) (lf 5436416017) (lf 5436416017)) (lf 136905775308983) (lf 6198817663272125448220))) (node (node (node (lf 112711552835717) (lf 9372080983420424912926) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916399583387) (lf 9127215112) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 7305793452179133595690) (lf 16711885015) (lf 16711885015)) (lf 3522833)) (node (node (lf 1253401) (lf 9372026963314640552008) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 81373390077966) (lf 1548473) (lf 1548473)) (lf 14967038111) (lf 3244363)) (node (node (lf 160532187643941) (lf 738678859104550926) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486237360290627659) (lf 1044913186661007374) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16980517069) (lf 3506559)) (node (node (lf 3288719377) (lf 882798996258062378) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 14093533234) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302006923448) (lf 6641602571436743295004)))) (node (node (node (node (lf 10000375941) (lf 9371783744745506291740) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 909834887673495620) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 137452510462026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 138005018534075)) (node (node (lf 1187857) (lf 7600896326860307644468) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 7305793433487435923464) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 108859436351538) (lf 138003676356819) (lf 138003676356819)) (lf 3195173)) (node (node (lf 120407194820755) (lf 9372081032898448162936) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747322053) (lf 137448483930126) (lf 117111747322053) (lf 117111747322053)) (lf 1810641) (lf 3318163)) (node (node (lf 11342749833) (lf 88520618557460) (lf 11342749833) (lf 11342749833)) (node (lf 14832738501) (lf 7748398204264028389396) (lf 14832738501) (lf 14832738501)) (lf 1974385) (lf 8043483056850111528976))) (node (node (node (lf 40134926016521) (lf 8043555122140730982430) (lf 40134926016521) (lf 40134926016521)) (node (lf 1396180759832100919) (lf 1157552661676752978) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 48934106587207) (lf 7748398213060121411620) (lf 48934106587207) (lf 48934106587207)) (lf 14093889002893577273406)) (node (node (lf 29139004497941) (lf 9372026952319524274228) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 81373255860236) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1044946172009840714) (lf 8389369941) (lf 8389369941)) (lf 3227955)) (node (node (lf 121506572230797) (lf 891801246032773128) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 9224110705267177717774) (lf 44535120453701) (lf 44535120453701)) (lf 1876133) (lf 3457393)) (node (node (lf 1417261) (lf 13557309514) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 111061009776666) (lf 13893197967) (lf 13893197967)) (lf 1675407238955171892) (lf 8043492068447412797464))) (node (node (node (lf 42333143965709) (lf 9297996769550045495326) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 7305550239107557474312) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 9076707901557701165092) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935)) (node (node (lf 99516339658901) (lf 8043708259921224646714) (lf 99516339658901) (lf 99516339658901)) (node (lf 516145) (lf 135249326424076) (lf 516145) (lf 516145)) (lf 8523604059) (lf 3506497)) (node (node (lf 999903581619609742) (lf 88520081686540) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128106595147913) (lf 7453376396575170412558) (lf 128106595147913) (lf 128106595147913)) (lf 1117024664621449416) (lf 3187075)) (node (node (lf 1433647) (lf 1157552657918656538) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 11408916522) (lf 16174948559) (lf 16174948559)) (lf 1144050661371822262) (lf 6715326497336932417564))) (node (node (node (lf 918828892453732493) (lf 9371846801737359360040) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 138001528610987) (lf 115457848393736) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 8560181056392919564330) (lf 14564368537) (lf 14564368537)) (lf 3326229)) (node (node (lf 84628054252200188107194376) (lf 9371900864724097204300) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 7231790287708884205582) (lf 1515697) (lf 1515697)) (lf 778333) (lf 3457357)) (node (node (lf 1026915284316102788) (lf 891801246435426318) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119860459299010) (lf 9932521492) (lf 119860459299010) (lf 119860459299010)) (lf 16980418733) (lf 981891931620196380)) (node (node (lf 3288670225) (lf 1157533967294447658) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 16778215474) (lf 133604958691475) (lf 133604958691475)) (lf 69827377979483) (lf 6862972507520915324956)))) (node (node (node (node (lf 13221666949) (lf 7822347314543632957468) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 1157560357318737988) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 15570206824) (lf 121510330785989) (lf 121510330785989)) (lf 1135045111048782010)) (node (node (lf 82209907429036952849072140) (lf 9150422829054728552500) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 891787500795248648) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 1107996566926999602) (lf 138003407790235) (lf 138003407790235)) (lf 3424553)) (node (node (lf 981886983952629915) (lf 17247928353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412634141899923931268) (lf 7305604285601620901902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105561) (lf 3473761)) (node (node (lf 12416524425) (lf 1157560354097512468) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 81371645493268) (lf 1695823) (lf 1695823)) (lf 1974505) (lf 8855247882485865283600))) (node (node (node (lf 110512261111941) (lf 7822230222052832739358) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825655833) (lf 1157562558757945448) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 9224137738959569895460) (lf 119311441748167) (lf 119311441748167)) (lf 17114783935)) (node (node (lf 1243022086335823893) (lf 9371846809433940754486) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 96114251522628260181950494) (lf 8559955859918876213260) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8389369885) (lf 3391797)) (node (node (lf 8117414157133615939724) (lf 1157540562082611208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 7453250295785603809294) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3178869)) (node (node (lf 11068316686594672459788) (lf 15570575464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8191291231262545068174) (lf 135250265948186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826975031351) (lf 7822230218754297856024))) (node (node (node (lf 1207006484530069517) (lf 8043708244528061857822) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67624059232283) (lf 9076437670186895654920) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 882798990016790570) (lf 5973401625) (lf 5973401625)) (lf 3514795)) (node (node (lf 117108525670533) (lf 9298140900131284402234) (lf 117108525670533) (lf 117108525670533)) (node (lf 466993) (lf 7748371178268217606156) (lf 466993) (lf 466993)) (lf 8523604047) (lf 3227973)) (node (node (lf 270361) (lf 1157552656979132428) (lf 270361) (lf 270361)) (node (lf 8560226109437932765320) (lf 9224263827654508593166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1117024664621220008) (lf 3391869)) (node (node (lf 1450159) (lf 90170758414372) (lf 1450159) (lf 1450159)) (node (lf 14027399313) (lf 115460130095146) (lf 14027399313) (lf 14027399313)) (lf 2039929) (lf 7600770212876601507868))) (node (node (node (lf 2080514063) (lf 9150548923247225389096) (lf 2080514063) (lf 2080514063)) (node (lf 1126004373065261226) (lf 6272631650169745866760) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52232909840411) (lf 8560199070791429079082) (lf 52232909840411) (lf 52232909840411)) (lf 3473689)) (node (node (lf 972878685320454280) (lf 9372081009808703979598) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 9224038647673139658766) (lf 2105521) (lf 2105521)) (lf 761945) (lf 3457359)) (node (node (lf 12215238824) (lf 1157540562485264398) (lf 12215238824) (lf 12215238824)) (node (lf 42336231399437) (lf 127553281785876) (lf 42336231399437) (lf 42336231399437)) (lf 138554573095084) (lf 981891933633462330)) (node (node (lf 11879702697) (lf 141298653626410) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056162730178) (lf 13154287684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8523833403) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 1597573) (lf 7527109337371195686940) (lf 1597573) (lf 1597573)) (node (lf 11879653521) (lf 108862456250418) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 13288505414) (lf 1744981) (lf 1744981)) (lf 140204713140411)) (node (node (lf 113811198713999) (lf 9372026947921477763116) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 7453250292487068925960) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 9076743933653255077930) (lf 67626072629275) (lf 67626072629275)) (lf 3391773)) (node (node (lf 50031738724379) (lf 9372081013107238862932) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 107761669537806) (lf 1663171) (lf 1663171)) (lf 663585) (lf 3293523)) (node (node (lf 57727649128485) (lf 1157560353694859278) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 7231862348601457147924) (lf 114912724082829) (lf 114912724082829)) (lf 16174932143) (lf 7379382255796850196496))) (node (node (node (lf 581647) (lf 9298140883638609985564) (lf 581647) (lf 581647)) (node (lf 103366442524820) (lf 1157552660871446598) (lf 103366442524820) (lf 103366442524820)) (node (lf 990910679573217476) (lf 909811792090644506) (lf 990910679573217476) (lf 990910679573217476)) (lf 14020102025499227422780)) (node (node (lf 7674638256168252850312) (lf 7822347327737772490804) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 9076707886164538376200) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 9224281872839343685702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326251)) (node (node (lf 33537051025429) (lf 725157614459142152) (lf 33537051025429) (lf 33537051025429)) (node (lf 5839069255) (lf 6272631653468280750094) (lf 5839069255) (lf 5839069255)) (lf 1990885) (lf 3260777)) (node (node (lf 3959791659) (lf 11409825834) (lf 3959791659) (lf 3959791659)) (node (lf 12322848423588720590862) (lf 909808496374530068) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846315731) (lf 9372080975723843518480))) (node (node (node (lf 756688309946753156) (lf 7527109338470707314718) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639529) (lf 7305541231908302716936) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 882795694703280164) (lf 135804116164807) (lf 135804116164807)) (lf 1056889)) (node (node (lf 86321931657363) (lf 9372026953419035902006) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819292335) (lf 9395650572) (lf 12819292335) (lf 12819292335)) (lf 14832804045) (lf 3522875)) (node (node (lf 10551816850933027127310) (lf 1157503178955145228) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 99135754527527676485861384) (lf 9224137726864941989902) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1621361843598065704) (lf 3252619)) (node (node (lf 95119232770189) (lf 17248993398) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 108862657576996) (lf 7583965261) (lf 7583965261)) (lf 136905775538359) (lf 7822347312344609701912))) (node (node (node (lf 112711552868493) (lf 9298140884738121613342) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 84671522357256) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 93466273398826) (lf 8120901657) (lf 8120901657)) (lf 3440913)) (node (node (lf 7822230220957885309074) (lf 9150539933640156676168) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564849) (lf 9076743917160580661260) (lf 1564849) (lf 1564849)) (lf 17114587355) (lf 3424585)) (node (node (lf 1319057) (lf 1157506477624295438) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9224281842053018107918) (lf 50033081294923) (lf 50033081294923)) (lf 16980517093) (lf 3539325)) (node (node (lf 12819226767) (lf 141298250973220) (lf 12819226767) (lf 12819226767)) (node (lf 185823237144659) (lf 13153894450) (lf 185823237144659) (lf 185823237144659)) (lf 113643749955257345633878072) (lf 9371657643955939688476)))) (node (node (node (node (lf 10000343173) (lf 8855274910680699322396) (lf 10000343173) (lf 10000343173)) (node (lf 168229171789875) (lf 137449758998578) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327403610181) (lf 127556905664586) (lf 64327403610181) (lf 64327403610181)) (lf 140204578857179)) (node (node (lf 113261375783055) (lf 9371765743541136310324) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074909) (lf 9076563770976462258184) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 9224480015829785559082) (lf 121510733439131) (lf 121510733439131)) (lf 3440927)) (node (node (lf 120407194837147) (lf 9372081016405773746266) (lf 120407194837147) (lf 120407194837147)) (node (lf 178125984563269) (lf 127552879132686) (lf 178125984563269) (lf 178125984563269)) (lf 2105567) (lf 3359063)) (node (node (lf 89464347826477860678565896) (lf 725164212334313492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832738507) (lf 738671710534139924) (lf 14832738507) (lf 14832738507)) (lf 16107815086) (lf 7379400270195359711248))) (node (node (node (lf 4899151881) (lf 6862945487022662680606) (lf 4899151881) (lf 4899151881)) (node (lf 1499191) (lf 945866983227408458) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 7231889378995314442276) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 9298113875234985246772) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 7748272099076415275020) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 8560235117180634153034) (lf 8389369947) (lf 8389369947)) (lf 3522861)) (node (node (lf 85837127663781805736280076) (lf 17248092168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661167575234) (lf 7748371179367729233934) (lf 117661167575234) (lf 117661167575234)) (lf 15638241477) (lf 3285391)) (node (node (lf 11678351531) (lf 13154656324) (lf 11678351531) (lf 11678351531)) (node (lf 122609439695047) (lf 93468823470106) (lf 122609439695047) (lf 122609439695047)) (lf 66528305913909) (lf 8043483061248158040088))) (node (node (node (lf 900812294652559497) (lf 8043618172535514284062) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639129) (lf 78074452492296) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 7748542328248197529636) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105593)) (node (node (lf 117108525670547) (lf 9298059835337991585850) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325151) (lf 115458116829196) (lf 17114325151) (lf 17114325151)) (lf 16980353181) (lf 3408193)) (node (node (lf 855771900802187406) (lf 738678858970333196) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 110514274869385) (lf 78073110609934) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803241) (lf 3449251)) (node (node (lf 11611185293) (lf 88521021210650) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 11006804004) (lf 7583965201) (lf 7583965201)) (lf 140204310421687) (lf 6346391615862070296604))) (node (node (node (lf 112711552966797) (lf 9371765736944066543656) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001394393259) (lf 107761266884616) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384921) (lf 7453367404769078444074) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 10330428900450345582600) (lf 9298276015816687157320) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548465) (lf 6051198666989325418510) (lf 1548465) (lf 1548465)) (lf 17114587343) (lf 3293515)) (node (node (lf 160532187676709) (lf 1157515273717448718) (lf 160532187676709) (lf 160532187676709)) (node (lf 120410416455883) (lf 84672327663636) (lf 120410416455883) (lf 120410416455883)) (lf 16980517037) (lf 3539327)) (node (node (lf 3288703017) (lf 1157532867782803498) (lf 3288703017) (lf 3288703017)) (node (lf 133605092925651) (lf 15570108466) (lf 133605092925651) (lf 133605092925651)) (lf 1153058409375531192) (lf 6862963500321660567580)))) (node (node (node (node (lf 11074117765) (lf 8043681221830785957916) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 1157540566109143108) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 127557442535506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144052860663513306)) (node (node (lf 9346855575561) (lf 7822257255745224917044) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 7453367386077380771848) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 945866977925742642) (lf 138003407855819) (lf 138003407855819)) (lf 3260709)) (node (node (lf 120409073868947) (lf 88519813898248) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 6051225688587089690638) (lf 117111478853765) (lf 117111478853765)) (lf 2105565) (lf 3375457)) (node (node (lf 15637749925) (lf 141297176690708) (lf 15637749925) (lf 15637749925)) (node (lf 13758931085) (lf 765693308298412052) (lf 13758931085) (lf 13758931085)) (lf 1657395039200477232) (lf 6862900443329807499280))) (node (node (node (lf 40134926082057) (lf 6862972508620426952734) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577405111) (lf 115459526393938) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470535) (lf 8560054952304818077732) (lf 52232641470535) (lf 52232641470535)) (lf 17114816759)) (node (node (lf 46731190542357) (lf 9372080995515052818484) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 7231790286609372577804) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1107996566927343690) (lf 6241820701) (lf 6241820701)) (lf 3277107)) (node (node (lf 6936696433977169445004) (lf 1157533965012746248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964805) (lf 765690005334343694) (lf 48933166964805) (lf 48933166964805)) (lf 15369543845) (lf 3482023)) (node (node (lf 33538124898341) (lf 17248632906) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972615) (lf 115459056353306) (lf 14966972615) (lf 14966972615)) (lf 2023543) (lf 6641602569237720039448))) (node (node (node (lf 42334217707533) (lf 9371783745845017919518) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416524441) (lf 7748272096877392019464) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 9224281854147646013476) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 117108525703317) (lf 8043735281518988918842) (lf 117108525703317) (lf 117108525703317)) (node (lf 499769) (lf 137448349712396) (lf 499769) (lf 499769)) (lf 6376087583) (lf 3522881)) (node (node (lf 1318945) (lf 891801246301208588) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 7748524301755060109326) (lf 128106595131529) (lf 128106595131529)) (lf 1117024664621449384) (lf 3219847)) (node (node (lf 11879702699) (lf 141297579884570) (lf 11879702699) (lf 11879702699)) (node (lf 14027448465) (lf 107763548586026) (lf 14027448465) (lf 14027448465)) (lf 1117028513516011702) (lf 6862900449926877265948))) (node (node (node (lf 918828892453707908) (lf 9371864816135868874792) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 138001528610971) (lf 9127755784) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 891806192492920874) (lf 16711885001) (lf 16711885001)) (lf 3375385)) (node (node (lf 101715094446217) (lf 9372026965513663807564) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515681) (lf 7453151216593801478158) (lf 1515681) (lf 1515681)) (lf 778329) (lf 3490125)) (node (node (lf 1026919682362613892) (lf 909805195020738574) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119860593516738) (lf 108861583835156) (lf 119860593516738) (lf 119860593516738)) (lf 15369609389) (lf 878304192522305566)) (node (node (lf 7583703081) (lf 1044928582843695146) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 108864805060676) (lf 133605361377491) (lf 133605361377491)) (lf 69827377979451) (lf 8043564128240474112028)))) (node (node (node (node (lf 13221798021) (lf 8043708243428550230044) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593222676) (lf 1157562556342026308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785941) (lf 135255500439656) (lf 121510330785941) (lf 121510330785941)) (lf 1144052310303523002)) (node (node (lf 82209907429036952849072136) (lf 7822320306140008218676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 9224263824355973709832) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1126010965704917042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457321)) (node (node (lf 981886983818403986) (lf 10805583988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8412670170696942895236) (lf 7453178238191565750286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1777825) (lf 3490145)) (node (node (lf 15637749897) (lf 10805788698) (lf 15637749897) (lf 15637749897)) (node (lf 43435743043599) (lf 1125981278890770452) (lf 43435743043599) (lf 43435743043599)) (lf 1974481) (lf 9371765723749927010320))) (node (node (node (lf 92919001391241) (lf 8043591150937750011934) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 141304022384756) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 891802890870865956) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099733975230)) (node (node (lf 1243039678521868309) (lf 9150539923744552026166) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325111) (lf 666609718449569804) (lf 12819325111) (lf 12819325111)) (lf 14832853205) (lf 3359031)) (node (node (lf 8117414157133615890572) (lf 1157552656710696968) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 7748398200965493506062) (lf 57729796874309) (lf 57729796874309)) (lf 62129453998121) (lf 3277173)) (node (node (lf 97318390292645) (lf 17248878696) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 137449289236506) (lf 5436465229) (lf 5436465229)) (lf 1684415537923154006) (lf 9371765728147973521432))) (node (node (node (lf 1207006484530167821) (lf 8043735266125826129950) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 34638576050203) (lf 9224011622776840503304) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 891806189405749290) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 117110136348821) (lf 9371927876426256826426) (lf 117110136348821) (lf 117110136348821)) (node (lf 1056817) (lf 7305676342096147333132) (lf 1056817) (lf 1056817)) (lf 6375989279) (lf 3260741)) (node (node (lf 270353) (lf 88520082227212) (lf 270353) (lf 270353)) (node (lf 8560262138234951729288) (lf 7748542316153569624078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1007691) (lf 3416479)) (node (node (lf 12819226795) (lf 909817295487451172) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 127554758180906) (lf 16174948497) (lf 16174948497)) (lf 66528440393833) (lf 8043492070646436053020))) (node (node (node (lf 25840603766799) (lf 9372026945722454507560) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 7453223270889304653832) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195803) (lf 909820591002435626) (lf 67626341195803) (lf 67626341195803)) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 9150548947436481200212) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105505) (lf 84671925010446) (lf 2105505) (lf 2105505)) (lf 761937) (lf 3162451)) (node (node (lf 1425576) (lf 1044923633766301710) (lf 1425576) (lf 1425576)) (node (lf 12249052440094493458444) (lf 9933062164) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 138554572898476) (lf 927851487487967304)) (node (node (lf 11879702673) (lf 1157560355573907498) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 137452107808836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69827243499579) (lf 6863008536317934354460))))) (node (node (node (node (node (lf 1597587) (lf 7600896313666168111132) (lf 1597587) (lf 1597587)) (node (lf 16174686377) (lf 115459526115378) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 135253218738246) (lf 64327135158341) (lf 64327135158341)) (lf 139105067229403)) (node (node (lf 113811198828687) (lf 9372080991117006307372) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 7748398197666958622728) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 9224317886243199926314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473693)) (node (node (lf 50031738740763) (lf 9150666042126304673878) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 108861181181966) (lf 1728707) (lf 1728707)) (lf 106390194915959185433296928) (lf 3342675)) (node (node (lf 57728185999397) (lf 1157562552718147598) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849541) (lf 7305649324896429572116) (lf 121509793849541) (lf 121509793849541)) (lf 17114456239) (lf 7822104113566684741648))) (node (node (node (lf 1122313) (lf 9371927859933582409756) (lf 1122313) (lf 1122313)) (node (lf 101167217803412) (lf 141300532674630) (lf 101167217803412) (lf 101167217803412)) (node (lf 8117540287063797563540) (lf 84670180376602) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020102025498824769596)) (node (node (lf 7674638256168252833928) (lf 8043735278220454035508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 9224479997138087886856) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 8560235114981610897478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391789)) (node (node (lf 51129237069845) (lf 1157503178686709768) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757857351) (lf 738668407570071566) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1876163) (lf 3309929)) (node (node (lf 1342104577880981547) (lf 17248370730) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858300615) (lf 1044916485195890708) (lf 114912858300615) (lf 114912858300615)) (lf 137455464243410) (lf 5829873772398985314328))) (node (node (node (lf 900803498022609028) (lf 7600896314765679738910) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639513) (lf 7748263089678137262088) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 7453376408669798318116) (lf 135804653068487) (lf 135804653068487)) (lf 1056881)) (node (node (lf 99516071190675) (lf 9372062982216054931510) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292319) (lf 107761535320076) (lf 12819292319) (lf 12819292319)) (lf 16980353237) (lf 3211583)) (node (node (lf 10551960966121102983182) (lf 1157506477490077708) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 114912455614661) (lf 891790796242960398) (lf 114912455614661) (lf 114912455614661)) (lf 132506789388457) (lf 3277175)) (node (node (lf 11611234469) (lf 16778535034) (lf 11611234469) (lf 11611234469)) (node (lf 5436448785) (lf 111061680865316) (lf 5436448785) (lf 5436448785)) (lf 140204444672215) (lf 9372026936926361485336))) (node (node (node (lf 95118293049477) (lf 9371927861033094037534) (lf 95118293049477) (lf 95118293049477)) (node (lf 67623924883483) (lf 90169080578056) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 1107978974740758570) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 8855401035659521736776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564833) (lf 9224317869750525509644) (lf 1564833) (lf 1564833)) (lf 14967038159) (lf 3490121)) (node (node (lf 1351717) (lf 10805690382) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 945833994858676238) (lf 5302231115) (lf 5302231115)) (lf 16175112397) (lf 3359103)) (node (node (lf 1564847) (lf 1157560355171254308) (lf 1564847) (lf 1564847)) (node (lf 185823505580115) (lf 13288128562) (lf 185823505580115) (lf 185823505580115)) (lf 1153058410315186392) (lf 6862945485923151052828)))) (node (node (node (node (lf 11074084997) (lf 9150422815860589019164) (lf 11074084997) (lf 11074084997)) (node (lf 168229171806259) (lf 141304022384690) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327672045637) (lf 13556940874) (lf 64327672045637) (lf 64327672045637)) (lf 140204578857147)) (node (node (lf 927837191354318991) (lf 7379535397975390371892) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 9224137723566407106568) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 909834881834975282) (lf 138003542139035) (lf 138003542139035)) (lf 3490079)) (node (node (lf 120407060603027) (lf 9372063014101892137072) (lf 120407060603027) (lf 120407060603027)) (node (lf 178126521434181) (lf 9530408974) (lf 178126521434181) (lf 178126521434181)) (lf 1826977) (lf 3359067)) (node (node (lf 11879653541) (lf 738678859507204116) (lf 11879653541) (lf 11879653541)) (node (lf 13758980237) (lf 7305676346494193844244) (lf 13758980237) (lf 13758980237)) (lf 139654084542638) (lf 7600761199080276983824))) (node (node (node (lf 22541666230281) (lf 8043537107742221467678) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424767508531) (lf 1157540566511796298) (lf 65424767508531) (lf 65424767508531)) (node (lf 990910679573102740) (lf 7305676355290286866468) (lf 990910679573102740) (lf 990910679573102740)) (lf 2089087)) (node (node (lf 115459056894099) (lf 9371900851529957670964) (lf 115459056894099) (lf 115459056894099)) (node (lf 4228341791) (lf 8559928838321111941132) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 945866980207509578) (lf 6241869853) (lf 6241869853)) (lf 3162419)) (node (node (lf 85837127663781805736230924) (lf 765700456466169864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570228418) (lf 8560027918612425900046) (lf 117661570228418) (lf 117661570228418)) (lf 15638241445) (lf 3408241)) (node (node (lf 12483657899) (lf 13288874054) (lf 12483657899) (lf 12483657899)) (node (lf 13893198023) (lf 10335174682) (lf 13893198023) (lf 13893198023)) (lf 1675407239156768820) (lf 6641539518842936737816))) (node (node (node (lf 1155085) (lf 8855274911780210950174) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 6272532570977943535624) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068102) (lf 8560199067492894195748) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105585)) (node (node (lf 117110136283283) (lf 9371846811632964010042) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 127552744914956) (lf 516157) (lf 516157)) (lf 6376087639) (lf 3440961)) (node (node (lf 999887088878043278) (lf 1157515273583230988) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 114912455614601) (lf 7305793436785970806798) (lf 114912455614601) (lf 114912455614601)) (lf 132506789159081) (lf 3473785)) (node (node (lf 12684992653) (lf 141297579343898) (lf 12684992653) (lf 12684992653)) (node (lf 14027448525) (lf 135250937036836) (lf 14027448525) (lf 14027448525)) (lf 140204310192311) (lf 6420178592157042720796))) (node (node (node (lf 774704907479523460) (lf 8043618178033072422952) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 138001394393243) (lf 108860778528776) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 7453376411968333201450) (lf 14564368585) (lf 14564368585)) (lf 3277077)) (node (node (lf 10330573028833030774804) (lf 9372062992111659581512) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548449) (lf 6272559595874242691086) (lf 1548449) (lf 1548449)) (lf 14966972575) (lf 3375437)) (node (node (lf 99517413531813) (lf 882794047180668942) (lf 99517413531813) (lf 99517413531813)) (node (lf 981897982156300482) (lf 90169885884436) (lf 981897982156300482) (lf 981897982156300482)) (lf 16174915757) (lf 900827137522073616)) (node (node (lf 3288702993) (lf 891806195512819754) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 950322) (lf 118211795902611) (lf 118211795902611)) (lf 2056315) (lf 8043555121041219354652)))) (node (node (node (node (lf 13221601413) (lf 7822338307344378200092) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 1157552660737228868) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 14093811794) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663513274)) (node (node (lf 26939175854089) (lf 7896044232040197341236) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107381) (lf 882780301540491272) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1044946171204288562) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 837756402579759250) (lf 88520082333708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8412670172896167502018) (lf 6272586617472006963214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1810593) (lf 3408225)) (node (node (lf 11879653513) (lf 1157552657516003348) (lf 11879653513) (lf 11879653513)) (node (lf 14832738445) (lf 891794094777843732) (lf 14832738445) (lf 14832738445)) (lf 13577380161131920359472) (lf 8043492064049366286352))) (node (node (node (lf 92918464454789) (lf 8043564129339985739806) (lf 92918464454789) (lf 92918464454789)) (node (lf 16577454263) (lf 141301337981010) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003847) (lf 765702104391434276) (lf 65426781003847) (lf 65426781003847)) (lf 17114816735)) (node (node (lf 46732801155093) (lf 8043618185729653817398) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 7305577262904345001996) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1126010965705261130) (lf 8389369933) (lf 8389369933)) (lf 3309875)) (node (node (lf 8117288054694580748428) (lf 909815644542287880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259987013) (lf 7231889366900686536718) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3506545)) (node (node (lf 24741897609229) (lf 14094180434) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 127553684439066) (lf 13893165199) (lf 13893165199)) (lf 69827109511223) (lf 6862999526919656341528))) (node (node (node (lf 42334217805837) (lf 8043681222930297585694) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 8559928836122088685576) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 945846089486581796) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 117108257235077) (lf 8855419042361449857082) (lf 117108257235077) (lf 117108257235077)) (node (lf 499761) (lf 693631316213841932) (lf 499761) (lf 499761)) (lf 8523604055) (lf 3547567)) (node (node (lf 270367) (lf 945844441829752844) (lf 270367) (lf 270367)) (node (lf 8560262142083443769540) (lf 8560181040999756775438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992018976014504) (lf 3244411)) (node (node (lf 11879702699) (lf 1157562553523453978) (lf 11879702699) (lf 11879702699)) (node (lf 14027432137) (lf 108863060230186) (lf 14027432137) (lf 14027432137)) (lf 1144050661371592886) (lf 7379409283991684235292))) (node (node (node (lf 7527046286980976582788) (lf 9150539916047970631720) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 138001260044443) (lf 137448081276936) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711884953) (lf 9224263843047671382058) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 119307280490633) (lf 9372062994310682837068) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105529) (lf 7748299121773691174926) (lf 2105529) (lf 2105529)) (lf 778321) (lf 3539277)) (node (node (lf 1026919682631049348) (lf 909805198712061966) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 111060607123476) (lf 1679437) (lf 1679437)) (lf 16980222125) (lf 900827138461597726)) (node (node (lf 7583703057) (lf 1157552658992398378) (lf 7583703057) (lf 7583703057)) (node (lf 120410953375891) (lf 111063828348996) (lf 120410953375891) (lf 120410953375891)) (lf 8389615675) (lf 6862999529118679597084)))) (node (node (node (node (lf 7231862348606289805445) (lf 8043735265026314502172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915996881045) (lf 909835987185123398) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 137454523727976) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 7822338320538517733428) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 7748542312855034740744) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 7453376426261984362564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3506473)) (node (node (lf 981886983952621714) (lf 137449759055994) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412670172895966150788) (lf 7748326143371455447054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2105553) (lf 3514795)) (node (node (lf 128104447385737) (lf 17248239642) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232104534031) (lf 882786898610257940) (lf 52232104534031) (lf 52232104534031)) (lf 1974449) (lf 8043618164838932889616))) (node (node (node (lf 110511187435657) (lf 6863008537417445982238) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 76974940848136) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7305793448880598712356) (lf 135804250415303) (lf 135804250415303)) (lf 2105473)) (node (node (lf 1243039680132481045) (lf 9371900852629469298742) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325103) (lf 9076464693983683182604) (lf 12819325103) (lf 12819325103)) (lf 14832853197) (lf 3506487)) (node (node (lf 34636696870927) (lf 88519813791752) (lf 34636696870927) (lf 34636696870927)) (node (lf 57730333745221) (lf 8560054940210190172174) (lf 57730333745221) (lf 57730333745221)) (lf 66527500509225) (lf 3309941)) (node (node (lf 97318390292621) (lf 1319028) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 93469494558756) (lf 5436465225) (lf 5436465225)) (lf 1684412239320891446) (lf 8043618169236979400728))) (node (node (node (lf 112709673787525) (lf 8043744273325080887326) (lf 112709673787525) (lf 112709673787525)) (node (lf 67624193450011) (lf 81372987424776) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 909820588183666730) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 117110136283269) (lf 9372080998813587701818) (lf 117110136283269) (lf 117110136283269)) (node (lf 96718788214909369626001440) (lf 882782500563746828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523603999) (lf 3293509)) (node (node (lf 1319071) (lf 141296640360460) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 8560199055398266290190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1007659) (lf 3441021)) (node (node (lf 11745452175) (lf 945846092506480676) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 11409457194) (lf 1728595) (lf 1728595)) (lf 66528440393817) (lf 8855148809891132719132))) (node (node (node (lf 43432789811215) (lf 9372080988917983051816) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126003273486385306) (lf 765686706799460360) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 67626072694859) (lf 9076707904856236048426) (lf 67626072694859) (lf 67626072694859)) (lf 3522841)) (node (node (lf 1269787) (lf 9150666041026793046100) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 90169483231246) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 729169) (lf 3195219)) (node (node (lf 1491112) (lf 1157552657113350158) (lf 1491112) (lf 1491112)) (node (lf 12249052440094493409292) (lf 135249863294996) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 138553767592108) (lf 1080973874818842696)) (node (node (lf 16174686383) (lf 1125993376136511530) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 111063962566726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8255135803) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 13020315780) (lf 7822257242551085383708) (lf 13020315780) (lf 13020315780)) (node (lf 16174686353) (lf 141302814277682) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 137452242026566) (lf 46734814781461) (lf 46734814781461)) (lf 139105067229371)) (node (node (lf 95668115996815) (lf 8043618181331607306286) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 8560054936911655288840) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1044928579823796266) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 1270064574955225115) (lf 9372081014206750490710) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1613893) (lf 111060204470286) (lf 1613893) (lf 1613893)) (lf 1827037) (lf 3391829)) (node (node (lf 57727112224777) (lf 10805739540) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980293) (lf 7453223277486374420500) (lf 13758980293) (lf 13758980293)) (lf 17047617742) (lf 5829873768000938803216))) (node (node (node (lf 1677860873) (lf 9372026939125384740892) (lf 1677860873) (lf 1677860873)) (node (lf 103366241058964) (lf 1157560357452955718) (lf 103366241058964) (lf 103366241058964)) (node (lf 990910679573217428) (lf 1125984577425653786) (lf 990910679573217428) (lf 990910679573217428)) (lf 16980599005)) (node (node (lf 10403094675) (lf 8855392017465150701620) (lf 10403094675) (lf 10403094675)) (node (lf 9298010295745849426076) (lf 5682236762817187397644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869909) (lf 945864781184254022) (lf 6241869909) (lf 6241869909)) (lf 3457325)) (node (node (lf 33537051025421) (lf 1157506477221642248) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 7305649321597894688782) (lf 118211393167559) (lf 118211393167559)) (lf 16242213058) (lf 3342697)) (node (node (lf 102816082665643) (lf 1318962) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 1125981278891311124) (lf 14027448523) (lf 14027448523)) (lf 68727597867093) (lf 6862891440528599253016))) (node (node (node (lf 900812294115631236) (lf 7822257243650597011486) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639157) (lf 630578722407284744) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 7748524313849688014884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 117108257235091) (lf 9372080996614564446262) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 108861046964236) (lf 17114325175) (lf 17114325175)) (lf 14832803997) (lf 3350935)) (node (node (lf 10551960982613844549646) (lf 10805673996) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 119310502125765) (lf 909805195020877838) (lf 119310502125765) (lf 119310502125765)) (lf 128108474212521) (lf 3408249)) (node (node (lf 12684992683) (lf 738678859909857306) (lf 12684992683) (lf 12684992683)) (node (lf 7583965257) (lf 115459727441956) (lf 7583965257) (lf 7583965257)) (lf 140204444672183) (lf 9372080980121890029592))) (node (node (node (lf 112710479093893) (lf 9372026940224896368670) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 93467615510536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 1125993373518676010) (lf 14564384969) (lf 14564384969)) (lf 3490065)) (node (node (lf 7822230220957885309060) (lf 9150548940839411433544) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2105535) (lf 1044912087149379596) (lf 2105535) (lf 2105535)) (lf 17114587351) (lf 3539273)) (node (node (lf 160531650773029) (lf 17248141326) (lf 160531650773029) (lf 160531650773029)) (node (lf 6107537483) (lf 9224317870850037137422) (lf 6107537483) (lf 6107537483)) (lf 16175112365) (lf 3383707)) (node (node (lf 1433743) (lf 141298653085738) (lf 1433743) (lf 1433743)) (node (lf 185823505596499) (lf 13556596786) (lf 185823505596499) (lf 185823505596499)) (lf 1153058410315055288) (lf 8043537106642709839900)))) (node (node (node (node (lf 13221568645) (lf 9297996768450533867548) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1157533969039278148) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 135253487173706) (lf 64327135043605) (lf 64327135043605)) (lf 140204578660539)) (node (node (lf 113261375897743) (lf 7527109350565335220276) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 909801896485994504) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 909835981346619442) (lf 122610245066955) (lf 122610245066955)) (lf 3178789)) (node (node (lf 120409073885339) (lf 9372081028500401651824) (lf 120409073885339) (lf 120409073885339)) (node (lf 178126521466949) (lf 135249460641806) (lf 178126521466949) (lf 178126521466949)) (lf 1810649) (lf 3391835)) (node (node (lf 12416524453) (lf 1157515274120101908) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 7453250299084138692628) (lf 14027432077) (lf 14027432077)) (lf 17047339182) (lf 7822122127965194256400))) (node (node (node (lf 40133852274697) (lf 6862963501421172195358) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161715) (lf 1044946175029739594) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 7453250307880231714852) (lf 1761367) (lf 1761367)) (lf 115457138711704186634616894)) (node (node (lf 1220629) (lf 9150566944242804670516) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 639588120685297676) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 9224317903835385970762) (lf 6241820749) (lf 6241820749)) (lf 3195187)) (node (node (lf 103914386186381) (lf 1157532865501102088) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 738668411999256590) (lf 1646665) (lf 1646665)) (lf 1876165) (lf 3441009)) (node (node (lf 12483674283) (lf 17248600134) (lf 12483674283) (lf 12483674283)) (node (lf 113813078204559) (lf 108861986488346) (lf 113813078204559) (lf 113813078204559)) (lf 1675405039931916340) (lf 6862900447727854010392))) (node (node (node (lf 24740957921293) (lf 9150422816960100646942) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 7231763262812585050120) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 909817292467552292) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3318163)) (node (node (lf 86321931657349) (lf 8043699252721969889338) (lf 86321931657349) (lf 86321931657349)) (node (lf 516153) (lf 9396191244) (lf 516153) (lf 516153)) (lf 6376087631) (lf 3473729)) (node (node (lf 999903581619609754) (lf 765700456734605324) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 119310502125705) (lf 882783600075374606) (lf 119310502125705) (lf 119310502125705)) (lf 136904835670185) (lf 3506553)) (node (node (lf 6936768500368374268044) (lf 945844442769276954) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 137449960325156) (lf 14027448521) (lf 14027448521)) (lf 1144050661371822294) (lf 6641539521041959993372))) (node (node (node (lf 918820095555379332) (lf 7896107275837910876200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015911211163) (lf 111059801817096) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 7748524317148222898218) (lf 16711885013) (lf 16711885013)) (lf 3293461)) (node (node (lf 10330573028833030774792) (lf 9372081006510169096264) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105533) (lf 666610813532012558) (lf 2105533) (lf 2105533)) (lf 17114587295) (lf 3391821)) (node (node (lf 125906229502117) (lf 1157532865903755278) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263389532354) (lf 93468420816916) (lf 113263389532354) (lf 113263389532354)) (lf 16980418765) (lf 878288799225069596)) (node (node (lf 7583703085) (lf 891806193365336106) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 16509747250) (lf 120410819158163) (lf 120410819158163)) (lf 8523849851) (lf 9297933718055750565916)))) (node (node (node (node (lf 11074183301) (lf 8043699236229295472668) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 141300398456900) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 137453047332946) (lf 119311307530389) (lf 119311307530389)) (lf 1144052860663316666)) (node (node (lf 26939175837705) (lf 8043618184630142189620) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107373) (lf 7748524298456525225992) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 111058459639858) (lf 138003407855771) (lf 138003407855771)) (lf 3326245)) (node (node (lf 981871590655615122) (lf 141296773898254) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7822338331541218279556) (lf 693632411296284686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1777873) (lf 3440993)) (node (node (lf 15637815465) (lf 141297177231380) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 909808493555761172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577380161131920359472) (lf 7822230214356251344912))) (node (node (node (lf 110510650499205) (lf 6862999530218191224862) (lf 110510650499205) (lf 110510650499205)) (node (lf 135252682408119) (lf 141302814376040) (lf 135252682408119) (lf 135252682408119)) (node (lf 12618104422856315822150) (lf 9076563786369625047076) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 17114816703)) (node (node (lf 46732801187861) (lf 9371783759039157452854) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 7748299120674179547148) (lf 8523341855) (lf 8523341855)) (lf 6241755165) (lf 3326259)) (node (node (lf 8117414157133615939732) (lf 945844441561317384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 7305676343195658960910) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642313) (lf 3539313)) (node (node (lf 11068316686594672508940) (lf 17248698450) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972559) (lf 10335715354) (lf 14966972559) (lf 14966972559)) (lf 66528440148023) (lf 7379508360984463310872))) (node (node (node (lf 1207006483456327693) (lf 8043699237328807100446) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1531963) (lf 639585921662042120) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1044925281288912932) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 117110136316053) (lf 9150566947541339553850) (lf 117110136316053) (lf 117110136316053)) (node (lf 499745) (lf 6272631652368769122316) (lf 499745) (lf 499745)) (lf 6376054815) (lf 3178821)) (node (node (lf 270365) (lf 1044923633632083980) (lf 270365) (lf 270365)) (node (lf 7969930299079227113608) (lf 891790799330131982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117020815994978472) (lf 3375485)) (node (node (lf 11879702671) (lf 765702107411333156) (lf 11879702671) (lf 11879702671)) (node (lf 14027432081) (lf 111062083518506) (lf 14027432081) (lf 14027432081)) (lf 1144050111280234678) (lf 7526983236581629083676))) (node (node (node (lf 1171471) (lf 8855401018067335692328) (lf 1171471) (lf 1171471)) (node (lf 855787295844155546) (lf 7305604282303086018568) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 7748542331546732412970) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 972878685320454292) (lf 9372081008709192351820) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1450145) (lf 666610817961197582) (lf 1450145) (lf 1450145)) (lf 778273) (lf 3359055)) (node (node (lf 12282355881) (lf 945844441963970574) (lf 12282355881) (lf 12282355881)) (node (lf 51132458688581) (lf 115458653700116) (lf 51132458688581) (lf 51132458688581)) (lf 138554573095116) (lf 1144021519950659638)) (node (node (lf 11879702701) (lf 93469293838378) (lf 11879702701) (lf 11879702701)) (node (lf 133605361344659) (lf 115461874925636) (lf 133605361344659) (lf 133605361344659)) (lf 68727731871803) (lf 7822230220953321111580)))) (node (node (node (node (lf 122889) (lf 8855419025868775440412) (lf 122889) (lf 122889)) (node (lf 846777897163456660) (lf 945864784204152902) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307415701) (lf 16509747316) (lf 119311307415701) (lf 119311307415701)) (lf 68727732084829)) (node (node (lf 79724190736521) (lf 9150503893848021368884) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 8560199052099731406856) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 7748524331441874059332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522857)) (node (node (lf 1286173) (lf 725156514947497992) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8559982882616152113166) (lf 1630279) (lf 1630279)) (lf 1712289) (lf 3539297)) (node (node (lf 8560118009301034107016) (lf 11007172644) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100948774286038799349235726) (lf 7453376399873705295892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846348531) (lf 7822320286348798918672))) (node (node (node (lf 110512261177481) (lf 8043600158137004769310) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 6272523563778688778248) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 7453367401470543560740) (lf 122609976631495) (lf 122609976631495)) (lf 1056895)) (node (node (lf 1243039680132513813) (lf 9371909859828724056118) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325087) (lf 84671790792716) (lf 12819325087) (lf 12819325087)) (lf 16980353243) (lf 3359035)) (node (node (lf 52228882915343) (lf 141296371925000) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259970569) (lf 765690009763528718) (lf 57729259970569) (lf 57729259970569)) (lf 1621361844068098120) (lf 3342709)) (node (node (lf 11879686315) (lf 2105460) (lf 11879686315) (lf 11879686315)) (node (lf 5436465169) (lf 11006263332) (lf 5436465169) (lf 5436465169)) (lf 1684415537855774774) (lf 7822320290746845429784))) (node (node (node (lf 95118293082253) (lf 8855419026968287068190) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439015923739) (lf 6272559592575707807752) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 945849385739501610) (lf 8120901705) (lf 8120901705)) (lf 3260685)) (node (node (lf 6641530511650192507012) (lf 9371864833728054919240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 7748524300655548481548) (lf 1564861) (lf 1564861)) (lf 14967070935) (lf 3342661)) (node (node (lf 1319069) (lf 1125988426924900364) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443753096) (lf 909805197839646734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 614443) (lf 3473789)) (node (node (lf 1433771) (lf 1157552658589745188) (lf 1433771) (lf 1433771)) (node (lf 50033618231379) (lf 135251339690026) (lf 50033618231379) (lf 50033618231379)) (lf 66528306077753) (lf 9150296715071022415900))) (node (node (node (lf 43433863553039) (lf 7822230229749414133804) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004372998013082) (lf 7231889363602151653384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 8560235099588448108586) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 32437673631771) (lf 9372026969911710318676) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 93468018163726) (lf 1614019) (lf 1614019)) (lf 1056857) (lf 3227987)) (node (node (lf 1491118) (lf 88520216444942) (lf 1491118) (lf 1491118)) (node (lf 114912724082885) (lf 137448886583316) (lf 114912724082885) (lf 114912724082885)) (lf 17114734799) (lf 1144046259834699888)) (node (node (lf 11879686313) (lf 1125993373989027882) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 115462009143366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13946306041455445753914) (lf 9371765730346996776988))))))
set_option maxRecDepth 524288 in
private def p22644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6412182450eb21d8443587bb0ca6196439686870b2e04b41e383cb009a22e43cd80410149034603580af0c9a19242bb85790826191c32588c5118618f428185e30e8e1d243a786530caa19643ac872f0cf603443dd815901e2009434d879b01a707d41e5859681a3192432388c70c7a034c06888bd111612c4383c28d0c49140e122823f0f760344445406b87d6193432485770af2191c28982fb05de140c38387ff00d604ea383c4130c8e192c462864d11861924463863d0a320bec17a84b90526189422b875905b2090c122865310d61eec39680fb0b2e01041e388b88a07191c32588c50c92231c28c85130b4e109c45e4457852612e42f186250e8e10463ad875887d7193432485770af2104c323864b118a230c463863d0a260bec177870910d6090c0f983eb015e104422b85e30e8e1d2432986550eb21cbc2cb84fb079618943cd829300c6351222bc3eb015e191c32588c50a320bec17a846301ee1eea208c3eb015e1924323864b118a231c17a82ef0b52088c44543eb8c8e192c462870910d6090c1ee864d0c9215dc2bc8413118e18f428c82fb05ea104445e8ced19ea0fac2f185a91116115c281869b0f3600b43dd80d701f51a6e28e82fb05f21c1a281c64d0c96154c49d44578c8e193446181f30c96231412184130c7a00940c586990d36195432b872f0cf2165c28183c7079603c445c879b007a1eea1f5c63d0c92191c463864b118a104c1ee870910d6090c20888bd0eee115c45f83eb0a4d33d6323864d118607cc32588c5048619242bb8579082618f428e82fb05f21d243a686550cae1cbc34d859703160f2c012879b0e0f018c05244118b4e116c25885e308221c1c3a34ced8e121934324857706ea15e40d884130c8e192c46288c7117a28ec4ca841d146e28542d48a0994120c3a51dc64b0c9a154a51ac30914131b7c675816a916f1a5436ec7110db91a5e34b8cf5061d1c2632686490af2191c32588c5118e0bd4683888b0cff16a44df44138826191c32688c30c96231429c886b0a6a1924463877705f20bd438485791a0e222c2d48a09033e19fc293817f19da168c45b4a098c8e192c4628649118e1934461853910d60bd438485791a0e222c2d48a09082614dc45c8039032228d245bca3b116d28d6323864b118a1924463888b0b521ddc4f18211198e265a384c4130c8e1934461864b118a14dc45c853910d614d432488c70a3a146417a82ef0a5e14c41af82210072222c2d48a0913c608444cb80a91a75104e323864d1186192c4628537117214e443585350c92231c31e851d0a32144c17a82ef082614bc298842306be088445e80250082222c2d3845b09621eec146823f1232189405a876301e219f632d867c8827191c32688c30c96231429b88b90a7221ac32488c70c7a144c17d82f505de15e42bb8d07111616a41468a35060e0e4c18888bd08b612c4312875d0caa1c2420980af016e351609d87fe946b191c32588c50c92231c44585a9146a19344618537117214e443585350a3a14642898423142e0d7c45e8407007201044cb80e701ca01ac69e4d43872601ba4ccc9990bb626526a0c2ef05ea088a51dca3b13f209845044d3f8b5208844454d3d8a260bec177813b014e04e269dc6470eee001a676c64d0c920bbc17385230b4633b413c4d398156001a69bc21902d534d632686490aed1fbe2a585ea85230a4414482850fdd0a463f58291101d34ce3218457099a1412698c3010659349e1ea8d269a5f344c0964d2d8c8e1622695c29f02be032408681369a53057c14c82bb05f9349e18883569a4b11b42134d1985fe0f3c2708d1f1a3214841b5846d0639348e2cf82369a430c4426183969a3f12ec25e831c9a3b029c06f46cb8d960b7268cc3cf1a32148268dc2ff0635343668682dc9a330d1c1dc4d178cb61c7a68ac6550e91344e28286830eb61c52352c75b0d4913260af84c900d604e2383c75b0e0d1c6e32c871b0a0934461488d0f896a06e41be86a90de71c743794d0d8d921d963b387649a1714ac18d454f8a9e17aa4a6c1ff053a05b44a5c94d12960bf267ec16119fa146417e4d098b3e149a683c16d053a0882682c5290a4d340e188835e9a0318dc2c44cff857609da67ec16101f1052e0ae82bf029533de1498cf699f70c0c1b94cf98c66175a35fc7670d7d33de32084b905ba04b436589058eb61a0a3aac59505ba1cc439986ce8e071d0c3aa41c3838601b237bc7670ded193e38185b10c9e1cf2351c64d0c962412328c6510d4533d632886de99e7003c0034cf1802e001a482c53b0a7a2412677c64d0c8e161a374c7430dd133b60d3857899d7194434b4ce986ea0c3a673c52f0a4d3346326864919a13396181801507120c72671c64d0c920e242bb4ce1880a337e1f28cdd861e336e36b86fa99ab0064003467f8c9a192466a40dd81ba033606680068213048408480bf0cfe19ae3a8866a99b3082c66683e499af1c4438147018e561c0266ac1c50af1334e1a4855099a30e1c2bb4ccf87ce0834666c7030e221ad2665c0b5132d332609080be998f02a40034cc584263304661c16b0d5a1a3e3a8868e9983084c10546b38e561aca375c7110dd532fe00a80068daf1d4436b4cbd8c96191c22185ce9977048402d4cb98012001a370c7530dc11a863a186a0996f193432381df0b11) (ReplayFast.packedGroup 6 0x147417d80c505de144c0198827027634f43bf8519000e00641af85471a6904a622d8157048a02cc07887090251194e00580068ab3073c2bc431b8efe001a10dc2ef05f2073c066c64d0c9215ea019c6490c8e193448784b90cfe194c019863d0c9624343ac86550e8e22c2019c6490c9a14c42bb864d0c8e1924487864b121a0a4c33f86530eb212e431e86250b4e23fc32a88b1043600cc006877f0a32144c18880cd0859086e33f86530eb21924323864d121e0a4c25c864b121a18f410d8d0f11fd08fe299831a8437191c326821b047e22c405887c505f60bd4057851901ed08fe10d80af1a81086e019800d02ca19fc32986b90c92191c326890f0526192c486821b11620644326864b009221c42ac80d71329086e2d4823f043500ce33f86530d061924323864d121e12e40ab80c50c96243428e82fb05f202943d08d1311fe34ec2d488b119fa1c1c027888302da1eec474803301ae34b23ddc0c50c8e193428e82f905f602943d08649121e12e40ab867f0ca61a0c67e870700a21eec68988ff0a3225246814cfd8c9a191c68988ff0a3a0be417d80c5014a1e8437786830c92243c25c85190a2602bc67e842d060e0c443dd8051078a0df269dc64d0c8e19fc32987590c92243c14984b90c7a189267ec6470c9a0bec17a8519015e03ec3e280b11162147417c80c5014a1e84474803319fa05b402788829a5b191c326851d05f20bec06280a50f42146417a80fb124e00bc3e24d138c8e19343ac8649121e0a4c25c864b121a18f4687c5a70c4933f6323864d0a3a0be417d80c5014a1e84324890f052612e40ab851905ea04b449080af005e03ec3e249498a5a191c326851d05f20bec06280a50f4219fc32987590c92243c25c864b121a18f42a98949009e220c0b68655116119fe32486470c9a243c1498157018a192c486851d0a32144c17d82f90cea19fc458828d0f8a118c12280ef01da009405780b3014a23fc3d0802d005e21ec4748cfd02ca05b4441804f085a07b418383110f760f146874cfd85ea0bbc114428d8a320bec17a80f7051a26fa33fc6490c8e1934487864b0cfe2432062c6490c8e1934487864b121a031467e4a0982b212e40588706933326644cb465982b22822062c6470c9a3504324890f018a23fc2588658818b191c32680c50efe0332460c74b0ced0316323864d018a1f140098011002a1924323864d121e192c48685190a260bd417788c0918b23145124d07802228d267ec67f1161274e36682dc918310b411488ff118222c248cc52b0aa124263268d2c90cf0564078809d0d7719dc3a5866281b723fc06d88b08cb302bc323864b0c9a243406287c5048a118c0ac804d0c92243c4df80ed0b4e16a433a88ff1162194c06d86830e0e209a310c52d0aa10a3632486470c9a243c325890d0b4e16a447f80d71161031e3b386ba818b0be417a82ef05ce33f4004804d0c9a191c3bf800705f60bd428c80f7015e1924323864d121e192c486863d0a26142c17380a70152031c06280c3029e23fc458882710ce12c42d3828d12321c1c4e98687020219644848761093e17b43104cf582ae04042698d130255285e3a788f38e3a19ea462c93f066e285a018c53b00611c1e149812c8cab16a43834339918a19545078339142921c6326864710e214dc47948718c9a191c43888e8911714e444545038c9a192c2814ced8a0a333633b874b0e2d230e29488c28caf195c33240cf819e001a344c7670d11332e28c850b0152112251ac0a7000d28b600c831c941303c4384812c93cb1abc3a0c7530e8124ce1f18ccd041123d61f183230619231632a833f118922de45b830c91e714f443d48718a7221c2018c031127523c632486470c962444326890f0a3a14641af88ef0a6e00bc49d48df8c96192432389110b6e241a462c337144500ce326864b0ab2191c48687c510f623a429e80331275230e326864b0a3a14641ab8550918316a466548bf91720c2a45ec30f117322dc0b448a18336154a32dc65b0cd1222e016893a90e714b4326864b0326154a3ddc88b041e1924326857b0362191c32588f511ee23cc28e85190a261eec2d388f110e634d429185290a5e108c45085db0a6e237c1aa8cbd143228d44f248a193be282450a48738c92222c326857b02de15da3ddc88b0c9219342bd86470c9623d447987bb02da05bc43985390aa628da445c6490c9a191c32588f511ee23cc45085a90f7621ae29885768fff02ac21347bb8c9219342bd81b113c634d4294852f146e285c29b85390f370c2c3bbc8b702cd1d1e17a82ef04411c26341875b0ce91a7e32b87308d3719343258a3713c606742ac4655926624bc19a893a8a0714a42a84483860e02bc21644578cb61a7a209c51905f60bd407b43eb81520f1e008800681a301a4003406b8c8e192c4628649118e0bd4177841300d614c42948d3f146d01ae323864b118a193432485190a2615dc1f5806b08b6117c45e88b90622108a035c3eb0c9a19242bb86470c962314463863d0a32144c285806b015e03442d385a9117a222c21180d701b60e1c3dd87ff02b212e414983c70ca61a0c3ac81290c4603f424e88c10902120c51643c78c8e192c462824502b219d407640d180d602bc20986470c96231432688c30c92231c31e851d05f60be406887ff02ae12e414984570c4a)) (q (ReplayFast.packedGroup 6 0x191c324851d05f20bec01b80a30f461934325858d0b6e14ac2a8864d0c8e192428e82f905f600dc05187a30b1a16dc1ef852b0c96154c29a806500660f2c0fa89110c7a14642858909196e16540bb8731118e1ccc11d821b0e9a349c481845b0bc216cc22788de8b1b147401b85190b1a21cc1ae458d80ca191c324851d05f20bec01b80a30f46192c488803311de14dc2c6897d1276024c4ac458d87be14cc3dd43df8c8e192428e82f905f600dc05187a3021b1934325851906ae043447786210671043646185b680cf2514493809312c50196324864705f6142c173806502a221a2032c0650a3a0be417d80370146192432387810a32144c17a806700220434061800706ae02a447780f908460ce407388730e8d0436323851d0c9a142c1dc858681870e2403740678c92191c0328829009a147417c82fb006e028c3d1864b122200cc28c850b05ea03ec3e3806701860c1c06588ef06ba14ac086802d10fa01d44b1807d11f2338c1dc410d806e191c324851d05f20bec05187a300ca20a406185190066192c488804d05ea03ec3e38307019623bc1ae852b00ce193449380750aa5032e23183cb03ea056c29b802f013a0d0c33486d50dcd030e323864905f60bd428c80fb0f8e14742898357085a23bc481802f0166249a033c6490c8e147428c801500260d5c44188c511dd019632486470f02030c003806700ca222c44240c38c92191c06188ef0a3a0be417d803701461e8c06586490c8e0bec28c85130a160bd417780fb026e1f1c055810d005e109c224890b1272240c1ef8906819700cc32486470c96244447785370c9a332c05489bb00d61f142918550818700dc32486470f02147428c8357002a1a7400380c30f8e191c324851d05f20bec01b80a30f46013401981f50796192c48884630a320d5c00a8659048a219c016887d0a161a741ae852b0196332c0548ce500d617540bb83b90b191a7601b85190a3a0d5c00a89890cb31924323878105f6146428982f505de02bc07d81370f8e001c0558d250446090e48180b5116500de32486470c9624440198025006e14dc29c88ef10fa07cc020803f0f8e1e8c0ac824508c60f2c121809d0cca1ccc33c80ee80eb02bc324864705ea0bbc41480b30162240c4598311045205b403a42438c8e1924019864b122200dc29c887d0322090a27ec03307961924323864b12221f1c231824502b218f4078867b0e3a1cd42c94243809a00cc32386490c96244401b853711de14e443e803f0f4601043e380390a3a146429a835500c2090c27e87470b2f039469e80e689fb19243238781062223dc02888290196001a121c6490c8e0bd417789970452263c459821313250186324864705f6144c17a82ef015e04ec114803d905202c445940378c92191c325891110f61d6443d81f313760d4c27e86470c9200dc3d1815b004a00f438e82430e621ccc3a6867b0c96244431e806110fa01040ce87c708c603c42f180af1105090e019863d0b2d01860c0864d0c9614a42a9403d8c8e192443d89bb03e6009432589110d3a066c43e8243031100de43d89bb06a607cc01286490c8e192c48882fb0a3a0be401b80a1007e00f4026887d0f8e090c0ac846300c221c4481888b110a017c41480b30cb203c4145867b11661c743a3869d02ca062a445c6490c9a06c42bd48718c8e19243c085190a2610b4663842280c31924323864b1222118c02687810a32144c0318061000e2214414828f0cb2240c21680a90845196605984b30cb113f601286490c8e192c488803305f6147428c851305f213f427d83cb07861e8c47b80a1007e00f40318061009a21f43e388851052090c1478659016621c20f9c0330c92191c0f981f510fa00fc3d148278c92191c28c8513060e103c41348838c92191c32589110a32144c17a82ef045210b445985ab120521ee28189ba8ccf199c38e873501a521c60578827885a240a2c6c6470c9a1632412c73510231c7433347e383ea0f2c04c47bb8c961eea397c72f01a51f1632586470b9d1ae6324864705ea0b9c35c47bb8c9a15423d0c88b10f91dfe17d851905ea03dc3e347598486091443e80410f8d1ae611b86b88e0f231c2ea86868d731a1c46345b780661924323851d0a320be417a819f06ba21f4018c03111dd01ae32486470c96244428c850b05ea0b9c2258237120e01ac2db89c28d0f237c4e14683814e33c233fc159048a118c0768a170bc50c6e38e868681b7036c4128811020a1f8a06dc0db10a6040446d428d851a0c6c131826513cd0c6e500825f14190a364e489d504c22732085c2f501ee011206dc10301fe2192067c3010a4d03161a5804480670bbc062851305f6191c3268033104e04ec067800b0635033e06d80c512ba033c323864d0a3a0be417d80c5014a1e8406d851305de00cc413813902761dfc28c893f0126260414687c5005e23a433f8019072e0d5c1d783730216022233fc6470c9a03140198827063734f418d40cf8c8e193428e82f905f6031405287a101b6144c1778033104e34f409d877f127e19fc43d802d019d19fe323864d01b619fc34188e881b70bbc062851305f6191c3268033104e04ec324890f0c9624342d385a901b51a0e323864d0a3a0be417d80c5014a1e8428982ef0066209c69e813b0efe24fc01780cf819e1f1233fc6470c9a) (q (ReplayFast.packedGroup 6 0x4ec052822901f620a43d188b30f8e02c44cb89270b5600bc481831311dd00de32486470f02001c01b80650a561924323864d0c960bbc173803d0152029c665806b0f8a17542a9859f02ee09ec46e81af051900f601e86490c8e192c48882f505de265c02083de807b00dc324864705f6146417a80af007a0d4c07d87c70082240c05986591051010628c8513084e0fc41f687c50d7100f601b852b0f7500de01880770c92191c32589110066147428c82f505de00dc01e890308b626ec29b853911de21f41ae803f008200940f987a30f8e056c1e5809b048a1994399867901e202bc05a821a807b26ec01b803100ee1924323864b12221e04019851d0a32144c29b853911de21f41ae8311062600fc01281f3008223dc00387a30f8e0f0c0ad824508c6026c33486650daa1ccc38f867901e202bc21383ed07de241c48584a91a6500de01986490c8e192c488803711de14dc3c085190a26042c00d8533047e001c01e86830ffd00f601986490c8e192c48888ef0a6e00c43c082f505de0b9c01e806304f607742938d2302fd018e01e8031008f07740d7403d93a2281c324864705de0b9c03140378c92191c3c0834b006e006c00386490c8e1e0417d85190a260bd4177803d0d0602ac07b80cb0446109c12187c6807b0bd4018831f0c92191c17d85190a160bbc173803d015e053c07c88690f8e055406e8327133a26a404781dd04ee011c4d2403d8c92191c17d85190a260bd417780fb019604dc111803d0f8d018e4fa8277008f097c46e40378c92191c325891100660be417a819f10fa14e408540318c92191c325891100660be417a80370062018c023806512fa14dc29c88ef10fa0d2c0cf40658c9a192c1a48918808f018c01b86490c8e192c48882fb0a3a0be40328075008e019c3d180a306a2140a033c063122e00cc31e8535086e0354033804d0cce1f8a06ac4030062018c4b5896f1302220c32486470016004406a80d9124a250c3e38829005e00b40278777061910de031898100621924323864b12220bd417789030b560884459406580c625bc4c086490c8e1464289806512f1019e324864700c626040188883006e1e04326864b05f6146428982f50a5215441a8800701521d1c07c84230b2d018e01b82fb0a320bd4031843706a203e401b8063086e0d2401885190a260bd417780670846088426b40678c92191c3e386470c92147417c82fb006e018c21b835101461e8c28582e702a221a403d807d111223e419380670d0e24ac463802d02ee21f226bc6470c9222cc3e38031006e018c21b83510692117c05785350c96244431e89030b5619fa22fc6490c8e0bec28c851305ea0bbc11480fb110610b445987c7132e02d4481443780c600c401b86490c8e192c488803305f6142c17c82f505ce26ec29c887d033e00fc3d1815110d201ec03e888911f205dc1938706821728dc4ef86490c8e0bd41778221140e084c45940638c8e1924019864b122223bc29b887a808f26044be85db130500c603186470c92147417c82fb008e028c3d1815b006202bc01b831f0a32142c17a82e701f205443e38869005e23bc06e832711f201f44b340dd8c92191c325891108c6091448384d7137e03b433987670e1610dc2ed88731375018e02386490c8e0bec28c82f501f2018c3e340678b421f12032c423080a240a031c0330c8e192428e82f905f6011c05187a303ea00c405780e909f9011e32486470c96244401980470a72064443e4047806e011c1a889ba808f00c400b81650c92191c3258911006623bc29b869b00c60644023406380ca192432388ef0062005c3c082fb0a3a0be4050810b00ce14cc00b823f0632018c06e817480cf00cc32486470c96244429b85190a26285421180671205042e32486470062005c3c08cc680cf00cc32486470c96244429b8781080a331c51840658c9a192c310403182ca00dc32486470c9624443c0803305f6147417c82f505de00c43d180a30142003403388ef0a6e1a6c03285330632018c048c22302e9019e32486470c962444019834b06a200fc032887d0a7228da018c0370c92191c325891100660bec28c851305de00c4033813b105202441a58351085a01944818a37132e257405b8539009e22cc43e816d1109024617d8031001a024428c810a80cf009401983cb03ea056c01b831f0c92191c3258911009a027433486650daa1ccc373867900ce23bc29b845f0681019e01280370c92191c325891100661464289834b06a210b4481845b00ca28dc29c887d00821f1c12280ee80cb1924323864b12221464289842d12060bd4177823a806300dc32486470c96244428c851305ea0bbc018804d002601944778067132e032c1a4842d07bf240c11dc5ab0437088c45940cb932e1924323864b1222146428982f505de266411188b30b56240c21380758b4232f2033c6490c8e013403288ef05f60bd428c80fb0f8e024401b864b122200cc2898659105202cc481842d069201d43d040658c8e192417d82f50a3203ec3e3864b122200cc01780cb127e209c49340318c8e192417d82f50a3203ec3e381650066144c177813b00ce20a405980b1120622cc216853300ca013c028888511ee05b4188887d147600c2032c3070c92191c325891100660bd41738921019600b4477887d06222534066403787be) (ReplayFast.packedGroup 6 0x5ea38fc01f16051c7608b815f0262148238cc40907c51c5e12284128e2b0d14194471386920ca22cac00f0b291a0e34182dc8e230d24195470f88d2140a386c2ff0a56149a385c00b00911c1e10982088df308ac378c18102f91bbe2ed85ae8dcf176c10a85ae829305fc0bd81490dcb092411b46d584da1b52371c21504111b5613982fc843b08740ba46d38c02149a31ac6350b0d06360ec818d02f51b4634082088d9f061c0b346cd83ce05ea364c3b506511b1e10886b68d8b102410a89328d87101c35546b984261ade66182088d5733741f146a788fe0f9a351c5930d3b1a7c2f5469b82ae34ba073c3c901cd00ce0ac80328d3312b467a445d82ae33da121ccb7048503e622e80f881c7002c071406b8c8201aa32ac6430ca918c632587ee8a9f192c2a745e18c861782095c157025504b60ab812c8c5f18fc317415b8c7e18c204ec15b013902660ad809881e3056407840ed82b203b2075c15901d503be0ac80ee8c4b190431246238c82188a2c9c6450b251a3636a86c28d131b5435546878e3a1b92341c71d0d191a0636386b68ce31b1c338466f8e2219ba330c7110cc119fe39986f88cf71ccc37846778e661a9a336c74b0dc519a63ad870e8ccf1d6c37746658ece1c3232ec72b0e75196639586808c7b1cac336463b8e86197215cc753057118ae3a987208c431d4439c45618e521582282c71f0a0917ae38c85048bd31c5c28245e78e2a14122f2c7130a090b7636882dc8bc71b3c16e42b98d8a0ae20aac2ff197d05160aa8144828705540a1409b82b6026a0a3c155028d032e0b180ca81870054061423f803608fa030c2ff00c117560ad87e281a7191406945b785fe28b22d5c2ff1a3d165e2368d2687ab0f5469041c38026070a2cac2ff1a1502960b180a48147058c051413782be04da18cc2ff063102860b180a0826b057c09a413382be04ca09cc15f02710dbe181836e82a305740a8414f82ba053a18bc2ff062d0c7617f831c87fb0c141fe43fb860a0fea1fcc30507f10c5617f831486570c04195432986020ca21ffc30507fd1006182840081ef058407b436d86060db21b8c30306e1163632585ea8ab3192c2f445038c96179a27ec64b0bc905360ae814c89af191c31d44c98c9218aa06ec16301b9117e2608d2a88b70a8c264443783120b74366874b0d31104e16e85051a2e1b4a1f8c6c905b90f7e16e86d50da50cb618083b506590f6e2d18d0486e70f1c114435b84ae06c40d6435980462612189c02312f90bee0e481ac85eb07740bf40678c92191c033428d8c92191c24c859f0c25090e4f889f5066a27aa11dc5db0b79086e24a8372840f192432384930c2504a63958744821b192c103864b02521a8c08642078252239c29c886e83e711dc1f3413b935e270c21a89b68253193443b86a311c900c62fa85f90061043629b887882170cd418540fb80fa01fc41a40f982ae02cc12080f081cf00bc0f6804f10cd038e07980e481bb0f6c10380a281b30d6428b835a81ab0f5425e8520819b19142ca40cb87b2028205ac64904a2179a03ac15f027501ae149862280cb1a24339406381ce000407140618a5e0c62020c15b00a212dc096403d82ae0a3c027812c806f084c10c8b94806709142318505199a03b2018c6470c9200cc3e384130c8e192401987c7006200dc01e878105f6142c173800b000e029c0a781dd02f600ec0434033806200dc01280770c92191c32589110f0200cc31e8159048a118c02080f10cf619dc38e874b0e9e198c031800b000e02a403585b30bc214dc29c88ef10fa07cc01f87a30796026a020c0af00c900de32386490a3a0be417d8041014a1e8c0ad80370c96244431e851905ea03e43e3824508c623c429a80750e961d2433b85e300c223bc017892f01e202bc41340618c8e192417d82f50a3203e43e380750e9619dc28e82f9008202943d1803711e2192c4888463048a056c32680b510fa154c016852d00c203c205ac6470c92147417c82fb008202943d1803705ea146407c87c711e20d5c018803d0a8e147417c82fb014a144c0ee808b075e0e5c69a40758c8e192428e82f905f6010405287a3006e23c429a80330c7a1cba020c0370c92191c32589110f0218f417d851d0a320bd40208065015e001c05480f90f8e0564122846300d616cc05a88ef06be14d403a40b58c92191c325891108c609140ac80330c7a14dc03ac5e10e9e1c7433d80ec807b00f403280410c92191c3c082ef05ce341c03a800680cb0bd417786470c92146401b8513085a240c3258911047626fa020c0370012004c008845e807b00dc324864705f20bbc01e8041001a002c0e78883110a278c4ae81b513f1010601e80250c92191c3c082ef05ce001c69e88290082019403ac0a904ee2374146806b00cf167c30a4065806e192432385190a2610b4481806301661dfa031c6490c8e146401b8513085a240c325891105ea0bbc11d8996808300dc32486470c96244417d85190a260bd417780fd014e03dc21682230f8e240c45984b3051604a201ec6490c9a0be4177803d019a21ac0e7403d8a3a0be401b80310c92191c3c0864d0a32144c1778397007a0ebc194835f0a5221cc2ac403d8c8e192428e82f905f602943d1810d006f00dc32486470c96244417d851d0a32144c17c82f505de003c00a801b0032)))) (q (q (ReplayFast.packedGroup 6 0x1ea428d85150f6e02dc21687be8f6f0bcc1768161043e1eda49fc9470012009c494493b86261ad248fc16302c20604016804b123d24e605980b10c8d24ce00a8946925f0cfc19a893092570664480804a81070f4c041424f849e091c0be402b8cde1b7405e802b0619249e19f85db061a24342a149258026072c0ba492186a20ca235dc55304a2088a228c24508c603bc35d809a889b1144284844c92330c0418183cf077113be2778150922f12041f2491188da1194195490f87c6336c186490d8dba1c92485c3291a62119c1af490987620dba27ec46909f9063633886de806300340c882070eee06340b981e5019600c2265c4cb026d241e0be82c3048e00c2177c53302e5032e00689010086032c177490386be0caa480c24b02f906ee0d681af038206ec0ed827c8c1f064c126817c83f7160c0e281aa810707ec04180a089c7138c30784d691ff0b0c15d81ae89d713ac16384d681ab0dbc67d83291a62137c06a48fd8c4e184a47dc379061507e60d681ab02e205d447d8295057a07e413e4075898e01d247dc175049e05c2478c00d032223c247cc1e702fd23de261827e91e305c414e817291df17442eb84690b1905e60cc817891db0cd418648cb83ba232c02348eb89261c82474c1af052e06aa473c1df035523960cd817a81ab119c06a48e3849a1632470c1c704d606b246fc385068e09fa46ec1af119705ec0d582bb0492232a46dc1af119606aa15fc2bf02a1233627684ef0b1d232e0ff829704f9231e207830c918b0c9c1dc48c3933e24a445dc16302c200340c880429173058c0ae88b383ba021a458c70507c5222e66d83e4911309e408a488583be05fa441c4e9029921ee23284e504fd21e631985ce90eb0934399858d0b863412429c5c90e65153e12a854e8d4b12e420889050d4a188c0958265036d07be0f785929063139c16385cd09ad11d61c3836e80af009c02b40f788ea03da2a3c5470a4d1c2638480ec905f124c1b8482983be21c2407c5990b151d6e25e84c307fd0806039806f0402028a018c0310eb51c76018871c8e8700c43a144918062124236ac0310da9035601880d48a4300c468c42fd806234a213fc0310a4109f601882fc844f09f416f827e844b089c174822483fb07f40df81aa8f9700c40d5817b02fe06fc12482fc8a7714ec431464d8202203a325c6dd0e791926340820a8c8f22e4186415b856e056a2f7c5a30a4d16f640b885701fe233a2dcc0ab092e045a2cac7cb1062040c417427584ea06b22bcc62b0e82150c37c85bc8a77236407f88228a3b11fc1f245199a2a17a2289c4050619142e3598208888f1b5c18743598be2214a19cc38906dd0c4e36e830c85f3006418c42ef801a06440244207801a081a173c0090ecd0a3617f8ce68487167c2254207832205c20cec21902d104ee0da8d36826b07241cb410d83621ae2018ccb70062157c4d24031806226ca033c7a1041100c632586490c8e147428c81350b2a21ec65b819d06aa00c403385ed048615744fa89fb0bb623ac2f788ec80cf04d42ca887b033a04340188067051a33bc09d820707620d6209dc067006221ec28c851d026a06741aa85130a16108c22382e702762382173c03110f604d42ca819d021a019c1468cef080a0ec40118978851b146428e83550c96144c5148a23144e081c2ed8423051a2882033c031121221ec086819d0b2a04d4326864b0c8e1464289850b1052081c211844700ce288c5108a27080a176c47e890111f614ec2dc887502ee22ea033c87b033a043467783b1066a0c4a018c87b196e067409a8067048600c4677424384861574414403190f632dc17782e700ce09e428c851d026a06741aa86490c8e0be401888cd0bde232a17cc3b110f632dc0338878851b1014471406785de0b9c033828d04ed043609a887b196e193432482f905de043419c857b039e1ffc507851d0a32144c28583b100461fba19cc10d0672148c09a86490c8e15e450d861306d633ba2bcccb70aba27aa19cccb70c9a192417c82ef0aee15e41c681ce821b165409a887b033a285465b89eb141e146428e83550606192c285886f0aba286c103859f1426111c50c84350bb604344738191067116ee2ed85ba840f168c103487d885a0ff21f9cd3107e633ea43dc64d0c8e0eb42c34879930a008c51448778606149a2cac64d0c8e161c1d883ad1302008c51243e199ae1b74202830d0b2a0f82439c00b198d21c60e481aa90df14c4293486b8822179a434c275035d20a65148a1b066a28e2413c3350f351ffe1c6836e833b04d465b864d0c96192428e851905f20bbc29485510af215dc2a98357071a06740e741358a5e3342072c13502720a7c07247ef92da25bc29047e38b46125c05583fe8f8f064c3a4817d02e6091c3e2c2c3046d1eee4dd89b905f91e8e20886ca8f4308ac0be4781885e100c1fe477f892e02ac3904777832205ea3b3c3051a711d6e14e81f705f91d66194846708951d4e0f28d008ea3176c2a1474f880a16c22d6c5db0b591d3600f8a428e972aa400f8a408e93064c0bd47479a1a056a3a2c3e30b2b0cbc217832a86a70d4c2ca47438b460ffc1fe843909211cee1d487148e7300240244733849a140a398c34b06551cbe054841b07fd1cae39483fe8923122424885208e53000418e47218b4610020cbc1d9032e) (q (ReplayFast.packedGroup 6 0x57c0f681e91102221c096856d0b0214ec46780db097218941e284dd10d5088e0a080e7024e058c3ce81610f7a277c28d82f302a626ec48d858d0a6a1d5446a86310a9221b4025802d127905060b087bd048a20f411c87fb0ef2146c43a40e782c21ef43bc851b01ce08e412287fb10ea20f2073c2ed0a2a050446c84c902c21ef43bc851b01ce02bc05988d3085a109c29785ee81cf058c3ce8223110207b409381610f7a277c0a980e709fe13e4231803d107a0c6c4dd82dc81cf0bb428a814111b213240b1879d0446220402781ed02c21ef43bc89df0a3605740af851f01ce232412884fb096e12cc43385bd11a60094016831110da0d7c21185a30a8d09460b1879d02c21ef411188810e1200f20a0c1630f3a088c440804f03da05843de84b904a220f42318245028202bc3db845c8283094441e85a711a616a444b81610f7a09140a081630f3a088c440804f03da049c4ef851b05e60bb428a8229085a059418881b9119226dc354425182c61e74111888103da094446a8641024e05843de89df0a360bcc0a9858d137618c42a4886d119209044db82dc8283058c3ce8223110207b412888d5009e05843de851b05e6057c4678071028220f42c686310a92247c436414182c61e741e282231102013c0f6812702c21ef40ae884b13be146c17982ed0a2a16a42d38463048a225c4698141015e08a42168165060e34420a0c4b90c8211740a0869a8447049c0b1879d02c21ef428d82f305da04b429d84b900820b640f881f510da2354318856d107a233c2d4846300a2225c0b68229015e1ea2020c12d0a76058c3ce815d1096094446a856d119e0f1402880410cae026403d807d110e160c468404182c61e74096853b04a223542b688cf00a2049c0b087bd05e60bb43428041141202bc111889684a312e4320812702c61e740b087bd02ba212c4ef851b05e6054c0af85d5079620f42c689bb0a6a034c39a87370d3e20441ef88b5047221b43fd854f133a232406d846109ba17aa096c12702c61e740b087bd0ad615d446a88cf00a212dc1288685025a02bc14580b1112d0a2e17982ed044509460b1879d079607d434f8592824f277c16982d5051e049c14581230526220444b88d90ad6235446b81630f3a0f2c0b087bd0a360274433881108c61cd441e80cd0a6a094246bc1630f3a058401387bc8eab07d41e5875490bf057c0b187911012277c0f681f50fda15ac40f469d87961a74069481f82ba057c40f80ff10bd156628d82f30b32156245ac02d0482027409383de907b277c41e88d68a77277c0ae815f0a75218628d82f305da145405780b30162088c2138892907b05740af88608ff7277c0ae815f116a20f408087fa8c9f084c32783e293bf05740af8119133515e62ed857893ab0b9417982368da715bc36949d38b0a185a2bbc5290b3234144e886010aed1a36346876293a316642c449cd876233ea4e4c1f50b251a8e0fa83cb0d451c5e231871693870e341b8486583be05ea1acc3590bee17cc432435986b2212a4dfc4110c45265e33e865b132d20860ae8327075a210429b8a2e82b713740ad40ed90420f2c0fa841305ba049447980ec904307d441045d583ea118c12282930baa20860a0813f05ba204447988208bab0a4c25c83cb03ea118c12284130a0a04f432d85d5024200ca4ddc15d1096057c15b82b101b6267445a49b791e6204423089989367146c0ae82410a9e20b23b5c51b05e61dac4d7c62f0b66140a2e2c51b05e6171428149a982ba057c15482af107e26564ce80da8f7f09040f8802d05ba1efc4088994934b146c399499d8a36171c3994999805e0f244cbc0f1132b048404e47bf805a07c43df80f0932700941ae498f82ba057c08281030bee1f824c4c16302ba1e4c0fa884c930b05740af884f02022032326c15d02be1932411c16302ba1e4c1e583bf109a15fc42247a782ba057c0b087a702021eba410c5d5024203b212cc16302a6057c0b08809104620843c887ab103e096412e8641048a07d41e583df0e6e164a430c82101fe21823d8c0ff0972218a2f0c15d02be05843d880ff0f551466321824508c614642f046838472051e3418146930705740af85fb0be614ea428c15d02be17c4326c64d10a1092e21a871881ef066c0be80490aae092c07b4981865234c4197842f121d25f64be8b8b080e310a4bec40508122e0a4bcc1b502cd240e4b58902818305640ab830d031a03024b7c1dd02f504e6260813889d313a40a7473981421ce4051425184a216324b6c38706e125ae19583cf1a61259e2cf861a92c7040c105405780ae02ea10dc303043521ee108835b82d60d6c1054721879a168c3ad85a30e4221ec1ff495d880e0f9211fc2ff047d18f60da8cc902d618f4349495988ea13841b84953869214ac2aa494d800201ba3f4c22b199d1ece0af81610f6602cc3f449498c66161a4a2c32f066a0ca44a947ef8a2a147c286851b0fde0134004835f12460cfc05b494382c605840048044927f058c0ae80889267146c0b1851f02c2010c025800f06a91e7e0b1815d075e02223c5c337016d1e0e4f68337125902de28d816302be14540b08933128e004405b878b0f0624fc059842d0f3d24fe4a38011130d1efe46089d28f6f0b3416787a98e1204b205bc9470022261c4a38933127e004c008816102be) (ReplayFast.packedGroup 6 0x9040ae87d305e6146c2c6853502a60bb409e80ed1016191406987550e6a1cdc479845701d6062c0578165042e08a43fa40ed82c605842a4804b1251039e0b1815f0f121f9401681f1048205743e984d305e6146c2c6853502a614540b086631022196c460866d0e6a03344058549009620044898461068614140788307094e02bc2168806816b0bcc28d803d0b1a14d44ef815d02be04143e480b50b321f7205ac15d02c2057c4ef803d020a1e940b18787005a07c412080d30e6e115c0c4407b93be00f404682f30a36163429a807b0a9e02d40b1815d02be1e9c3c487d3101620040fa83cb01a600bc39a881100f2026a05ac2f30a3600f42c6853513be058c0ae815f02c204143c387a50fba1f540fa83cb01a61184017873510221a1c04d8023068102360ae815f130a04143ef407b8a360bcc0af807b0c62203203dc03d13be146c179815d02be041431887de807b277c28d82f302c6057c01e88090f2201ec0f881f50fce207c04686311079023601e807b13be057c40481630f2207d440f808d05b205843d5846301de00f403d885f0a76057c0b1879103da1fb44ef880903ea207c2b68817096a0f1416a82db02ba1f6c0a98675118210442f4862309b6039c40d4095827e33b4077408d82be058c3c881f10fce07a43f981ed0fda05843d582f305ee00940178097012a204c2a6819f0396079c4a0407b82be058c01e879102ba1f6c03c807b05da145404685ed099102360af803d02c21eac0b18791004e146c17980b5011a057c0b1803d0f2203b40b084510f5502d60af8163007a1e44076809b102205843d580b508a220f205ac07b02be00f4404815d0fb60ab43b8815301f6049c16e828505061fb43fc8571016a1704293412782be00f4404877113be0574322863f123a207c06d86010ac6149a07dc16102be00f43d58239047a1ff43fc899d01690236281883c80f701ec30b80fb011a271203dc15f02ba00f43ed81630f22049c40d812d00f616143f9412d807a057c29d80fb02ba13c440482890c821f6c15681610f56054c34187fd133a20f41228146824f057c01e853b01f612c440e815d13be12d42de84f110120a2432080ed0fb60ab40b087ab02c61e440a9807d0d061ff44ce883d048a178c32b867f01360264012802f009a204c1ea859706c20c7c1cf408d8a7605740af803d0fb6058c3c8880913be099430f80e7103601f44bf89f703c2023207dc15f007a202429d82890c8203b40ae87db055a05843d581630f22277c0a980fb0be6036c073881b00fa136c34187170ffa267441e40e78bda1434172815d02be277c29d803d101217cc06d84d70ee2146c17980e704b216342e08d0481f7057c01e8809051219040ae87db055a05843d589df0a360bcc0a986230eae1d8c3b283df047209143fe883d133a036c26e89ae81db057c01e880902ba1f6c15681610f56058c3c889df0a36054c28084fb078a0f2c1df85bd103e206c2b685690a760a4407386230ec60f7c1208239048a1f9c3fe883d0a96238a073c9df02ba057c2f980418afe036a01ec9df02ba01042f080ff01ce03b401e82cf04ba26a441e846301f614ec3d8806b0eba230407789df008203fc0ae81630f2a178407380ed007a0aac41a82a9024e20fa07dc9df0082178407f80e701da00f44d4883d08c605740af82af01b60aac41a82a9107e096c0b18795050e054c2c0881f079604b42ca857510ae014425b80fb0e6a2044379871b01320dec1ce858510b103ee0b1815d0f2a0f2c066853901f504b61e5804f036e1aa4408809d024f00b407dc177105903b60b1815d13be010407f879502be1914320881f10c615a42b5885700e2014448a40e782c605744ef804101fe1e540f481f5106a207c2c0816302ba277c02080ff0f2a07d440f815f03da16542b6885700a215ac29d861706b2257c17d89fd04be282a01ec15d13be010407f82870bc2054c0af82ed0a2a00f4279845908c6118442e883d10aa17144d980db07be1dac2f684c9130500f60ae89df008203fc2f0815f007a08e4122823d107e20f441d899d01b602d429d87b1130601ac3b087570eca039c26a885d0b922692073c16302ba277c02080ff0f2a054c38d83cb0c5e207c2d98558816b146c1768515016a259c264403d82c605744ef804101fe1e5414385e10a36054c0af851f0bc60f7c36582dd0cee19ec34f8763120a23cc4db885501ce1efc076803d08261ec425b8125096616f4078885b0ad20094188881f06be14d43aa403d93be010407f815d02c61e5414384f10b26207c01e853b0c460d642bf858101f6216201ec16302ba277c02080ff0f2a0a1c2f0815f0ad615a42ca8857009e06e401e893906f903b60a98041050e1b2c07385e30d3e195c0b1815d13be03fc3ca815f0132013c02885950b7a15b44e4881e81cf058c0ae89df008203fc3ca828702be0f141e585bd103e15a42b6853b0b2a013c352404182c21ef4111883d08c6190c0a0812702c61e740ae884b13be054c02088d503ea0f2c076813d05660ac422888870ff600b40bb886c8083057442589df02be010415b82b301b616044434041844620f4321814101ce049c0b1879d02a6057c09683df00821d8c440804f12b601c42b4853b09721892096c1610f7a088c41e84630c86039c09381630f3a057442589df02a6))) (q (ReplayFast.packedGroup 6 0x13d426787d9009e1f8414486230ebe1a7c0af816302ba1e1c2bf89c90fb9013e0ae815f13be010406d803d004a0414081807b005e11e427a84f1009e05843d2824502c61e1c3b7864302a601fc30086d30a4e1f5c2b8859500e2014c1bd81ad0dea253c12d808c80ff0bb428a84c880f70bb428a85ed0992263a017c15d02be277c02080db009e00f4012810302c204143d2846302c61e1c321815300fe0b3415587cd013a00bc3f086230ec21c6c1e585810fb900be027864313be00f40128103020a05740b0815f0f4a118c03f82cd0082036c15487d105561f3404e809b0d12096c16881630f0e054c01785eb0d3e02543eb80b50b2a15ac03d87dc816b014c0db409582ba057c2b480950fb902760ae815f0ede0bb428a84ab09521f843eb86d3099102560af816302ba1e1c03dc07b02ee1f2203fc15d02be277c027803d004a040c0b081050f4a118c0b187870c8601fc39b80950b2a0a140f6809b09f612ac25487e10fae15a42c987dc81371d8c0ae815302be1414311802f0fc102560af816302ba1e1c0a980950a0a0f141e587d70ada1f7204ac15d02be025203fc04f13be00f4012810302ba05840af81050f4a09140b187870c86054c046859500fe025625584a90fc215d43eb407f93be057c0ae803d004a04140a9804f0c86040c0b1878702c21e94122808d0b2a118c03f87e10ad61a8c3ee408d850a07b41ef407f809e277c01e8025020605740b0815f020a1e94122846302c61e1c32181530512188c1ef876103ea07b438d87dd0b2a0f142b687d68083013c4ef803d004a040c0ae816102be04143d2824508c6058c3c3864302a617ec26882af00821f8425582890c461d843b1871b07be0f141e581ed0fae1f742b6859480830094157803d09a217ec02789df020605740b0815f020a1e9412281630f0e190c0a9804109521f5c2b485750fba16540fa82850e8d01064ef803d004a040c082802f055e13442fd804f02ba05840af87a508c6190c179815305ca17943b2862f0b6616d411b87d08067009c077402f82be058c0ae8787078a0f2c3eb85690fb9009601e89df006604043d3807f13be00f401780330202057c2548803094e201c0b18789004a202c02787a700f2010203fc15f02c6009c3c4404182c6057c3c483cb03ea0914231851b0a2a026c331881111821cd407880d3015e14dc2168311100100be0b1815f007a277c01981010f12009440583cb03ea134c02787a7048a118c32181530a0a196c0138095013500960b1815f007a277c01981010f12134c02787a7048a118c321815d02a6033402087e500fe14142f5871b0cb619f433d8761004a1fac0f6809d100615a4046864d052217c420980db056616043f84025819a058c0af87890f4e091423182f305da0bdc2b5864d0caa1fd40b68229015e03c4012802f033e1534400409d82c6057c3c4851b0a3e07b4029809d06fa00940178307100215341af408d819a057c2b685690522188c326407f807a277c019810102be058c3c4804f0f4e0914321815d078a0efc40188050ada1fac2bf81ed01b60adc03f808c8083277c01e8101019a058c0af878909a6013c3d3824508c6190c0ae8153016a0f141df8803100a15a432680ed0be20102076c10102be058c3c481530f4e134c06680b5078a200c2b4864d0ada0a4401680eb8c46039e3ae88c101dd03360af84ab095219342b48802816b00b40f880950a0a196c04d408d82c6057c3c4815309f60f14401856d0ad20a4432683df0ec6188a03dc53901a500ce0ae81630f26277c0af807b131207b40f48595106615b442183c50b0200ca03dc03d02ba057c3e984ad02c61e4c02789df0f4e0914321815300f6036c03f8033078a0f2c1df8843109a21142b685690b0616543268833051e188c15a87a28067277c01e815d02be036c03f84d10fa612b402787a708c6190c0a982ed0a2a1c6c3b0806b0c9a132430d85a310c200ca03fc2ed0a2a17b4264885080f700f40ae815f0fa612b40b18793009e277c3d3824508c6190c0a9807b00fe14d42cc869d109901fe0ae815f0fa6058c3c9851b02a6147c046884d0afe208c2c088450bca141441986f70cb619f44cb807f07462664012831f06ba2102046c1530d4501ee0ae89df007a1e9c02784f508f2133c2668845109201ec2bf884d02ba057c3e981630f260914231851b0a3e20844e487350e6e26dc4cb8993108101ee0ae84f50a6a01ec0668599109901ee0ae84cf108a11ec0af87d3095a1dcc17685150e5a1044035864d09921b4c2c28576809f00f44ef851b05e6058c0ae815302be058403d8101095a040c3c987af109e013c2a7858d0c62210429a808d109a2624230864501a61cd44db871b047213444ca87fa809f00f44ef807b02020574081882b13be00f403d810302c2057408087af02c61e4c01681f1109e1dcc28d82f302be140c2c6808d016a027402780510b2a210c2ba8d050c9a17042cf8359138902d60ae81630f260bcc28d858d011a14d40b087af005a07c412085150cc62044460866d0e6a03e40668847109a152442084610686120c078408d87960f244268549108101ee01e89df0a360bcc0b1815f011a163403d80b50f4e1e2407580e707960f2440585491001039e0b1815f0f121f9401681f101ce026a075c16302be1e243f2802d03e2) (q (ReplayFast.packedGroup 6 0xee44148359004a0374216846d08f60a9206ec479072a131c262820101ba097431c823d847a09f2097c5070a1210b2087c5110a2e10b204ec2db1052017c09b852903120d641838523021e0fb4232842d0a0e14443ad84c7098a113c1dc809d0e3a04bc11386330c2504be414847b025d09760e682a681bb11e42c7858703ca159c153807104fa037411ec233029b06640be412f912220dc44b87f5111e04041b18b1a821f0b6c414805f026e14a40c483590a460ffc45280ab110620e40878893044e04bc0a688a302a2139c31b8603089e09dc455845308ce0a0414c864111361fdc1de869882a3148c2c385630c25053627284a2825f148c1ff80ab044e14a421d844109460534165863311f9043e08280959636157c58a405f826e0b6c294818900be025206cc6df061902561ac83070a4620a406c812f07de114428b850908da11c423783b908f208f412e82e701460c8404a810f0b0e15942b38070813b054404e82c90b1d0c861ac82a516022bfc1308b10854b2254448888d06422c1211ec3b908f220a41ac823d04ae02542c7858703ca15942b38277053201c439c818102d21a4c359820b068908f6294815b961a2c2c587847b0bb62262097c8290a460ff411e80010156120404a858f0b0e07942b2856704ee0a6403940d9905214a418383e909be08f4227850f08a6119c234846b113622a43dc812f05ce03641a68b54825f056432183e911460ef41fa852311060f2441c85ed09b6120404a8609115a161c455815b0aca1da444e84b50e35017e09b82db0a5206241ac83070a46017c15283ef0976114428b851b0a1211bc1dc85230ba608cc11a822b1052034c25082e708f209f405181cd025e01c41ba830f0dbe1b441a244798b3a07642c542a58a460ff44148001015608f424082270c66034c4a480db08f209342b2856719fe0a9403944a58bae238c2e7423d89c2128a02fc13705b614a40c483591052017a06cc30701b2226c19a833f14a1017e21d84df07d2128c02f814d0596122c2448226829b0e3c2cd8587129218e413c81cd0479017e21d83f509be0fa4183889300be144424584c106aa05343fb889b107203fc58f83351631017e25182cb071e166c2c38949114e027425080410f2e045402f812f099215ea251c3b90b360f4c45380410f2d04de16d85290312270c2498495105204dc113835907d2120209bc9c31052148c25183fd026e149401080070012292a251c493092a089c1ac848387de1206449847b96022bfc12f8afa85970c1c1aa827f1286226c497897a83132cbc5938aeb165a2c9419a8215061a1b7c36d86810cba082c2d882cb0bea2ca40c48b3088f316742c3445187fa1144200445d910620e222cc2c902a1115e1d4859b0b15037e0b0815f01bd0d661ac8af704222d2a228c4bb085910ae21f896504fd10a60b484138a161a4a152c523054a0bf430a43d5823e01ca1e5c11509410f26250850909be21f21d3c1df11d10d3619b8a5485b70b6c1d383c9069a2d6a1e4c97703d90e9e1d381bd078b2d7c2af8829167d0e9e57e81bd074e0e0e1098383077f1b7c033cceb0d02019a1d3c82906890e8e583839f8abe2bfa1cec1df01e10d761ae83e487070c3c1868375065e0cac194842f07061bec1f143838d1e18840b4816b0b6206040d8861d02f60df62c1857a86bb2d1c23f8b1686b3084c10c8aee85b70b6c584434d8abe20a459d42db95fa2c3416d81d4868b2d1c2af8b3283ab075458342db868a14a44e18b5508ee0f9437d868f0dae18841868b4504260b6c0b443458a52270c5858477066a0d0e445830c86831bec16ec68f0dae18840b4830d05b714f42d742d988fe097c66c42d58c661742169c6950d6a019e0b4818100cd0b4637d87050d1e0b3e340887a859b2ca4165c55f10522c8a160c96903d90ade1a6832885632cbc2028b2a84eb14941f5425d8156125c200422388ee088a0f0c4bb09860dc20eac55b0abe2bfc58882fb039209d412b8afb04ba2c0209bc3ef12e20ac4243848f092a124c13f81d5082e0e340a082fb0392078409b802e856b2bcc2af8aec856702a457442b1874e0e0c1b742af8a4a32e2156c493105e1c8467d42ab897609fa148c68f0d5a3302145c35106550a0e215850f085109962ad855f16850976109847f19b1096e32e869284b305840af806312c1094612f8cc0847b0a6c2bd42298416336435a84770dba088e6748370842f06c436341f5893e00920f8c21304c6120466c41ed875a03520f4caf5081e2d920f0c2eb052e0a64017c52506de00bc03841d583aa15740de8b5883ab2cdc0dec3ad0ffd06e61b78cfb06ea11dc66f418b880a101c57b41898926270a0b6c47702a70dd41b84147836201ca0a0c1bd03aa06aa09fc2bb046d04f60ac851881970644065412d928a255a093c0150fdd00c645d803081f70d1446f4053879a014a020c1f5008103e61c3895881e323740bf40ed919623e206dc59f19f1034e2cf8878819b077c2c7406b897201aa05ac2c509d102862988924813b0b2c277409b88e6153a04cc46910a5025616084e2811b0dd41b7407f867e0c3203dc5990aa5014e2888517079e109c18b404f895e0dea020c3cb013220944e4403d894a141c251402f87a6028c65c80a0804b05740af89df007a009408181050082036c03d802f09e2) (ReplayFast.packedGroup 6 0x82c12f8bb68867017c56743bd8836117c23c802308e210cc0118213081e14a41de834d066a0a8406c4479804609d2238c0a916de03b4159445d88ba2f62235cb77014e2eca22fc0eb17b203ac22ec02301da2c22229cacb01522ac214fcb9101da2bd2075c29f07ba03ac228c52f17c51126319861a886714bc1f58bd2853f0f74075802316022fb41d8829e885710145f6441b80462f440768b00877b0e3c5ed4275877a2f72075c53104ea03ac051427581d609d21f6c529179109d6011827503720ec457e429982421fda099c13305320a8e15181ac87d703b40118b02878b03b4589437381da2baa1a1c0ed15f909062038342839b008c0768b2c81d70dcc07580a70a520f1436e81a10a5e09040da8023039a084c35c816b04561a4c359820b072b23e423d41cd98322fe40e68b0c8483017c5668ac5069e2b3a075c52906e60f140758023036a335c36e8165044a14bc141824104221b1c115839508120f9443f84770ae60dc21cac3eb17f20e541d880c887d723e45b4424184821ae41158b79069e23e45784241973a2e9457b81cd821602361d8808c81d714a41b983c519ae1b74337805f0aba14bc14183eb04be00840e6821319821ab4347862102d605a40d983ed08120f8c05e80bf0b6210c4120812501d50fb6559834f1571073655d8ae7039a2b721f5c165044a017c1b08ab104222b3c20483e3017e0f9421984ad08ee12141b886650ade1d5c03588aa878b1ad434a83c5014e0fac0da897902d606041098bb704be1e8410643eb878a029c35a805f07d6097c6608ace87d70b4c1098ad4878b0f1434a81b502d6084c1f4c21116f50f1602f82db15610dce1b983c50dba2f741e4852f17a50f261a7852917b50f165ee821305a50dce2978372877b03b4586437386e61b740118529071e03b41cacb0d069e2c0a1c7c0ed16150dce1a080ed00462c320e6c33503990d8e19183e286bb084c1088b9286b703f4056434f880a23b21a6cbdb066a0d1618686dd05b50c4e18983408447101c16782d10dbe088c4ae4343880a2e4a09bc40f042a04da140c001071a1ffc0e482fb10e2160c140434184260baa190c21102d10bae34a86b506b50b3e67582ce85cf097c32442db84220b4a16ac6b50d2a21ea0a0c14103be0b360bf824902f50b2e101829485830644366405f8a620c7c011805e854f08cc0bf40ed917203b2150cceb0d020d6a14fc40503710a560bd819f82fe09240cf4275880a2f2a100c04500860cbc0c0879a80bf017c1c6890883ab0cdc46341cd880e0c320c5c18d061d062620284071741035e0108a728193101c0dc40a38a5e2f0202fc04d031214bc581403b8a0e143c224402f80be083c0c4824f0192080404a8529005e089400880d70886088405182df053e0a840e6823702fe05f40c082cd0316100c070803b00e20e3c1ca842a8317191c45e832f06ea0df419440d7812a083c1838523065634c41fe840112d6240c19784030836035c270827f02c625a402181810c8d0326292829503aa032413a82ed03150326000802f041e149411282751a0e03240e6807306ea0c3c45e86df0db60604340870102fa08ac104835d169100be1278525054e00bc1b942a793860e34000845f04ea073403941d5849e0754160820f0a4a089468382a683ab075417d42c98dba335c163c74506190ac667d836f09be12f424f42a796560ac45948b2316260b6459241898312017a152c02114950a7619f829c84cb09945b1855d16710a760c3864680db057c0b1806c8537093c13e4189831208042928295878e0892017c38d05d60a7c0e6802e83cb1194216418983ca06220eac295044106260c48afd161207545864189841e14a44e1847703122c9c5ab8b5316aa0d041f24189938611dc2948189161109d6127822084bb0a7414a81ac840302a411241e98a460b520c4c1890685056e22f807280bf056c02f418b83da062c1e2415b83d2056c586840f15d107a60f480a903c907a606e82b3081e2c320f2cb0d03171014584414b846a07940bf41478a46173430d8613053633fa0a0c3a703be05040bf81af057609f2097c17f0dca05ea093c19b02f903760c581e880bf149416d83eb00bd027615d809c81470b7c17582e9046e067c0be40958a46097202fc2db00be09d441482cd012a14a40938525000e002404a8529060e148c2288443040102561ac8523000202ac04a8147054a04bc113814b10720374175829900e601b4153838f014610e415ec34f06550a9e039806d0fee0e3c0b1810109222292152c0ab09060a920a3c001060e0fb4195832f061a1b7c6758911085a131c0b58395028d0a9644983f9114a041422e41278a1e145c2848126850315ec039829b099509d60de805e824f14942918007024e09fc12ec43912220ff2093c12712f5017e16d827500bd08065868b0b161e292c0c3892683130cd4585415b8022149400341379276082a097c1cd0392037667f8277013b0af40bf405f80be04dc16d852903120d6418385231052027420083f9000202ac087812f0772037412e815b04ee0ba40e68299046e01cc0be8375030222f20adc12f105214a4100842d08de056a12ec1e502fe0b1c2c742018a460e5426384c500e618642b3858b0b0e079426b40dd860e043c09783b910520374113863302a10376183810f025e))))) (q (q (q (ReplayFast.packedGroup 6 0xf54187406b80d604cc202818d0902148c002886f09a606360358133080a148c002886f178a128c10982c705ce2f5a035c06b0a46001413a886f075e028c1598343042606341f4825f19821ab4347816b036a06f4229418d803e148c002886f014613740c68257035e06b40ed81d30362071c35c822b02fa066413e89b50152261a0c6c523000a21bc051821319821ab4347816b0362239a035c06b04be04cc092c40f042a082c35a86ad0cde1b740158621199202f405f830d061e16bc0928461078213ba099c4b7181901ae03580af07ba0d6a035c523000a0ef40358bdd081e08544378bbd026614a416e8bda8267085405780fd0d5a082c12b8263015a148c5f08493105e15bc30c406b877a02bc07e84f1081e01ac1a684a10dbe0fd4056406b842a103c05780fd0a460014183833d10de0a041128133031a01ac14c8ad8831b0fd4560818d199113c61de84b7937a07b21dec3bd181a2f5c19e853117890cf610a840f059e0d0407386df0e7e19bc19d833d067e0c3c2d78cc9017a02fc25b84ef848a03bc1bd867b0cf113a600f8a7289c7007c53244dd94e202a452e44d787ce336c18542b385662c221fac30f061a0dd419783f506e1135620382c689a7267c0f644d18656026c2e943f587ea0caa265c0510fed132610c840f026f0de409b44c78abe324a261c40f199113062af8b5e84bb0974127821e87ab0dd41ea44bd86f20c3a259c4bf093912c623582da895f157c62d44ad888a0ecc698449989320dc2255c5230c66054430983b30752189c13f423d83a608f2253c21300cd128e20282c70943084c150448382c20bb40af82f30442018a240c21308f108f60ed823c85970ed40f386cd08f60b2c045447b876a079c366808b007e0ca221ec25f18d90af621e82bc88f311741694471875a07b428f88bb12150ebe1d7879f01a90b1e38286df058d11ae20382c888bb1b7466b841b861e05b41f240b5865a079c47c83b5016a023a035c1e11222109202fc06b00be2f9c2af841a88a32dc40538bac88672fa40558bac88232fa40548b7087db308c0538b9687d72f1c0558ba880d70fac035805f0a5e2f4c2af8bf487d714bc03583ea87d32f640548b6e878b02bc056410396de029c5d5406b80d6040c02f8531072b157c5e2438f8dae0d3a1b9c531189d0d3629883ec868730540548b7a820701ac02f81030686157c1a64363982602ac5da434d84220d1412f83bd181a103c66082dd0d590d1660480ab176102e60ab815901710d0e081806b00be0cc62af8274862710cc054846a84eb2dd40548c08820701ac0818211080e09d419a830d0dbe0b566758681053f05ac0d1820a84eb01ac2af83e8820714a4035805f0206092c202821305ba1ab4660855f04be0362125c55f1819040e228840504260ef416c80eb96f2029c5da40d996ea029c5d840a396da02a45e3406b81b2028c08180eb00d607320eac531186907362988bca80d70cd42078215061a1b7c36d86710d02197405f80bd0412082c37785b10ab601ac1548239018f1d5c0638230827b30540558bb6820714c42948bc901d714a405180d908f2103c1a6840f04220d04167866f0dba1cfc05f80bd03aa0c342d885af0666091407786750822156c03540a380be14c45e280a3066a036402f80eb18f6103c1a240eb866a03ac073c40f0625028e05180d900be00041a183730496103c10a82cf06821b7c33781d5061a02f419780e90a5232ac54f80ab008a0e54664802315c2027c5ae40a381b2101c08180a3066a0c3436f86db0ce21a04380865d07c6156c2188023004209d410a80bf017a08243a7806b0472039a051c0d9080e14c429480a3027a0d34619413d8a5214c409e81cc814714a429880d9080e315c0518c868527335c16940a385a20d8c051410381b2101c02f829f066a0c3436f86db0ce21a04380865d12ba14c416a8215017e0824105874f05260aa42fe810300d61a3413342d598f6028c627429f81b2017c1a18373027a092e29883c4827b085420382cf05a2028c16a86df0e7e092c4ae83e3066219bc18785af099a12a409e80bc81b303641c780d9004611c414f443396d60f2607e80ab08d50e3e054845c81b303641c78b6f014e2eac5ee83c919b6062a1c7c05f17ad0dce2948c7881b310cc1c78479069e1b6c36e87010682062c0118373014e14c406c43738a620dca1c7c0230a520e3a228c529183110ce02f853107d210cc1a786dd06822f12219c05f18190fa602f83bc878b14a462643bd8a52302a1cac52918510d0e2948cb08317101428e413783163322075c05f01da008c5af40d980460f12051c407059e036202fc0eb00be14c405140eb8a6203ac02f8bbe81d714c407580a90156017c011834316da2ea45de825f0a522f2419a8137179503ae02f80eb0a622f1a02fc05f077a0fa41ca8ac3086602ac0548bad16e2086431e840f08a110ce0758be9072b0fa41de81a101d6017c1098433015611ec0da86b702d6008c11586930d660e54660447b8426114c55f825f19821ab42978529158a2b3422fc40f05b910ce07584330a5e2fda219c3e904260ef4075805f159606d435b816b00421a54349866f0dba1acc32e8cc104be0984235840f017e02f418685b104720ccc073806a87d32fb41de80eb086606d460a80ab01520fa40b586930d66) (ReplayFast.packedGroup 6 0xa4e4d183f484c329bc2af8a6684970844033409180020242113c1c511cd024609181c505da0bcc0484173800216640b941f58a3607d2103c20718ee156c64242078aba157c65741f58a2a108c24141c18246070428a849e838f0af406a83ab074a03c40e382e90479070609182e50002048c0e082ea82db00045e582e714e503ae00080a305ce0b6205cc0eb00d600141ea8c17017203f42ad8243181102e6075816d017230220b6c0eb00d60f542ad8c1681d707d407e806b000a149c2cf80eb02da07c4121855b181907c620281f083f3092c5ee416d9842101410980670e0a1b7c0c583e5061e05b460841f580d60014293859f01d607e40fa80af014e06341038bba83eb07e40fa84b1031a081e202821308ba019c35a873d0e0a082c3a785f707c907e610380af014e03640c681f91775081e0fa84b101b206340fcc47d080a084c14983e483eb12c45bf41bb8abe2f820c7c1251959048e00081c503f103ae09183f101d606ec0c741db85ca1454176827b03e9071e13f80f10716074c0ed837104fa12fc0e3857c837703f40358342831f01ac18d80fd007a06ec0c783130739063e07e8001031d06ee2ad8c0a831f089c0128171072a0fd2075c12300d6000407583eb040e0d8a075c3f10246063c03580eb075a0ac20c7c06b01d602bc18d800109aa1a040c7855b01ee0ac41da89b1000205c4532801f15f9063e5e489b918320854371820b0456095c130817d17b6063c0dd431b938a0c6a075c0eb130e10ae053899a87eb00045ed817117790c6e0008c1d02e22f3a075c00101d605c405141238a6a0fc4183812308260fd42ad831a8827157c2ae8c1082470d842388122882301ac0008aff177a0b9c12843f5938a0e745f0407f99b601fa1f8c06b07ab001468443c588260c821decb99014e309218dc31b17ad0ebe1ce89d511090e0e031898686ef2eec0538b7e86b70ca4698832f085e135a1a6c3b50d9a0b2c114854d065108765dc80a716f907060e0821c86870014121417382e2064c17686bb02e50d0600f8b06867b007c59c431b93620e72189c2e505da0bae13d802485cf22ec0fb42b1880e2602121c3ad03da34c429382b10a1a146c12142d994ba029c531429b9736029c6134207936a05c207bc35101ed07de47887770322081c0be817303ee0b0c14d41718e92064c0b9890702e1094600f8a6684530ed40f3858a825703f41e2406b80be01ac09581330a4600145b980a7175e2f9416c8bd504be14a44378c011786300c20282130452094216cc05f00d604ac0998b7317ca029c5d78523000a21bc5e182cf980610141a08cd708ba062c5fe413397fe02a45b9412b80be01ac09582cf080e0f740578523000a0c1c5f2852910de30045e18c03044a0a0c10882dd0d5a1bec660895d04ae11dc0998bd504c2301c30c861b0da60dc444e836717f904ce02f806b02562f94291800510de2f0c10882cf080e0bac11181330dba2ff425e8ac6859f2ebc0558bfe825701ac02f812b17c90a662948c7084a3094416e86ad0df633040c5843c84a331cc16c8ca082830854624412b80d6017c0958529180104ae035805f0a460014095836110de2f0c6018211081e0cf416e8bd50d5a0942095c0af00d6017c291800517fa21bc5e18c03006e103c26482dd158e1ab40998cc104be2f52035c06b02561144035812b082210ac4c08141075a2f9a0a0c06b134e04ac208842b17da26041cc847f03161bfc37483690abe0de45e88141158504ae035829900d604ac131cbe7134e07b2095c06b04c610cc203812b17da086416e846b0df61cf44ae83e30dde16bc23e842f17de17640698bf08567007c54742998a522faa131c06b134e098c0f68be684c704ac0358bed134e1324561855f02822f42095c06b0a622efa041c01f14dd01ae0358083062604ac0c681cd880a0e0a0c6cbb7014e2dea095c06b010614c4051cb6d014e2ea2041c0a3096201ac04180b9068a04ac055816f8abe2f62095c06b010602e41a280e78abe2eaa041c12b0146103c108806b0a520d8c16e86ad1982095c0b280af044a00040738341059e04cc0d781ad065e0cfc33786dd0e7e159c19480bf017a0c3c2d7808301d214dc022879900a228f209ec01f14e104ae035813c81730eb40f68cfb133612544da40a380d602bc05184071302073410a846b0e7a1d3c1ee83070506135433880bf017a02e4340820b0b5e091437182a908c604ac291800502de157c298812282df21bc5de412b84ae12e41448641034206bc0d6816f012e099c2f985851159025e36086bf11e60c6c1f880ef0256025c02680830f2d05be0b782248247134c5e240a380d614c41f5406b80d606340518213024611fc1f082d28247028c0c6812300d6157c1f4810d83be22140d5822b0219028e0c6806b0146062c20286fb0dae0c3c1bc855f0a46098c140c5311779098e002886f10522b02051c1230a62028a0c6c06b031a04de2af8bdc824701ac2af82630a52048c5ed840f026e084405780fd015a129c36f873f061a1bbc1978bdf08860caa091c263081e04dc108806b05420d0436f873f0cde00ac18785b10b5e02f405f837708c6091407781230ab626fc33a426397ba06364de839c826f148c002886f00d607342078215026e2ef4560813380020bec0e4825704161ad433786dd017e)) (q (ReplayFast.packedGroup 6 0x5642028d0918360d0c19a87050dbe054c1f241dd80d6001468482d8838301ac0dfc0051a122f320d6c40507c60e3c37d41ab80d6015408f81ab086a02b41a2840500461aac1ba8371037e07141e481ac837f238457e88b9008f077402382710f9506ae03580ad00aa05e60028d0902f1054e23b8153061105e618d8bcc815b047c02a806b015a10140118b0d000a04e629381e70762163c3058cfa815b047c056843500d60f843558ceb00460dd41b781390426193c0b5861d03c504e61d88b0c815b02b402a806b01e6097c0ac840519821a041f040f3800a035e6848bde815b047c0fb8435011a070460c8335121e015403582fb023e100c47080fd07ba02b44de802301ae2c340ee8047035609c40df827d02f203cc12380630272116c1b841c18046035c0e08b0c83ef0154046806b02b300146848c1e823f00f40ac8bd503d600f40ac8bd5023e2f0c035834318061c1436f84050835056608f803d00d603a208fc03d023e2f540ac81eb8abe2ff20f1c1b10af9056601e83ed1805047e01e82ce8183084c1de818a80ff0fc402ac11f007a301c0358055179e00844e2800103ee29d202ac07f023e2fc41bb8211007a301c20380550862008419180c1061a191c36f81850ce233ac34080bd017e05ac105820901de0a3c15481a30ce61afc13340c184220084191830d0182191c36f867119d61a0415080bd017e05ac105820904720a3c0f582a9034627fc21b405580fe047c1bb8bf1007a301c203821107c61aac37d87050cd61a3c36b868102d60c341058021065e068c02a415788ba0b6a08fc11f02ae15745e84157823e0aec1d381df035e269c1d7412380d616642aa8181033a2fb205dc15702b202ea08fc55d0246047c208806b0ab60c4c5e2411f824610442128211023e101c15087050dbe23d2091c11f0246078c21280c907620a6a0f1c425019201ac00281df04de05fc0bd82a70a4e23fc2e588db0b1207ec4cf4123823e1094203821107c219c46758681041617f44ae86fb0dae0c3c186832f066e015208fc425007a01ac5ea811f17fa088c074411f807a01ac23e895d05a203a65e189ad024501ce11a81e302fd01561ba800104220a84190816b017a02fc0c081b100aa03a408f8073009228fa212c55d084909be15d888503be06bc0bd826f0dc9109603f81030576077c1d380a7035e261c1d7c26f0f950ac65d780a716e50236202821305420f8203fc07f011a2fc20f8c43507c502361d7807f03e2157c12f8c11084a307415886dd0046042c0468b1085631ad4106822b11f20ac2212c0231622079c1d8880e875f01fc1d78be087db101424043af83e201fc1d782b087c31b7c382841a877b0a8438241f180fe00f4603407f8aba01fc1de8bd080ff15740f8807f01fa01ac00082bb177a0b9c0108a6683e303f40f8855d05762f7203fc07f007a0ef42ae8c5a80ff0ef41f0855d007a01ac00089ed18e630b4202817105ce245c638807f15010f8601e81f10aba31ca1dec0fd057722141d381df057606ba17ac2f512de23fc37243af875e077447443af81fa011c17a82bb857609ea1a2c9bd02462f2a158c02316210a6e0118afe838f071c651855f18e9071e2ae855b18d907060cd896e807b0f7401e418f880e1c1436f895d06ce0c3a01ec18f007a0eba089c55b17e100f601e818f016a03b403589a717ce2c040e3801f14d100f60c78361038200f407e8307015a07d41ce403d807a02d4131403d80d600140c780b5053602bc0488d0906c202bc11283070506101c0c780b517e22fb45df847d07c2086434a816b114a06c401e811303590a6e03580051a120a6c1de84051302156c1d683ec82b7270c1c681cb02b60282121c3b5065a079c23d832908ce115c1af421f8abe156c5f042178abe2f420fccbbf02e62faa0c7c0b517a207e4095c55f17cd02e62cc8554816b090c05a80b901ef22140ef822b042e06aa05ac0b5178e01ac05a843d017301ac12180af017203dc05a812b02ca063c542834d003e2cea07bc00101ed02e612180b9016a04ac10880670e7e063c6418c7f190206f620786ee831f090c05a812b04220c1c0c78165015e07b40de82f70a2a0bb4179851b12aa073c10f8425036a1ecc43f418f8abe063c1a2412b82560ac20c7c25f0abe063a095c12b04850ac605a8bd907d602d412180af0562157c1a243e9871a15f217dc1c905f6270c1c683c98c1215f213ac55f1895090e21980b507d202d41e4806b000a157c1218274887b26d409140b5816a10ce05c83ae8453166411440b583f202d21adc1cd17b907e61d68cfb06de11dc1ba835a816b02d41fa81cd03f110ae2ae84118ab62f5a1facbc5072b157c5de43638abe2f7a18dc9c102450ba6533801f15fd02d605a80b900d60c1c16c8470856301ac183817308e1070603580050a4e0c1c00082e90246071405381c084c301ac174842b024502d605c80b505620984035800105ce0c6a1a1c6810ca2000412f820d041608ac107817f02ea07440d881a4863729bc1da834084c302e405a80af05d202e405a855f056205941da8410816b01ac000826105ce29bc05a83139362048a05ac0d901fa02d4175c01f074509862af83af00d6000408182e701fa02d457f801f04c1070628a851f0a1a01b40d683970382181c2be42e980d6024216cc0010f8d) (q (ReplayFast.packedGroup 6 0x3244e7402999f611dc18180070012002c28d850d05e6145407e8059093e342428188a102c60584014804b126605f41978d3104560c2c21786db0e020f9c50286b91465016618180070012002c29382f305ca168411b812702fa00a60c0879b02ce04b434a866100b604844c3401d80fa04d40e281b1003a11dc1b580d10ae615b40b1815d0052022449183070a3e016448581b880b30c0c1ba8d0500b20ca40dcc02312610166183851b0a3e0cbc1ab830b1a621b6c1f9842f0e020f9c49b402986060c1c1ba851b0a3e06e449f805900521a5436781670302072c2aa8d0506ae007c1f989768397007c4bd41b982c6057400f808912d1016606481b9080600a434a816b041e007c12c40298cc21b74185801f005201644a040d1826a0c0c068413580fa0c1c28f85150269007618180d100fa07142b9815d02be045c012830705da0b94023801d04f621dc2d181f480fb0c1c0ae815f05da147c28a82e500d20e5c03e836b004a072c08b8276839700f40e580ab1369072e01282ed05ca09da03ec07d02c6057404481bf92ca033e00f892880fb01a417b82ed1176073a034c1cb00d201041ba838d0ae615b40df4041860e06c41ba851f0a2a0d841cb81cb039215cc2b6806903ba033c026816302ba075c0e0804103ce021a020c51f060e146c1ab83610a1a058c0ae83b903ee1dd43b6877d0ef601f402041f78abe1e0a0ebc0cf03ae149a0f8c55f1345075e1b081e3007a075c0e08a1f004224da0f1c50d02ba057c176851505ca078c0f885a304f20f2a0f8c50d02ba057c28a849d0936184408a41e38a3614340ae82ed0a3e0b94012871d04ed033e18080cf000e00f40eb80b51409075e17682e503ad07762af89d6837f06c44ed81c113b60bb417281bf0602033c003803d1456075e05583f704ee00920dfc935060e146c28f8357143a0cdc3cd8181030e06fa0e0c16302c208020dfc555145d06be20f842104fd06b632586ee835711cc399418f88de0ff20c6c203014905e623284c504fd05ce2f38669090905c60ca81d702f5056e0ce825b0b5d05664b183e482af07f42c4413980360bba095c2a30229048e3ac844c82070ecc31a40eb830210a2074cd1b0632119447b40d987120c62017c04d005d035e18185ee81970bc406540558a5a0152062c3050bdd01ee294807a817f003c06240bd8c6612b44b384b30c2902ee14b8276815f14a4490828b06a2066c272855708d2112a051cc4f0abe30d204bc3010ca502461bc844680ff019c1634055800605c2023c303000d00f6023807f08a2101c01e8be500aa01ac002809117d60cd418686db0e0234240f88bee8123011c03f8451080e02bc01e8be500aa01ac29a83f117de10d41f186fb0d1e1b5c186832f024607e203fc0bd00d602fc05180af080e025c0c7824b00fe05b45e4855f01222f6a03fc0a3017a01fc04b818f049601ac20380af179a02442af80ba812f028c20380bf00fe02f404b8c0b02da303a05fc0a3080e02bc29a807f017a025c03580bf031e1a04125817317961b8c11588850abe0a4a05fc0af181e10d41f18705049605cc5e240a380fe02f404b804701b2087421a818d080a0f8c2af87050206098425080a2817b025c01e806b17fa02f4074855f17a902f601e80470562025c5fe80ad8496063a04bc03d008e025c5f28451080e01541f88bef086a1aac1ba84991759025e04b80ad080e0154023806b019202f403f82d9017e10d40b686c306ea008c24c83b1163d02fe05680bd00fe01ac04b80c9076203cc01880230042296205ec0ad080e015422e873d012e02bc01e806b07aa30140b98c030dce300205dc06b17be05b41494097815a101c02a806b000a342406b8097179a10d40b683e317921bec36b8621179608542d7830d0bb20cbc2cc8550812f025c056840704220b541f04097800a01ac02a8d09015a101c05780470bda0f7418380eb02562ef45e6843507c61bec382866b0c421a0412e80bb17960a0c10a86c50e9e16bc06486c3017e02f4105822b045a08bc32084b50bba0a1c0bf809704cd04ae056811f880e055a075c0ad007a2f0c1118bd481af02b4203803d178608441f0822319d61a0414f8bd4815b011c01e806b056202b401080ea815b011c1f6818c808f035c02380ad025503ce000815a81af035c02a80ad00d6001401181391601011e05680d717a20154056802311c2269c0238b0081af00f40568be4818308540de40ad823e030407980d7015a008c2af8aff0d9a064c0f140ad81ae03042d980ad02b2047a06bc11f018210d406b86a70e0a03cc2af8bbd094e2f7206bc11f018210d405680d681e7089c079415980d60b64605816d080a3032079c11f018210d405680f308fe077c0d7817f04ae1fa2079c43501af2f146068405094e22c2060c0ad00aa01ac06b806b00aa03040b2817881af0014079855f01ad0306056805500d603042af80f3800a06aa060c05500d603cc056805500d600140df8159018206ae6848c0e82db0cd40a9c435121d02b60e0811f02a610d40d580ad03ba078c0fb81ad00d600840b641f780d6306420283e306861c120f1c43517ba06b45ed41dd8382054c2d9806b05b1070608f8153035602b45de825f179610d420283e30e0a1a04106822b11f2008c57e4153835602b408f805500d600140e081dd01e6) (ReplayFast.packedGroup 6 0x66401640938b3e112203ec4e506320f340014079860a0f6a03bc02114f101c6591806f803e29e2001c00301d101b600181ae80d3000c0bc405580060152032c0030739018e001823c80b7000c255405980060ab202bc00301f5014600180d4809b000c078404b80061d0a022c0030921010600186d48073000c2904033800609fa016c00304f900ae0018d3109c225ac1fe80950555009e00181ec804b003c023401d8c6607a40bb8588802f16842934011860a149a001c9bd0006259445c807d000625941d8893e8007016c00182f305da0882001c0250082009c4b28011128e000c0b280170056007404988c28057146c0af851502c204d4031401d8a3614544c3842d00b1005e28d8515002e00344c3842d1252024c02c4003804a007400183750a3614540b0815f133e00ac0318423004e25941b883ef005900ae0088947003a0104012851b02be14544c3842d0432132c02c4011804a00741ba80411356058c0af801100e2261c01981070362267c4948219005634da001c3751356058c0af89b106f2251c038803901420724001401d804e2594012851b02be14540b0801d00c6108c054802d81be002c067401d808200944d5851b0a2a05844c3842d00b20194187801d0dbe33ac022894700da00cc004899f125208640ce802d0f7101164c380410a361454012842d00b2009c4b2815d012601e409688c2804f0104012851b0a3e1454013804d008a261c216804b00ca0e5c02880b300ad01960af8161113a205405887c080af012c01289ab008226d401e8cdf08ee0402028c02513560104013804b061e1b7c33886d90c7601144c3899b1992048410c80571185012e0128041004e01144c3851b0a2a10b402c815f00a201dc3fb40458a36057c28a816100c6108c05480df001624a4010804b1359010601289ab02be0584201840f0705009e01289ab02c6057c4a380270f3e26b4020806f003a01b2020c9471356002406e89288067058c0af8013038601a2013c8b900f900960b1815f004a251c00a8d42804b026c4b28027080600cc4da8045130e02dc032802508ee0fbc05f899b0082042205fc15d02be0452032c045130e026c4b2803300ca26d2059c0ab092a0402013c02712ca026e0b181610135009e0138033136a01144c3815d02be05844d3821500ca02fc05987ad01861ed205fc15f0fea010645c89a71346010412f899a80cb269c10a825704161ab4347816302ba02fc00d8015133e251c09d88b31345009e01989b5008a261c0b0805900ca259405b87b9019202fc013800f125103260ae883902be1fdc44980c381fe266c0558114817f0bb41728767117209da05bc045130e01de10a89a680cb01144c3807702c2058c03280bf019d01de0b1815f0186251c0b08163008a261c02c809300ed00ce0b181610066026e00f8077925202fc01189ac80cb26b403b850d02be147c0b089b107720e6c3e188190162228a02cc16302be05843cb878f01621e12019c9a70a2a011428d83dd084e261c20482f302c605740b0821510721e5c3dc80c900b2267c01988a902b6163401683531251016602289870812145428d83dd084e058410a87b90192058c3cb815d107204e411f809b115200ce2318245042a102401987050d021b8c1058027055203bc03281428067118c12283e307ca13340a2868b118200ca022c15f05da0b940b0801900c63474201841d133626d44d380b702ca14cc0ba81b100b20f9423b847f004a26c413b8371117201144b2405982c6057437f86a100b2259445c80871346074412f81a4808b058c0b08311003e011205bc019134e05840af8063083a26d468e899b0806267c10980b702d205740af86950d26335c35983e502b2082c08287ce816f267c17f82f302c60b940b08181008624a40c389b90a5605f405b82368023146c0af851502c2018c0088135884602a406f412d843220e2092c2130851041e0b1815f001201ba080c15d02be045a06ec51b0a3e0c7c06e406982c6057c036806900dd03761ab878a81a308441e24061870e018205bcd09016d03260ae815f0fee20e408080ff19b102de28681da8113167c4374081860221ba03ec1f11361016e0b28059803e230a022c0451251012e0b1815d076a0222020c15d02be0bb417280ab0b72222201cc16302be2532001c04105ee0bb40e7816302be01bc00182f705da073c0f18d0505ee0bb40e780090072013428d851f06be02dc0258059067e157c49a405985e60bdc17682e50f7500ae0158694809727cc19f892c8083007417b82ed039e0e4c01cca110abe27a200ec37500fa071400e81b10072058c0ae88b3037d00e600081c1133d00a669b840f0d2d007603e81c5003a04d41818007001600a44c6816302ba22cc4b4800905ca0bb417b82f3129601040d88375007211dc1b5804b138e086c06489dc8097058c0af812100b6197c32c810700f202043c64039931a27640ae815f004a045c12b89c7024a2782014c07d003a04d41818007001215b42b9800b02ba06c41ba815f00520dac012811704ae069c0bd817f030208ac0b386950d261984359820d12a2264465d89ca805306c401480390436266a01cc303000e002c0b1815d116606c40af804b022a095c0d3817b02fe060401c822b02ce0ca434a86930dba1acc18780dd041a008c501404b9316)))) (q (q (ReplayFast.packedGroup 6 0x1860368060801f003c06f4163830615940b141ab835622120e7c05f055d072e0a688ee819b0e6406640e79762019407341c584d6026a0d2c1a5002d04b6244872e80d721940358884808b077c2d183050a4e017c096843f012a05fc0758457059a029402282370c4e07120e4c30103be21942c485450a4d071604e86188387158c1e880450c25054602f859f02a100460d2859f002101f6297800f0e620d2c03e83288383095c0d881a881cb0cd407241bf85fe06fa0d5c52f035506fe2978d088357077c00181b902f6067e0ab819e82f3066c1a880b881f702e40d5807a81e324343a840c9866e04a2052c03301920ada02ec05d082a0d1c0d98095062901760ac81c102f20eac078403584060f5c02e80350149036e0df843f0872036c1d28327028a05e407d41bf8e2a10fc21c80db037d07060ac81bf82f20db20dbc015008d06ce000805f1a35036e1c280da834f137c272836c81e303c4019419d8aba2fea0c2c53102d905e6247817883070e2c1c0803282d30b2c1a486c880c30e1c030896d063a16ac213415383c211b401940e58bb603942a1402b80be00aa094c40502a500360068ac281cb017c29187250e461b7409480e506190036006852f1589031e00f8aae801b0034567404f8016069a006c00d0a522b34109804f018e06040c381690e0e1abc356874105ba117c20184051596017c29183fd085e08ec0c18ab5034a2af20c1c17d158e017c0bd81a50586292411b824f01c505a637c80c7801a084c2948acd085205a434a86930dba1acc32e8cc10552060c20180c6830714a4566800d009e060c109842902d21a4c3598cc10552197434a86dd0d221d040c2819d018f0c3c37785af0b62177c14485f5096a031c311419d80be148c1fe833f065e103c563842f045605fc22183290b0a06cc0ce8a488367095c29185bb0b5a17e430e861515a5067602f8097157906162948acd001a013c0c1833f030a14a4566800d009e060c19d8213085205a434986b319820aa412b865d0d2a335c36e830f0dde16c414485f5096a188c3ab875f0d7e19ec1bd83610abe0d9c13383e501fa2b7c57180bd15c906162078405156e2b7c0858a448307084c0b486950dba1a4431584290456017c29186470a26100c0c1842f07fa2b7c0be84d10ea22b8a0c1c21302d21a4434a86dd0a26191c5658ac70806017c29183fd088615e4568410b80be025a027c00d0a522b3419a81bf061a1034201819d0216144c109805f0a46070421486b90302060c0c2804f085e0ff4565404f8e0e1ac438186af0c561b84192802306ca0eec0bd804f03a21bb437a86f30cce1bdc39a81b303de14fa0d9c689036e190c2d381c305ae06cc2f384d9099e17fc2b041c38d1206dc1d084f709b2136c15c83de836f0a140d181b6838300342948acd066a06fc18684030216144c109822b0de205a434886930dc218ac35985430a8217642ef85db07860704217832506ca013c3798cc10d7a0aa411841c180be148c2e983fd15c506fe0068213077d0036292852310de2b02003c05f0a4a003400341a580be06920dcc83109d634c20d7c0ab00b1069e2928a34834b110c015415181a618cc4a4843b02a2166c022419d88160ccc18640098012011a0bac01f152d04ee14881748137026c0bd40198652006419540038276000a02fc52f00bd065600f8b00831b094c48040eb82fe0b3414a82e3046d01ae11580ea80bf01ac0c6805f032a01ac2af83ad17e9016e246805a832b0654032806b17a506562af806b00be01445fa418f91f21b34115818101a106360328bd2817b148c05e405f80d6017c5f94179890e00ca0bac21302e9053e162814e82ef13944624053955606d45954003801e1cc41a5805300060ca20bac18702d104ee1a5813a80630b0401840138606004a082c5a302090486295812081630014058415783a6055a06cc01501b105b600682e682d70bfc66a416589ca139c2c7416389ca139c2c3414184262e7201bc141192200dc61d4141828208441098ba0828305045c240f9846a08cc0164061870e14bc030846d063901b6297838708ea03e403640f38002000c195406d8b6e0be41e7806c8027004c079800682c30c0405a800682bf015c18e4017860a005a0aec26d0c29056e2af8a7e81b70dfc01940d3860a034c293809901b505661d28714813314a42918099031e238a0a2c43f083200ca0a1c02314990216276808508b103261d980c882771cc400c8328827310140b641358c7208d4477412d88020ff4698896b09c212ec4888032825711cc281400389ca000a02ac52d00aa149a029c0530e29048638887130692006627280188093084c0da86b68033006418c8d1b079a01b2021c04900860f641aa411b822e0afc08d41158ab63222084c33f030e22fa083cc470426329a072c7810475038607280e08057148c0158400820b124c1ff4101840a092401640ff8c661622078c41901f603c42878507064e14bc39585a1089d03ee18b83150002148c1ff40f187f20fec291872881df14ac669895304aa1c3c38840e98b32161a06fc4750a5e25b401c806081bb0f4c0c640b98a5202e206ac4451a61033e6068bc504262f9a064c3a90065030e45b816a817f25f46208c55081e2e2205bcba30422325a059c2570c3102c602f8526814309a4095409b832a) (q (ReplayFast.packedGroup 6 0xbf408b404f8abe3112022c02114f500ce00080608033013c07780330032013c1b080450022157c2ad816900b606ac645405b803e016c5a040338032013c1b080450abe156c545805b154900660278019006600442d2870c803300cc0278361003205a400881ab04c9006600f8018806700640198211009e0174033855f0e0a1cfc00f806308121c64377842f0e2201fa031c16900d62cfa019c019009e0d8401980650242007c0b482b48067006402780630066084c2af801f00ff01ac0b48b3c80c7006402e81870066084c09d80670852095c38287270e7e08ac3a885ad02fe0cbc30e832b065210bc0f989d280670064027803306c2011402dc063051900ce2af816900fd00661b080450032157c2ad8065151900660278019009e017407b82110abe0d84022805b00ce1024382873f07c61bbc2178711150d0066032855f06c2011452f852f0242016c39d8019150e084c2ed832f068e019c393873f0a7e1bbc2c88403020600cc2db406383be219414a81ff02ae18340d4404f80ca157c02e804f039a018c1a6807f803e2cfa031c05d039a0d84022805a809f013c04880ed00fd013e0278361008a018a03fc01f00d6084c5a7406380d6084c54a405b8abe2a22027c361008a056a026c04d17ce157c0328bd1009b0614003c07d008a013403f804f000e032c5fa8301039a32cc2ae8d091969001e2d9804f00fe06840268007008a2ec4041805b017a31340c18b87080e0b2439e80c10199016e031804c809f01fc0268007008a2ec40278bc517ea15740e68cb3057a12b4052805b1969013e0228007009a14a40408c3f189a013c5c3840705920dcc39e80c0810301140268bf5096207345d18045000e013e0278bb080ff01940268007008a2ec41808c6b185e12c45c78069801628d2031c007008a2ec40c18bf5096207345d1404d80fe011603e8081000e0114031806901ce004405a80a102da025401c80ed0099028625881cd002202d404a80970ab62e9a04ac3011a1101a62af808302da01a404a806518650256034816d002202d404b80bf05921cf40328c37170203040514069812a01941208068812b004405a8096810301142af808100ca0a02040c0650166018e0328090809b013403180a108b2021406a404580ca0202003c07d008a2f9c0038045012a032a066c16d0145032e0b68bc4817b05b461f40af98f6157465a409d876a048a003c095008a001c5e24095812a011404e804517e902760e68c0c812b011403fc0111811011603e8185008a044c022807f012a02742ad8bce813b07342ad8c20812b156c0088c1681070044057407f808a156c5fd40458106011407e80110602342405e839504e201fa041c083008a03f40088301012a342405e809d00fe085c059c55f06b5025602280fd00220c0468480bd013a01fc048c55f17a5020e02280fd00220c0468480bd013a01fc040c01102dd01fe0ef81c480d30d7403f4057835a0c3a022c30100ae01a4040803d08fe2fb46708cb9008902062af803d08fe0c040408bcb080a062c65c86fb01222b02040c03d060207345ee888503be219465c822b059a0604567823702160de431b86eb019a0da2034c01117d201760088bc7182a084c2af806b17b1015e5f1855f17822fe40868bd280230694008404b8abe157464d402b822a31ea008c04b00220ed447c802b03ce06e42c7404b802208a41218011804e025402b8011009616cc040808280af00440d28c0e8097012c03480db00ba0cac69883ab00ad01a60328068815730442ae8bd680d301a42ae814480d3004460885a3051a012e00882630022009c583802700222f140b28137002201940658027060230442d1877f092e1f8c21f8c0d0156007c564804b036a043c6628069016504de09b816580ca1574013814580222f5a09bc011026e00440a280cb004e039c12f8011003e05940138b7514de08440bc820b18161ab40e98c0c82cb009c008804b1821051644288650456060401380d1003e05140258b74828b009c608404b804e012c5374137804e2fd2085c6950d6a059c0e0820c8197009c5eb409b8aba30ba04ac011160d020604081cf02d902060c880cb0eee1f140be404b82160312022c379158500e62af855b187100b601681d9013500460f1801103c602040f1816503da00e40228216807300e404a402b818a1cec02f802b028a012a04ac361008a0e8a01cc045018a00ac27e813706c60314015843f012a017c2d185db0abe2ef41288213014a12243ad8039044a227c1b388ae81571f8c68380ab03c907b60f181650abe01145ed41e383c6156c58841e383c6044a0f4c55f0ab6319a0f1c1e3003e156c0c28a7483c7087c2ad8c21021a2f3a040c5a30101078600f8b348387168c0e141d38432117a0cac1d307d501862978060828b10540a24177879e05da04cc05f0131025602f8094826b0b8409a40d38b42034a0b2c55f00ca2bfc0bc825081df166407741318e3e29aa08dc19514d102ae05585070262122c08d4123865a163c0b28633024505460a8801683bb017c06241db8422101c14e41d784262f720b9c37919c104b636e8cd7061e0c341f183e5099a12a422a83c102e500ce1c8803281b30bfc67940398b4604b200ac015007203620e9c03d178107461c3849881e7017c0794183814e025a036c0271859) (ReplayFast.packedGroup 6 0x327c0838ca719523294033873f037a04ca01fc03d17e500ee01280018002037a012c0191786009400c805917fd00de03c8174804b00ec00c802517e60c0c3298036804b009401dc003003200ec022801f07da2a4201dc03b003e074453b403b836e097c0228cc5036a1d3200cc0030032009c0d083a28033009c00384e3000600640138007003e157c027401980fa009c271801f007e01f4537400380062f940018005804e013408d4003807600145e18001002205845e0801100be000c0328070800b00ec032800517a9005602f8339071200541b84005800a0044000816117a5001602f800500fa012c023801f1672342400c404b80be00040ac8051075603cc0a9815e807700ec0328c2d164601b4003806e8077019401d806b17aa004402e80070096018425881e100c501860308aec8097001c025406b80ca00ec0138b3700d631a45c6821100e614d4639840f00ce1b7c39f830d0b5e0cbc2ec801f1502066c14c855680e701645c68c6918e201cc540800915b608444f789a106c217b4637840705a619bc664812c80e7084408481db06ea20bc637406b80ca009c59b8303003e33cc5404063802229fc2588a8480c3007c52f404f80222a4c54e81cd1541012e01f833d008f00fc541403b82d600ea01fc1bf003100ee01d803f008e012c04b82e8809700ec01f8bd5008f011c1808097078e012c3a58301078e07340638a4680970c041e38aca808f20a4563403f807e0ba404b8bd5007f00ec01f8047012e04c40258b0d039a2c22025c4e9039a04f2023c047169a327418186530095011e0238b5316a202345ab4047808e007c53640478016011c5fe403f86c200fc00380190b3e18cc0ef88650392067a01fc03b007e2fca025c01f152100fe1b0803f01ce077c4344045803e2a6201fcbff08fe05cc601403b807600440358213180500ee0088bd4807300cc01580390b420c140f38d0901fe18cc058858f01a610ec0e14039805600cc2d080b1007200d4076842a807303b45f081e700fe2394019830519721b340c0803501da00ac01c85a1051a30445698c1d00c606d41bc8826807303b40418bbc805700cc01581dd01da00e401f8bd0807300cc366818111f208ac01c803b0022036a01cc033005600ec18281e711f21b341158181007232e4022855f01a9011647280c50b46157c61b8c3315ae07541468c2b066a03c447d40398d9a060447c822b007601dc21482130abe0182015c2f500760d8402582f5007e1b340c088f9045600e401d8361024a00aa01fc55f007500e60768039007700d45f380ed006600fc0ee80350066013c073803f00f201142d1801111f21b34062828d0456060401d8c6d18fa31e463d80e518d500ee0688011060a097c10686ad0d1e25e40068cb9078e00ea027c033007e01e424b81e711f2029404082cd02e2016a022c035178900fe01a8095006a23e4076822b0d9a060401f8125015d00fe04d8c52807729840108b9e806b023c01a4033869a03b40198be900761b340c088f9045600cc01f8091007600cc01f86cd030223e4115808f01a20cc201fc08f04ea30c2019c03b00662f442af808f17cd00ce01d803317aa1b340c088f90456023c027855f024a3282019c05f0066001468488f90456023c01f8bbd008a039c5eb8bdf086a1a9c3828681019d0116366818111f208ac053808a807f017c01980051a1223e4115808f03ce011401f80e704be157c10686af0e8200840518c0b181a02cc607403f8d9a060447c822b00be0014684808f03ce00f405380a5025e021c16f875304e61664040809f007e01cc0d980d1028210a2039c40300ea046423b83e50e0a1a042af82090e0e02da022c05f0066001468488f90456023c022808100e6097c2af820d13ca02d2039c8f90456079c166808f0d9a039c05380a5027e04bc04382df013e00fc03981b3032901ce2018075023211dc1f286fd0e8202f201dc035007601cc0504091824a3202039c0bf0d9a060447c822b0076049460a403b806a00cc066803b012212bc647403b8d9a23e40f3859f00e603fc31980cb0b3204042c78629076e184c24e850f00761292048c1e70122036462c8c6318ca04a4064833514fa239463040d983ce157c6468c99192e04a40648335151e239464a409182aa036404840db81b6157c0928c7281b7157c61640cd817e03342af88f90d9a08ac0c080d583ae10a2065c59f00e6079c47c80cb0d990106136804101f20532067c70717b9033605f803511f21b341158181019e10a2051c9d111ca18b40518aa2819703fc3198101018318a40ae40bf806a0fd205ec55f016b31446268c4f016710d411d40a583ce0522022c1e711ca011403bc55f00ed028e21a85be806f00dc0c4847880c30084544403381da028c019808f040d00ce076803300c210445f04061882600ce07680a300c200cc01e8bd280c3157403040338066028a030c0a3007a00040308bfa811f079c47c89cd0762023c08888cd029d017662f805d18ed028e01a80ed085600d407681bb182102862638c5e812b03b4025c1e900963172048c1e70121010e005818d049e066438580e308da010a048c17f025e0b14047808701ba05ea045c0d116dd020e2ae8bce8103079c075407f804229d201ac0470762079c01a890880c706745e94035811600d40bd405b823a))) (q (ReplayFast.packedGroup 5 0x2e32001c55f14ce00140058185000e00040068009060a02a465c8a35038e18cc0a880170006079c0e185888023004453781850011003e0f3800e8033064c03d860f00310046008818514dd00460038001060a00442d08527001a017c0e380d302a223e436686330876070c04c801c800703d4054850f0005006605c812b00f500560118a52801f004404e400d80720002004c02b0001001e01980008007105c070400180322bf400c804b0076002401280070002125c049804105e2000a000c0250012001c3198065001a031402f85a3060a000418f8d0501a6054409a843b088205dc1dc81c3079a0f4c07f892b005a18a430a80bb06f9003631980c500be168c0d7849311d6051c09381ca800f011c00480c50b460c1400c800100ca003c682802f001a001c3f18403002a06d42af8b5f16ba084c026401596722d0459e8b3f06f2084c02b40078032002401280e7000e0d6415a82d30cde130c2608b3e801f031402f831f020a23ac2328163034e113a004c019160200240238019004a0194007801516ce157459d401580ca099401f811f009d003e0008025001e0064023800900520054584400384e6000a00ac03d002a019407e85ed008a0ad401e831f00860124319859f0182052c01640498092157c5ae8b61066a04a45af40458422101c05682d312ea25cc096402980ca00fc0288b3b15ea12641ba8045034600a45b24051807e047c1f68af6809f2be42ae8aec8013006458080190012012e0328aff0aba2c42004c001004a0064023800900ca0e8a004c06500122c7459d825f008b2d9466281b100a600bc4e188770c0a0fa2004c03d00120194181804b162a2a9c0da804516422c7c1098405009b0cd4061404b80ca00f40048303008a012412f8b0d042610146628cc1036a1ab416e8aac80932cf459f8213077e0d3a023c00f00322c0a00ac127033601ec12680b9032e239400a80450b8e03a4042891909c2016a022cd050336049c00a85c300f500fe181806880770064580400f801e0064032839e801f0064583800f004900de011802114b5009600c82a5000100660118000800f0c144394005804e0132000c001000a001c2ae8c06800f00140328bd4800b00140008007004e019413240078002009c00f80070032156c5374019800e29d2000c01900022f9200cc01906c20134000811a80330004013804d05662d1a00ac19b01f6049a001c26d0059000600c800303d600645828019004a00540ee8c47007a000461e4015804a017c00c8037002a00fc06b8bfe806f009402f8019000600ec01f8045006e035c0938ca715be08ac0244045807e0c0c02f8d0901ae) (q (ReplayFast.packedGroup 3 0x2f5400782ea800b001400480070002003c1a04009804e0012003c005004e01940554005800a000c5fe4005800200840008035003e2c12001c021000301940018005006a0002002c003006a001400d80de800b000c0138531002600c400280071502157454d40078a62000c0098031006a050c2988003002600c400280350aba00da002c0030a62004c018802714da000c2988013006200d40028023149d00160038531002600c401a800500462952002c531002600c41818089018a00d4002802314b1001600a81390046295a001c0110abe000c0028a66800f01542cf8018800b00140c2855f000200346168c5b031e) (ReplayFast.packedGroup 0 0x328003000a157c1b08001043e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22644 : (runProg 6 (evenMask 217) (s22644,get4 s22644 0) p22644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h57 h69 h75 h83 h89 h115 h118 h119 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s22644 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5138,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1241 96),Z6492,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,(R (R Z7364 u11 11) u75 75),Z2135,Z2135⟩,Z3132⟩,⟨⟨(R u3 Z318 3),Z5459,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1519,Z6820,Z1519,Z1519⟩,⟨Z2314,(R Z7670 u122 122),Z2314,Z2314⟩,Z3446⟩,⟨⟨Z622,Z5851,Z622,Z622⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7057 u11 11) u75 75) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2468 48),Z3703⟩,⟨⟨Z989,(R Z6160 u122 122),Z989,Z989⟩,⟨(R u118 Z1953 118),Z7203,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u119 Z2822 119),Z4732⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5184,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R Z1355 u89 89) u122 122),Z6576,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2180,(R (R (R Z7396 u11 11) u75 75) u122 122),Z2180,Z2180⟩,Z3181⟩,⟨⟨Z403,Z5624,Z403,Z403⟩,⟨(R u96 Z1558 96),(R Z6860 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,(R Z7773 u122 122),Z2345,Z2345⟩,Z3521⟩,⟨⟨Z676,Z5956,Z676,Z676⟩,⟨Z1770,(R Z7079 u122 122),Z1770,Z1770⟩,(R u112 Z2487 112),Z3794⟩,⟨⟨Z1042,(R (R Z6245 u11 11) u75 75),Z1042,Z1042⟩,⟨(R Z2001 u55 55),(R Z7262 u122 122),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u113 Z2933 113),Z4900⟩⟩,⟨⟨⟨Z187,Z5258,Z187,Z187⟩,⟨(R u32 Z1430 32),Z6721,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z7524,Z2227,Z2227⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z485 u2 2),Z5701,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u96 Z1602 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2378 112),Z3595⟩,⟨⟨Z740,Z6030,Z740,Z740⟩,⟨Z1843,Z7116,Z1843,Z1843⟩,(R (R Z2651 u50 50) u51 51),Z3852⟩,⟨⟨Z1126,(R (R Z6286 u11 11) u75 75),Z1126,Z1126⟩,⟨(R u48 Z2041 48),(R (R Z7310 u11 11) u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3026,Z5022⟩⟩,⟨⟨⟨Z288,Z5304,Z288,Z288⟩,⟨Z1484,Z6756,Z1484,Z1484⟩,⟨(R u48 Z2260 48),(R Z7637 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3378⟩,⟨⟨Z507,Z5768,Z507,Z507⟩,⟨(R u96 Z1644 96),Z7010,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2429 112),Z3644⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6102,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z7150,Z1871,Z1871⟩,(R (R (R u53 Z2705 53) u54 54) u55 55),Z3878⟩,⟨⟨(R u119 Z1190 119),(R Z6390 u122 122),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7342 u11 11) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3077,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5143,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6524 u89 89) u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R (R Z7370 u11 11) u75 75),Z2146,Z2146⟩,Z3141⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5586,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6826 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z7686 u122 122),Z2327,Z2327⟩,Z3460⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5865,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7061 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2473 112),Z3710⟩,⟨⟨(R Z1014 u19 19),(R (R Z6172 u11 11) u75 75),(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1957,Z7208,Z1957,Z1957⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4757⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5192,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R Z1359 u122 122),Z6600,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2186 u122 122),Z7462,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u65 Z441 65),Z5635,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1573 32),Z6891,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z7780,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3533⟩,⟨⟨Z694,(R (R Z5966 u11 11) u75 75),Z694,Z694⟩,⟨(R (R Z1814 u67 67) u115 115),Z7087,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u118 (R u113 Z2549 113) 118),Z3808⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R (R Z6252 u11 11) u75 75) u89 89),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u119 Z2009 119),(R (R Z7293 u11 11) u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2959,Z4911⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5262,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1444 96),Z6729,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u75 75),(R Z7536 u122 122),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z491,Z5712,Z491,Z491⟩,⟨(R u96 Z1606 96),(R (R Z6924 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2389 112),Z3614⟩,⟨⟨Z764,(R (R Z6040 u11 11) u75 75),Z764,Z764⟩,⟨Z1847,(R Z7121 u89 89),Z1847,Z1847⟩,Z2671,Z3860⟩,⟨⟨(R u118 Z1131 118),Z6304,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2048 48),(R (R Z7314 u11 11) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3035,Z5057⟩⟩,⟨⟨⟨Z292,Z5312,Z292,Z292⟩,⟨Z1500,(R (R (R Z6768 u11 11) u75 75) u89 89),Z1500,Z1500⟩,⟨(R u112 Z2274 112),Z7643,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399⟩,⟨⟨Z565,Z5785,Z565,Z565⟩,⟨(R u96 Z1648 96),(R (R Z7037 u11 11) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2434 112),Z3665⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6114,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7160 u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u118 Z2774 118),Z3885⟩,⟨⟨(R u32 Z1209 32),Z6454,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R (R Z7346 u11 11) u75 75) u89 89),Z2110,Z2110⟩,Z3103,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5147,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,Z6538,Z1315,Z1315⟩,⟨Z2159,(R (R Z7376 u11 11) u75 75),Z2159,Z2159⟩,Z3150⟩,⟨⟨Z353,Z5600,Z353,Z353⟩,⟨(R u32 Z1534 32),Z6839,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R (R Z7702 u89 89) u122 122),Z2333,Z2333⟩,Z3489⟩,⟨⟨Z657,Z5872,Z657,Z657⟩,⟨Z1749,(R (R Z7067 u11 11) u75 75),Z1749,Z1749⟩,(R u112 Z2478 112),Z3756⟩,⟨⟨(R u83 Z1018 83),(R Z6190 u89 89),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u118 Z1967 118),Z7231,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2840,Z4763⟩⟩,⟨⟨⟨Z160,Z5217,Z160,Z160⟩,⟨(R (R Z1385 u11 11) u19 19),Z6632,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2191,Z7505,Z2191,Z2191⟩,(R Z3235 u55 55)⟩,⟨⟨Z471,Z5649,Z471,Z471⟩,⟨(R u32 Z1578 32),(R (R Z6901 u11 11) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R Z7805 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3557⟩,⟨⟨Z706,Z5994,Z706,Z706⟩,⟨Z1819,Z7094,Z1819,Z1819⟩,(R u118 (R u113 Z2555 113) 118),Z3829⟩,⟨⟨Z1095,(R (R Z6262 u11 11) u75 75),Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R (R Z7299 u11 11) u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z2971 u50 50) u57 57),Z4932⟩⟩,⟨⟨⟨Z262,Z5266,Z262,Z262⟩,⟨(R u96 Z1452 96),Z6739,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),Z7544,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3328⟩,⟨⟨Z497,Z5727,Z497,Z497⟩,⟨(R u32 Z1629 32),(R (R Z6930 u11 11) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2404 48),Z3618⟩,⟨⟨(R Z775 u75 75),(R Z6058 u89 89),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1854,Z7137,Z1854,Z1854⟩,(R Z2675 u115 115),Z3866⟩,⟨⟨Z1148,Z6328,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R (R (R Z7332 u11 11) u75 75) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3047 u115 115),Z5061⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5381,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1507,(R (R Z6772 u11 11) u75 75),Z1507,Z1507⟩,⟨(R u112 Z2281 112),Z7654,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3420⟩,⟨⟨Z591,Z5801,Z591,Z591⟩,⟨(R u96 Z1652 96),Z7043,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2456 48),Z3675⟩,⟨⟨(R Z932 u81 81),Z6134,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R (R Z7177 u11 11) u75 75) u89 89),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u118 Z2778 118),Z4172⟩,⟨⟨(R u32 Z1218 32),Z6460,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2119,(R (R (R Z7352 u11 11) u75 75) u89 89),Z2119,Z2119⟩,Z3108,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5165,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z6564,Z1327,Z1327⟩,⟨Z2167,(R (R (R Z7385 u11 11) u75 75) u122 122),Z2167,Z2167⟩,(R Z3156 u117 117)⟩,⟨⟨Z377,Z5605,Z377,Z377⟩,⟨(R u96 Z1548 96),(R Z6853 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R Z7710 u89 89),Z2341,Z2341⟩,Z3510⟩,⟨⟨(R Z668 u69 69),(R Z5942 u122 122),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1761,Z7073,Z1761,Z1761⟩,(R u112 Z2482 112),Z3761⟩,⟨⟨(R u83 Z1023 83),Z6228,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1977,(R (R Z7245 u89 89) u122 122),Z1977,Z1977⟩,(R u119 (R u118 Z2867 118) 119),Z4834⟩⟩,⟨⟨⟨Z183,Z5240,Z183,Z183⟩,⟨(R u32 Z1419 32),Z6672,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z7511,Z2217,Z2217⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5671,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1598,Z6911,Z1598,Z1598⟩,(R u48 Z2364 48),Z3564⟩,⟨⟨Z721,Z6004,Z721,Z721⟩,⟨Z1828,Z7110,Z1828,Z1828⟩,Z2646,Z3842⟩,⟨⟨(R Z1121 u54 54),(R (R Z6270 u11 11) u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2025,(R (R Z7305 u11 11) u75 75),Z2025,Z2025⟩,Z3018,Z4984⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5287,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1476,Z6746,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R Z7633 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3337⟩,⟨⟨Z503,Z5745,Z503,Z503⟩,⟨(R u32 Z1636 32),Z6952,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2409 48),Z3635⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6080,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1867,Z7144,Z1867,Z1867⟩,(R Z2679 u115 115),Z3874⟩,⟨⟨(R u119 (R u83 Z1181 83) 119),(R Z6358 u89 89),(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨(R u112 Z2074 112),(R (R Z7336 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3052,Z5065⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5405,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1514 u89 89),Z6794,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2310,Z7661,Z2310,Z2310⟩,Z3436⟩,⟨⟨(R Z616 u75 75),Z5837,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1656 96),Z7052,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2461 48),Z3684⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z6144,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1931,(R (R Z7182 u11 11) u75 75),Z1931,Z1931⟩,(R u118 (R Z2782 u117 117) 118),Z4536⟩,⟨⟨(R u96 Z1232 96),(R Z6484 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2130,(R (R (R Z7359 u11 11) u75 75) u122 122),Z2130,Z2130⟩,(R u53 Z3120 53),Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5139,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1244 96),(R Z6498 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R (R Z7367 u11 11) u75 75) u122 122),Z2136,Z2136⟩,Z3135⟩,⟨⟨Z336,Z5505,Z336,Z336⟩,⟨(R u32 Z1520 32),Z6821,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z7671,Z2315,Z2315⟩,Z3452⟩,⟨⟨Z628,Z5852,Z628,Z628⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7058 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2469 48),Z3704⟩,⟨⟨Z1002,Z6164,Z1002,Z1002⟩,⟨Z1954,Z7205,Z1954,Z1954⟩,(R u119 Z2823 119),Z4741⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5185,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6580,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R Z2183 u122 122),(R Z7436 u89 89),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3182 u54 54)⟩,⟨⟨Z404,Z5625,Z404,Z404⟩,⟨(R u96 Z1559 96),Z6861,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,Z7775,Z2346,Z2346⟩,Z3525⟩,⟨⟨Z677,Z5958,Z677,Z677⟩,⟨(R u3 Z1774 3),Z7083,(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u113 Z2508 113),Z3797⟩,⟨⟨(R u53 Z1051 53),(R (R Z6246 u11 11) u75 75),(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R Z2002 u55 55),(R Z7269 u122 122),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2936 113),Z4903⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5259,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1431 32),Z6722,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,(R Z7528 u122 122),Z2229,Z2229⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z486,Z5704,Z486,Z486⟩,⟨(R u96 Z1603 96),(R (R (R Z6921 u11 11) u75 75) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2385 112),Z3596⟩,⟨⟨(R Z745 u11 11),Z6032,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1844,Z7117,Z1844,Z1844⟩,(R (R Z2652 u50 50) u51 51),Z3854⟩,⟨⟨Z1127,(R (R Z6288 u11 11) u75 75),Z1127,Z1127⟩,⟨(R u48 Z2044 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3029,Z5029⟩⟩,⟨⟨⟨Z289,Z5305,Z289,Z289⟩,⟨Z1485,(R (R Z6764 u11 11) u75 75),Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R (R Z7640 u89 89) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3394⟩,⟨⟨Z508,Z5771,Z508,Z508⟩,⟨(R u96 Z1645 96),Z7020,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2430 112),Z3654⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6104,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z7151,Z1873,Z1873⟩,(R u118 Z2771 118),Z3879⟩,⟨⟨(R u83 Z1191 83),(R Z6392 u122 122),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7343 u11 11) u75 75) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3078,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5144,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6530 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2150,(R (R Z7371 u11 11) u75 75),Z2150,Z2150⟩,Z3143⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5597,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z6827,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z7687,Z2328,Z2328⟩,Z3463⟩,⟨⟨Z648,Z5868,Z648,Z648⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7062 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2475 112),Z3716⟩,⟨⟨Z1015,Z6174,Z1015,Z1015⟩,⟨(R u118 Z1958 118),(R Z7212 u122 122),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4758⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5197,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1360,Z6602,Z1360,Z1360⟩,⟨(R Z2187 u122 122),Z7502,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z450 65),Z5636,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1574 32),Z6894,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z7797,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3534⟩,⟨⟨Z695,(R (R Z5968 u11 11) u75 75),Z695,Z695⟩,⟨(R (R Z1815 u67 67) u115 115),Z7088,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z6254 u11 11) u75 75),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z2014,(R (R Z7295 u11 11) u75 75),Z2014,Z2014⟩,Z2962,Z4916⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5263,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z6732 u11 11) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u75 75),Z7539,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z492,Z5715,Z492,Z492⟩,⟨(R u96 Z1608 96),(R (R Z6925 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2390 112),Z3615⟩,⟨⟨(R Z771 u75 75),Z6046,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1848,(R (R Z7125 u89 89) u122 122),Z1848,Z1848⟩,Z2672,Z3861⟩,⟨⟨(R u118 Z1140 118),(R Z6306 u89 89),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2050 48),(R (R (R Z7317 u11 11) u75 75) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3038,Z5058⟩⟩,⟨⟨⟨Z293,Z5362,Z293,Z293⟩,⟨Z1501,(R (R Z6769 u11 11) u75 75),Z1501,Z1501⟩,⟨(R u112 Z2275 112),Z7644,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3412⟩,⟨⟨(R Z586 u11 11),Z5786,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1649 96),Z7039,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2435 112),Z3668⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6116,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1899,(R (R Z7173 u11 11) u75 75),Z1899,Z1899⟩,(R u118 Z2775 118),Z3886⟩,⟨⟨(R u32 Z1212 32),Z6456,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2112,(R (R (R Z7347 u11 11) u75 75) u89 89),Z2112,Z2112⟩,(R Z3104 u122 122),Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5152,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,Z6544,Z1316,Z1316⟩,⟨Z2162,(R (R Z7377 u11 11) u75 75),Z2162,Z2162⟩,(R Z3152 u117 117)⟩,⟨⟨Z354,Z5601,Z354,Z354⟩,⟨(R u32 Z1535 32),Z6840,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R Z7705 u89 89),Z2338,Z2338⟩,Z3493⟩,⟨⟨Z663,Z5875,Z663,Z663⟩,⟨Z1753,Z7068,Z1753,Z1753⟩,(R u112 Z2479 112),Z3758⟩,⟨⟨(R u83 Z1019 83),(R Z6192 u89 89),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1969 118),(R Z7235 u122 122),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z2864 u54 54) u55 55),Z4773⟩⟩,⟨⟨⟨Z161,Z5224,Z161,Z161⟩,⟨(R u83 Z1395 83),(R Z6642 u122 122),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2200,Z7506,Z2200,Z2200⟩,(R u119 Z3248 119)⟩,⟨⟨Z472,Z5652,Z472,Z472⟩,⟨(R u32 Z1580 32),Z6907,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z7815 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3559⟩,⟨⟨Z718,Z5996,Z718,Z718⟩,⟨Z1820,(R Z7107 u89 89),Z1820,Z1820⟩,(R u113 Z2558 113),Z3830⟩,⟨⟨Z1100,(R (R Z6264 u11 11) u75 75),Z1100,Z1100⟩,⟨(R u119 Z2020 119),(R (R Z7300 u11 11) u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2999,Z4953⟩⟩,⟨⟨⟨Z263,Z5267,Z263,Z263⟩,⟨(R u96 Z1456 96),Z6741,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z7545,Z2242,Z2242⟩,Z3331⟩,⟨⟨Z498,Z5733,Z498,Z498⟩,⟨(R u32 Z1632 32),(R (R Z6931 u11 11) u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2405 48),Z3619⟩,⟨⟨Z777,Z6066,Z777,Z777⟩,⟨Z1860,Z7138,Z1860,Z1860⟩,(R Z2676 u115 115),Z3868⟩,⟨⟨(R u83 Z1175 83),(R Z6340 u122 122),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2065 112),(R (R Z7333 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3049 u115 115),Z5062⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5389,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1508,(R (R (R Z6776 u11 11) u75 75) u122 122),Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z7657 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3432⟩,⟨⟨Z605,Z5813,Z605,Z605⟩,⟨(R u96 Z1653 96),Z7045,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2457 48),Z3677⟩,⟨⟨(R Z933 u81 81),Z6137,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7179 u11 11) u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u118 Z2779 118),Z4212⟩,⟨⟨(R u32 Z1219 32),Z6470,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,(R (R Z7353 u11 11) u75 75),Z2121,Z2121⟩,Z3109,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5167,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1333,Z6568,Z1333,Z1333⟩,⟨Z2169,(R (R Z7386 u11 11) u75 75),Z2169,Z2169⟩,(R Z3157 u117 117)⟩,⟨⟨Z378,Z5610,Z378,Z378⟩,⟨(R u96 Z1549 96),Z6855,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,(R Z7711 u89 89),Z2342,Z2342⟩,Z3512⟩,⟨⟨(R Z669 u69 69),(R Z5943 u122 122),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1762,Z7074,Z1762,Z1762⟩,(R u112 Z2483 112),Z3762⟩,⟨⟨(R u83 Z1025 83),(R (R Z6234 u11 11) u75 75),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1990,(R Z7247 u89 89),Z1990,Z1990⟩,(R u119 (R u118 Z2869 118) 119),Z4848⟩⟩,⟨⟨⟨Z184,Z5242,Z184,Z184⟩,⟨(R u32 Z1420 32),(R Z6708 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z7513 u89 89),Z2218,Z2218⟩,Z3260⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5690,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6914 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2375 112),Z3572⟩,⟨⟨Z723,Z6008,Z723,Z723⟩,⟨Z1830,Z7111,Z1830,Z1830⟩,Z2647,Z3847⟩,⟨⟨Z1122,(R (R Z6272 u11 11) u75 75),Z1122,Z1122⟩,⟨(R u48 Z2032 48),(R (R Z7306 u11 11) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3020 u51 51) u57 57),Z5001⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5293,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1480,Z6747,Z1480,Z1480⟩,⟨(R u48 Z2254 48),(R Z7634 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3339⟩,⟨⟨Z504,Z5746,Z504,Z504⟩,⟨(R u32 Z1640 32),Z6973,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2410 48),Z3637⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6090 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1868,Z7145,Z1868,Z1868⟩,(R u53 (R u49 Z2698 49) 53),Z3875⟩,⟨⟨(R u83 Z1185 83),Z6370,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u112 Z2076 112),(R (R Z7337 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3054,Z5068⟩⟩,⟨⟨⟨Z308,Z5414,Z308,Z308⟩,⟨(R Z1515 u89 89),Z6798,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2311,(R Z7664 u122 122),Z2311,Z2311⟩,Z3437⟩,⟨⟨Z617,Z5840,Z617,Z617⟩,⟨(R u96 Z1657 96),(R (R Z7053 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2462 48),Z3697⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6146,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1948 u54 54),(R (R (R Z7185 u11 11) u75 75) u122 122),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 (R Z2784 u117 117) 118),Z4560⟩,⟨⟨(R u96 Z1235 96),Z6488,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2131,(R (R Z7361 u11 11) u75 75),Z2131,Z2131⟩,Z3121,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1245 96),(R Z6506 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R (R Z7368 u11 11) u75 75),Z2144,Z2144⟩,Z3137⟩,⟨⟨Z346,Z5508,Z346,Z346⟩,⟨(R u32 Z1521 32),Z6822,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z7672,Z2319,Z2319⟩,Z3455⟩,⟨⟨Z634,Z5857,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7059 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2471 48),Z3706⟩,⟨⟨Z1004,Z6168,Z1004,Z1004⟩,⟨Z1955,Z7206,Z1955,Z1955⟩,(R u119 Z2833 119),Z4744⟩⟩,⟨⟨⟨Z141,Z5186,Z141,Z141⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6592 u122 122),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2184,(R (R Z7441 u89 89) u122 122),Z2184,Z2184⟩,(R Z3184 u54 54)⟩,⟨⟨Z405,Z5633,Z405,Z405⟩,⟨(R u96 Z1561 96),Z6883,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,Z7776,Z2347,Z2347⟩,Z3528⟩,⟨⟨Z678,Z5960,Z678,Z678⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7084 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2509 113),Z3799⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6248 u11 11) u75 75),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2004,(R Z7280 u122 122),Z2004,Z2004⟩,(R (R Z2942 u89 89) u122 122),Z4904⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5260,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1432 32),Z6724,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z7531,Z2232,Z2232⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z488,Z5706,Z488,Z488⟩,⟨(R u96 Z1604 96),(R (R Z6922 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2386 112),Z3608⟩,⟨⟨(R Z746 u11 11),Z6036,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1845,(R Z7119 u89 89),Z1845,Z1845⟩,Z2667,Z3855⟩,⟨⟨(R u118 Z1128 118),(R (R Z6290 u11 11) u75 75),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u48 Z2045 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3031,Z5053⟩⟩,⟨⟨⟨Z290,Z5306,Z290,Z290⟩,⟨Z1486,(R (R Z6765 u11 11) u75 75),Z1486,Z1486⟩,⟨(R u112 Z2269 112),(R Z7641 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3395⟩,⟨⟨Z509,Z5775,Z509,Z509⟩,⟨(R u96 Z1646 96),Z7021,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2432 112),Z3658⟩,⟨⟨Z883,(R (R Z6106 u11 11) u75 75),Z883,Z883⟩,⟨(R u53 Z1874 53),(R Z7155 u122 122),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u118 Z2772 118),Z3880⟩,⟨⟨(R u119 (R u83 Z1192 83) 119),Z6396,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7344 u11 11) u75 75) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3099 u122 122),Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5145,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6532 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2153,(R (R (R Z7374 u11 11) u75 75) u122 122),Z2153,Z2153⟩,Z3144⟩,⟨⟨(R Z351 u67 67),Z5598,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),Z6828,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R Z7689 u89 89),Z2331,Z2331⟩,Z3465⟩,⟨⟨Z651,Z5870,Z651,Z651⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7065 u11 11) u75 75) u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2476 112),Z3733⟩,⟨⟨(R u83 Z1016 83),Z6178,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u118 Z1960 118),Z7229,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u119 (R Z2838 u115 115) 119),Z4760⟩⟩,⟨⟨⟨Z158,Z5203,Z158,Z158⟩,⟨Z1364,Z6604,Z1364,Z1364⟩,⟨(R Z2188 u122 122),Z7503,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3211⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5637,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1575 32),Z6895,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R Z7800 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3553⟩,⟨⟨Z697,Z5982,Z697,Z697⟩,⟨(R (R Z1817 u67 67) u115 115),Z7089,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2552 113),Z3827⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z6258 u11 11) u75 75),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u119 Z2015 119),(R (R (R Z7296 u11 11) u75 75) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R (R Z2968 u50 50) u57 57),Z4924⟩⟩,⟨⟨⟨Z247,Z5264,Z247,Z247⟩,⟨(R u96 Z1446 96),Z6736,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u75 75),Z7540,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z495,Z5716,Z495,Z495⟩,⟨(R u32 Z1627 32),(R (R Z6926 u11 11) u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2402 48),Z3616⟩,⟨⟨(R Z772 u75 75),Z6048,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1851,Z7128,Z1851,Z1851⟩,Z2673,Z3862⟩,⟨⟨(R u118 Z1141 118),(R Z6308 u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2058 112),(R (R Z7318 u11 11) u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3044,Z5059⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5368,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1502,(R (R Z6770 u11 11) u75 75),Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z7652,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3417⟩,⟨⟨(R Z588 u11 11),Z5787,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1650 96),Z7041,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2436 112),Z3671⟩,⟨⟨Z920,Z6130,Z920,Z920⟩,⟨(R Z1919 u69 69),(R (R Z7174 u11 11) u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u118 Z2776 118),Z4012⟩,⟨⟨(R u32 Z1215 32),Z6458,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R (R (R (R Z7350 u11 11) u75 75) u89 89) u122 122),Z2113,Z2113⟩,Z3105,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z6548,Z1317,Z1317⟩,⟨Z2164,(R (R (R Z7380 u11 11) u75 75) u122 122),Z2164,Z2164⟩,(R Z3153 u117 117)⟩,⟨⟨Z359,Z5602,Z359,Z359⟩,⟨(R u96 Z1546 96),(R Z6845 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,(R Z7706 u89 89),Z2339,Z2339⟩,Z3495⟩,⟨⟨(R Z665 u69 69),Z5879,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1759,Z7070,Z1759,Z1759⟩,(R u112 Z2480 112),Z3759⟩,⟨⟨(R u83 Z1021 83),Z6212,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u118 Z1970 118),(R Z7239 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2865 u55 55),Z4779⟩⟩,⟨⟨⟨Z179,Z5230,Z179,Z179⟩,⟨(R u83 Z1404 83),(R Z6644 u122 122),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2203,(R Z7509 u122 122),Z2203,Z2203⟩,(R u119 Z3251 119)⟩,⟨⟨Z475,Z5658,Z475,Z475⟩,⟨(R u32 Z1581 32),Z6908,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7816 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3560⟩,⟨⟨Z719,Z5998,Z719,Z719⟩,⟨Z1821,Z7108,Z1821,Z1821⟩,Z2628,Z3831⟩,⟨⟨Z1101,(R (R Z6266 u11 11) u75 75),Z1101,Z1101⟩,⟨(R u119 Z2022 119),(R (R Z7301 u11 11) u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3006,Z4980⟩⟩,⟨⟨⟨Z267,Z5272,Z267,Z267⟩,⟨(R u96 Z1457 96),Z6742,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z7549 u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3333⟩,⟨⟨Z500,Z5743,Z500,Z500⟩,⟨(R u32 Z1633 32),(R Z6943 u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2407 48),Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6074,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1865,Z7139,Z1865,Z1865⟩,(R Z2677 u115 115),Z3869⟩,⟨⟨(R u119 Z1178 119),Z6348,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2067 112),(R (R Z7334 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3050 u115 115),Z5063⟩⟩,⟨⟨⟨Z299,Z5400,Z299,Z299⟩,⟨Z1512,(R (R Z6778 u11 11) u75 75),Z1512,Z1512⟩,⟨(R u112 Z2287 112),Z7659,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨Z606,Z5815,Z606,Z606⟩,⟨(R u96 Z1654 96),Z7046,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2458 48),Z3679⟩,⟨⟨(R Z934 u81 81),Z6139,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1924,(R (R Z7180 u11 11) u75 75),Z1924,Z1924⟩,(R u118 Z2780 118),Z4216⟩,⟨⟨(R u32 Z1221 32),Z6472,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2122,(R (R Z7354 u11 11) u75 75),Z2122,Z2122⟩,(R u53 Z3114 53),Z5116⟩⟩⟩,⟨⟨⟨⟨Z87,Z5173,Z87,Z87⟩,⟨Z1350,Z6570,Z1350,Z1350⟩,⟨Z2171,(R (R Z7387 u11 11) u75 75),Z2171,Z2171⟩,Z3158⟩,⟨⟨Z379,Z5618,Z379,Z379⟩,⟨(R u96 Z1556 96),Z6856,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z7733,Z2343,Z2343⟩,Z3514⟩,⟨⟨(R Z670 u69 69),Z5951,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1763,Z7075,Z1763,Z1763⟩,(R u112 Z2484 112),Z3763⟩,⟨⟨Z1031,(R (R Z6236 u11 11) u75 75),Z1031,Z1031⟩,⟨Z1992,(R Z7254 u122 122),Z1992,Z1992⟩,(R u119 (R u118 Z2870 118) 119),Z4854⟩⟩,⟨⟨⟨Z185,Z5247,Z185,Z185⟩,⟨(R u32 Z1425 32),(R (R Z6715 u11 11) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z7522,Z2223,Z2223⟩,Z3264⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5692,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z6915,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2376 112),Z3578⟩,⟨⟨Z738,(R Z6018 u122 122),Z738,Z738⟩,⟨Z1832,Z7112,Z1832,Z1832⟩,Z2648,Z3848⟩,⟨⟨Z1124,(R (R (R Z6282 u11 11) u75 75) u122 122),Z1124,Z1124⟩,⟨(R u48 Z2035 48),(R (R Z7308 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3023 u51 51) u57 57),Z5007⟩⟩,⟨⟨⟨Z286,Z5298,Z286,Z286⟩,⟨Z1482,(R (R Z6748 u11 11) u75 75),Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z7635 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3375⟩,⟨⟨Z505,Z5752,Z505,Z505⟩,⟨(R u32 Z1642 32),(R Z6998 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2411 48),Z3639⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6092 u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,Z7146,Z1869,Z1869⟩,(R u53 (R u49 Z2699 49) 53),Z3876⟩,⟨⟨(R u83 Z1186 83),Z6374,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2083,(R (R (R Z7340 u11 11) u75 75) u122 122),Z2083,Z2083⟩,Z3055,Z5069⟩⟩,⟨⟨⟨Z309,Z5417,Z309,Z309⟩,⟨(R Z1517 u89 89),(R Z6818 u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2312,Z7665,Z2312,Z2312⟩,Z3439⟩,⟨⟨Z618,Z5847,Z618,Z618⟩,⟨(R u96 Z1658 96),(R (R Z7054 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2465 48),Z3699⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6148,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1950 u54 54),(R (R Z7186 u11 11) u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u118 (R Z2785 u117 117) 118),Z4576⟩,⟨⟨(R u96 Z1236 96),Z6490,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,(R (R Z7362 u11 11) u75 75),Z2133,Z2133⟩,(R u53 Z3125 53),Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5141,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u96 Z1247 96),(R Z6512 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R (R Z7369 u11 11) u75 75),Z2145,Z2145⟩,Z3138⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5537,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6823,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z7675 u122 122),Z2326,Z2326⟩,Z3456⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5862,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1712,(R (R Z7060 u11 11) u75 75),Z1712,Z1712⟩,(R u112 Z2472 112),Z3708⟩,⟨⟨Z1005,(R (R Z6170 u11 11) u75 75),Z1005,Z1005⟩,⟨(R u118 Z1956 118),Z7207,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4751⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5189,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R Z1358 u89 89) u122 122),Z6596,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R Z2185 u122 122),(R Z7443 u89 89),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u65 Z437 65),Z5634,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1570,Z6886,Z1570,Z1570⟩,⟨(R u48 Z2349 48),(R Z7779 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3531⟩,⟨⟨Z679,Z5964,Z679,Z679⟩,⟨Z1796,Z7086,Z1796,Z1796⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z3800⟩,⟨⟨Z1070,(R (R (R Z6250 u11 11) u75 75) u89 89),Z1070,Z1070⟩,⟨(R u119 Z2006 119),(R Z7291 u122 122),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2958,Z4910⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5261,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6728 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z7532,Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z489,Z5707,Z489,Z489⟩,⟨(R u96 Z1605 96),(R (R Z6923 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2387 112),Z3613⟩,⟨⟨(R Z749 u11 11),(R (R Z6038 u11 11) u75 75),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1846,(R Z7120 u89 89),Z1846,Z1846⟩,Z2670,Z3859⟩,⟨⟨(R u118 Z1130 118),Z6294,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2047 48),(R (R Z7313 u11 11) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3032,Z5056⟩⟩,⟨⟨⟨Z291,Z5309,Z291,Z291⟩,⟨Z1490,(R (R Z6767 u11 11) u75 75),Z1490,Z1490⟩,⟨(R u112 Z2273 112),(R Z7642 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397⟩,⟨⟨Z511,Z5776,Z511,Z511⟩,⟨(R u96 Z1647 96),(R Z7024 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2433 112),Z3660⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6108 u11 11) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u53 Z1879 53),Z7157,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u118 Z2773 118),Z3881⟩,⟨⟨(R u119 (R u83 Z1193 83) 119),(R Z6452 u89 89),(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7345 u11 11) u75 75) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3101 u122 122),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5146,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z6536,Z1307,Z1307⟩,⟨Z2156,(R (R Z7375 u11 11) u75 75),Z2156,Z2156⟩,Z3147⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5599,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R Z6831 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R Z7697 u89 89),Z2332,Z2332⟩,Z3488⟩,⟨⟨Z654,Z5871,Z654,Z654⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7066 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2477 112),Z3735⟩,⟨⟨(R u83 Z1017 83),Z6180,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u118 Z1966 118),Z7230,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4761⟩⟩,⟨⟨⟨Z159,Z5211,Z159,Z159⟩,⟨Z1373,Z6606,Z1373,Z1373⟩,⟨Z2189,Z7504,Z2189,Z2189⟩,Z3234⟩,⟨⟨Z459,Z5644,Z459,Z459⟩,⟨(R u32 Z1576 32),(R Z6898 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z7802,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3555⟩,⟨⟨Z705,Z5992,Z705,Z705⟩,⟨Z1818,(R Z7092 u122 122),Z1818,Z1818⟩,(R u118 (R u113 Z2554 113) 118),Z3828⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z6260 u11 11) u75 75),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2016,(R (R Z7298 u11 11) u75 75),Z2016,Z2016⟩,(R (R Z2970 u50 50) u57 57),Z4926⟩⟩,⟨⟨⟨Z261,Z5265,Z261,Z261⟩,⟨(R u96 Z1450 96),Z6738,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),(R Z7543 u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3326⟩,⟨⟨Z496,Z5720,Z496,Z496⟩,⟨(R u32 Z1628 32),(R (R (R Z6929 u11 11) u75 75) u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2403 48),Z3617⟩,⟨⟨(R Z773 u75 75),Z6054,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1853,(R Z7134 u122 122),Z1853,Z1853⟩,Z2674,Z3863⟩,⟨⟨Z1142,Z6322,Z1142,Z1142⟩,⟨(R u112 Z2061 112),(R (R Z7319 u11 11) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3046 u115 115),Z5060⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5376,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1506,(R (R Z6771 u11 11) u75 75),Z1506,Z1506⟩,⟨(R u112 Z2280 112),Z7653,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3418⟩,⟨⟨(R Z590 u11 11),Z5788,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1651 96),(R Z7042 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2437 112),Z3672⟩,⟨⟨Z927,Z6132,Z927,Z927⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7176 u11 11) u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u118 Z2777 118),Z4124⟩,⟨⟨(R u32 Z1216 32),Z6459,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,(R (R (R Z7351 u11 11) u75 75) u89 89),Z2116,Z2116⟩,(R u53 Z3107 53),Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5160,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1324,(R Z6560 u122 122),Z1324,Z1324⟩,⟨Z2166,(R (R Z7382 u11 11) u75 75),Z2166,Z2166⟩,(R Z3155 u117 117)⟩,⟨⟨Z365,Z5603,Z365,Z365⟩,⟨(R u96 Z1547 96),Z6849,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R (R Z7709 u89 89) u122 122),Z2340,Z2340⟩,Z3496⟩,⟨⟨(R Z666 u69 69),Z5882,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1760,(R Z7071 u89 89),Z1760,Z1760⟩,(R u112 Z2481 112),Z3760⟩,⟨⟨(R u83 Z1022 83),(R Z6224 u122 122),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1972,(R Z7240 u89 89),Z1972,Z1972⟩,(R Z2866 u54 54),Z4831⟩⟩,⟨⟨⟨Z180,Z5236,Z180,Z180⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6664 u122 122),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2214 u11 11),Z7510,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u119 Z3252 119)⟩,⟨⟨Z478,Z5662,Z478,Z478⟩,⟨(R u32 Z1582 32),Z6910,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2363 48),Z3561⟩,⟨⟨Z720,Z6002,Z720,Z720⟩,⟨Z1822,Z7109,Z1822,Z1822⟩,Z2645,Z3832⟩,⟨⟨(R Z1119 u54 54),(R (R Z6268 u11 11) u75 75),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u119 Z2023 119),(R (R (R Z7304 u11 11) u75 75) u122 122),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3009,Z4981⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5280,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1466,(R Z6745 u122 122),Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z7554 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335⟩,⟨⟨Z501,Z5744,Z501,Z501⟩,⟨(R u32 Z1634 32),Z6947,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u48 Z2408 48),Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6078,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1866,(R Z7142 u122 122),Z1866,Z1866⟩,(R Z2678 u115 115),Z3873⟩,⟨⟨(R u83 Z1180 83),Z6354,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2071 112),(R (R Z7335 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3051 u115 115),Z5064⟩⟩,⟨⟨⟨Z300,Z5404,Z300,Z300⟩,⟨(R Z1513 u89 89),Z6784,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2295,Z7660,Z2295,Z2295⟩,Z3434⟩,⟨⟨(R Z614 u75 75),Z5816,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1655 96),(R Z7050 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2460 48),Z3680⟩,⟨⟨(R u83 Z967 83),Z6142,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1929,(R (R Z7181 u11 11) u75 75),Z1929,Z1929⟩,(R u118 (R Z2781 u117 117) 118),Z4512⟩,⟨⟨(R u96 Z1229 96),(R Z6482 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2128,(R (R Z7355 u11 11) u75 75),Z2128,Z2128⟩,Z3115,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5183,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1354 u89 89),Z6574,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2177,(R (R (R Z7395 u11 11) u75 75) u122 122),Z2177,Z2177⟩,Z3164⟩,⟨⟨Z380,Z5622,Z380,Z380⟩,⟨(R u96 Z1557 96),Z6857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,Z7734,Z2344,Z2344⟩,Z3515⟩,⟨⟨Z671,Z5954,Z671,Z671⟩,⟨Z1765,Z7076,Z1765,Z1765⟩,(R u112 Z2485 112),Z3764⟩,⟨⟨Z1041,(R (R Z6238 u11 11) u75 75),Z1041,Z1041⟩,⟨Z1999,Z7257,Z1999,Z1999⟩,(R u113 Z2930 113),Z4861⟩⟩,⟨⟨⟨Z186,Z5253,Z186,Z186⟩,⟨(R u32 Z1426 32),Z6719,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,Z7523,Z2226,Z2226⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5697,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z6917 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2377 112),Z3589⟩,⟨⟨Z739,(R Z6020 u122 122),Z739,Z739⟩,⟨Z1834,(R Z7115 u122 122),Z1834,Z1834⟩,(R (R Z2649 u50 50) u51 51),Z3849⟩,⟨⟨(R u118 Z1125 118),(R (R (R Z6284 u11 11) u75 75) u122 122),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2039 48),(R (R (R Z7309 u11 11) u75 75) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3025 u51 51) u57 57),Z5014⟩⟩,⟨⟨⟨Z287,Z5303,Z287,Z287⟩,⟨Z1483,Z6752,Z1483,Z1483⟩,⟨(R u48 Z2259 48),(R Z7636 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3376⟩,⟨⟨Z506,Z5760,Z506,Z506⟩,⟨(R u96 Z1643 96),Z7002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2428 112),Z3641⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6098,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1870,(R Z7149 u122 122),Z1870,Z1870⟩,(R u53 (R u49 Z2700 49) 53),Z3877⟩,⟨⟨(R u119 (R u83 Z1187 83) 119),Z6380,(R u119 (R u83 Z1187 83) 119),(R u119 (R u83 Z1187 83) 119)⟩,⟨Z2084,(R (R Z7341 u11 11) u75 75),Z2084,Z2084⟩,Z3067,Z5070⟩⟩,⟨⟨⟨Z310,Z5436,Z310,Z310⟩,⟨(R Z1518 u89 89),Z6819,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2313,Z7667,Z2313,Z2313⟩,Z3441⟩,⟨⟨Z621,Z5849,Z621,Z621⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7056 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2466 48),Z3701⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z6158 u122 122),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1951,(R (R Z7187 u11 11) u75 75),Z1951,Z1951⟩,(R u119 Z2821 119),Z4720⟩,⟨⟨(R u96 Z1238 96),Z6491,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,(R (R Z7363 u11 11) u75 75),Z2134,Z2134⟩,(R Z3128 u57 57),Z5137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22644 ok22644)
