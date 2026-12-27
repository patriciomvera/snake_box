import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s35048 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 3473693) (lf 8560090972305744085012) (lf 319503)) (node (lf 131403519221927) (lf 9372026936926361485336) (lf 131403519221927) (lf 131403519221927)) (node (lf 1486237360290627659) (lf 7896107283534492270646) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105553) (lf 97861232902177) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 9076545771971115532324) (lf 82209907429036952849072140)) (node (lf 134702859460787) (lf 9372062967922403770396) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448465) (lf 9372062994310682837068) (lf 14027448465) (lf 14027448465)) (node (lf 8523735119) (lf 1157562558757945448) (lf 8523735119) (lf 8523735119))) (node (node (lf 981886983952629915) (lf 3449251) (lf 9224281855247157641254) (lf 981886983952629915)) (node (lf 67623924883483) (lf 9150368779262130241576) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038163) (lf 909805195020738574) (lf 14967038163) (lf 14967038163)) (node (lf 136905775538391) (lf 9076680866765797359628) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11678318759) (lf 9372080975723843518480) (lf 1071964470836248644) (lf 11678318759)) (node (lf 516145) (lf 8043618180232095678508) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 801730896981164065) (lf 8389369941) (lf 8389369941)) (node (lf 139105067049149) (lf 9002776797980024717326) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1269903) (lf 3424553) (lf 7748371185964799000602) (lf 1269903)) (node (lf 3288719405) (lf 9150296715071022415900) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 9298140897932261146678) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 945863682545041476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243039678521868309) (lf 3227987) (lf 882795691616272420) (lf 1243039678521868309)) (node (lf 65424633258023) (lf 7822194193255813709854) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 9372063002007264231514) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161131920359472) (lf 639588117598289932) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6936696433977169445004) (lf 3408255) (lf 9076599818465178959914) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 7896107275837910876200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 747686058761961492) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393817) (lf 6272559595874242691086) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 128105521160359) (lf 9371648634557661675544) (lf 1126030756914511942) (lf 128105521160359)) (node (lf 1548473) (lf 8043735273822407524396) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 1098968476816801825) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 9224254820455253835790) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10537279629) (lf 3195187) (lf 7453250302382673575962) (lf 10537279629)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556239) (lf 8043708259921224646714) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117024664621449384) (lf 141302814277702) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14429905055) (lf 3473761) (lf 9076743930354720194596) (lf 14429905055)) (node (lf 135802505322663) (lf 6863008537417445982238) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 747674506507853836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 693631313126834188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14966579355) (lf 8855121781696298680336) (lf 8560199070791429079082) (lf 14966579355)) (node (lf 12685107373) (lf 8855401018067335692328) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 747686059164614682) (lf 67626341195803) (lf 67626341195803)) (node (lf 8523849851) (lf 8559982882616152113166) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550774955) (lf 7895963151853741735960) (lf 12550774955) (lf 12550774955)) (node (lf 117111747322053) (lf 9150666020136072118318) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 945847192018108454) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 9076743918260092289038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863553039) (lf 3375425) (lf 1107970178647900186) (lf 43433863553039)) (node (lf 133053390700723) (lf 8043618171436002656284) (lf 133053390700723) (lf 133053390700723)) (node (lf 1071978771065200782) (lf 8855365006862502707272) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16980517037) (lf 1157555959674814538) (lf 16980517037) (lf 16980517037))) (node (node (lf 32437673631771) (lf 3506545) (lf 7453367402570055188518) (lf 32437673631771)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406036) (lf 1098966829160628236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 7453250294686092181516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 160532187643941) (lf 7822131135164449013776) (lf 882803388197666866) (lf 160532187643941)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 909811795781828634) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663513306) (lf 6272640660667535507470) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 11879686285) (lf 7896026202248525037592) (lf 11879686285) (lf 11879686285)) (node (lf 57729796874309) (lf 9150512901047276126260) (lf 57729796874309) (lf 57729796874309)) (node (lf 729121) (lf 1157540564364312618) (lf 729121) (lf 729121)) (node (lf 3178773) (lf 6272640663966070390804) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 13490135185) (lf 3408159) (lf 909808493555925012) (lf 13490135185)) (node (lf 131403384971431) (lf 6346391615862070296604) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698537163) (lf 7822347328837284118582) (lf 14698537163) (lf 14698537163)) (node (lf 1982692) (lf 1157540564901183538) (lf 1982692) (lf 1982692))) (node (node (lf 11879456911) (lf 3244363) (lf 7453250307880231714852) (lf 11879456911)) (node (lf 101716973625493) (lf 6862945487022662680606) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 9372062995410194464846) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 1108019656671526945) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237069845) (lf 3187075) (lf 9224317884044176670758) (lf 51129237069845)) (node (lf 103916399648923) (lf 7822230227550390878248) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1157540562485264398) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 1071933684510670860) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112241189) (lf 6420169582758764707864) (lf 1044946171204288582) (lf 57727112241189)) (node (lf 499745) (lf 7896107278036934131756) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 882795691481792545) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 801718803695550478) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1663131) (lf 3162411) (lf 7231871359099246788634) (lf 1663131)) (node (lf 3288703017) (lf 8043537106642709839900) (lf 3288703017) (lf 3288703017)) (node (lf 13758980237) (lf 9372026953419035902006) (lf 13758980237) (lf 13758980237)) (node (lf 1621361844068098120) (lf 1157555959272161348) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 99516339658901) (lf 3391829) (lf 945846087204782116) (lf 99516339658901)) (node (lf 12416639155) (lf 6641611579735509680158) (lf 12416639155) (lf 12416639155)) (node (lf 133055538446547) (lf 9372081032898448162936) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577896691) (lf 8781289767206029213708) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414157133615890572) (lf 3539327) (lf 7748515309948968140842) (lf 8117414157133615890572)) (node (lf 1548349) (lf 7822338313941447966760) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 81368558346260) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950943288) (lf 7748299121773691174926) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416524453) (lf 6641539518842936737816) (lf 9002956974950468698186) (lf 12416524453)) (node (lf 1515697) (lf 8855419034664868462636) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1125990074983677985) (lf 6376087583) (lf 6376087583)) (node (lf 1056893) (lf 1071934784022298638) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13758603405) (lf 3326259) (lf 9002776804577094483994) (lf 13758603405)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 61029271330831) (lf 9371909862027747311674) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150666052578913616040) (lf 134151224066118) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14362787998) (lf 3178857) (lf 765703200816054310) (lf 14362787998)) (node (lf 1515577) (lf 7527109338470707314718) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 765700456734605324) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768852) (lf 738667309400621068) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1318945) (lf 6420169578360718196752) (lf 9224281857446180896810) (lf 1318945)) (node (lf 12685058205) (lf 9150666016837537234984) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 1157518573057687578) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731871803) (lf 9224065669270903930894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33538124898341) (lf 6862963498122637312024) (lf 33538124898341) (lf 33538124898341)) (node (lf 116561924391109) (lf 7379517383576880857140) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 801734195516096545) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 9224416950041839468558) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13892722831) (lf 3506497) (lf 8781559990880253329434) (lf 13892722831)) (node (lf 64324987412517) (lf 9371783744745506291740) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 8855392028460266979400) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 1157562556744679498) (lf 16980222125) (lf 16980222125))) (node (node (lf 1270046982769180699) (lf 3277173) (lf 909818389160575014) (lf 1270046982769180699)) (node (lf 16711622837) (lf 8855419026968287068190) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1157509776159227918) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 9224137725765430362124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 6420241635954756255760) (lf 945853783786176562) (lf 125906229502117)) (node (lf 12819325111) (lf 8043591158634331406380) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1044923634571608090) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052310303523002) (lf 8560036925811680657422) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 12684992653) (lf 8043618169236979400728) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035269) (lf 9371909858729212428340) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827037) (lf 1157555957527330858) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 7748380189865518874644) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 13423018128) (lf 3522847) (lf 9002920916466635718676) (lf 13423018128)) (node (lf 131403384938639) (lf 6862900449926877265948) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 8855392018564662329398) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241445) (lf 1157559256599134258) (lf 15638241445) (lf 15638241445))) (node (node (lf 14027202705) (lf 3457357) (lf 9002776810074652622884) (lf 14027202705)) (node (lf 134702322458773) (lf 8043537107742221467678) (lf 134702322458773) (lf 134702322458773)) (node (lf 50033618231379) (lf 9372026969911710318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654084812974) (lf 1126035157578367094) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 9224471006431507546150) (lf 85837127663781805736280084)) (node (lf 105015911276715) (lf 7379517376979811090472) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 1098956382188871694) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 8560199054298754662412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10920940896786848227366) (lf 7526974227183351070744) (lf 1126010965704917062) (lf 10920940896786848227366)) (node (lf 401441) (lf 7896125292435443646508) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 141298250596388) (lf 14832853149) (lf 14832853149)) (node (lf 69826975227999) (lf 8781451897892126474254) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 24740957921293) (lf 3309867) (lf 8560036932408750424090) (lf 24740957921293)) (node (lf 7583703081) (lf 6862963500321660567580) (lf 7583703081) (lf 7583703081)) (node (lf 13758931085) (lf 7896107285733515526202) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899593) (lf 1157560357318737988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 98966516727957) (lf 3424599) (lf 1107975676206039076) (lf 98966516727957)) (node (lf 16577405111) (lf 7822203200455068467230) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045651) (lf 141303619682337) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846348531) (lf 5682263784414951669772) (lf 16846348531) (lf 16846348531))) (node (node (lf 52231030431771) (lf 6420151563962208682000) (lf 909820588183830570) (lf 52231030431771)) (node (lf 8389107771) (lf 8855364989270316662824) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 1157540562887917588) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554793) (lf 6051225688587089690638) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637881001) (lf 7600770210677578252312) (lf 9076870052035007725642) (lf 15637881001)) (node (lf 2105521) (lf 9372080991117006307372) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 801732003941990438) (lf 8523604047) (lf 8523604047)) (node (lf 2105597) (lf 7748542316153569624078) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112711552868493) (lf 3424567) (lf 7453286331179692605466) (lf 112711552868493)) (node (lf 168229171806259) (lf 9150395794262824747036) (lf 168229171806259) (lf 168229171806259)) (node (lf 131405666967755) (lf 9371927876426256826426) (lf 131405666967755) (lf 131405666967755)) (node (lf 1007691) (lf 137447141326881) (lf 1007691) (lf 1007691))) (node (node (lf 10330573028833030774804) (lf 3342697) (lf 8781415882289246978086) (lf 10330573028833030774804)) (node (lf 8120639543) (lf 8043618172535514284062) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 882782501436162060) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 747674508655378444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270353) (lf 6198817656675055681552) (lf 8781695107665167712298) (lf 270353)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 882794047985975322) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140467) (lf 738668408912248846) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97318390292645) (lf 6862999526919656341528) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834058006599) (lf 7896044232040197341236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056863) (lf 1157532867782803498) (lf 1056863) (lf 1056863)) (node (lf 3293453) (lf 9076897040647423164430) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11745353871) (lf 3195205) (lf 8781596019677272358938) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 8043708243428550230044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965261) (lf 9150548940839411433544) (lf 7583965261) (lf 7583965261)) (node (lf 138554572898476) (lf 1157559258746617938) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10671595675) (lf 3211639) (lf 1098969576328708134) (lf 10671595675)) (node (lf 1531963) (lf 9372026940224896368670) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 765690004797399054) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 7748434228663000907788) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125356406538405) (lf 7527055287578597376016) (lf 7748542335944778924082) (lf 125356406538405)) (node (lf 12819292335) (lf 7379517379178834346028) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1157559254988521498) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025499227619388) (lf 9224119712466432475150) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 61026049810471) (lf 8043681219631762702360) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638077641) (lf 9372080995515052818484) (lf 15638077641) (lf 15638077641)) (node (lf 1826977) (lf 1107978974740693025) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 7231889370199221420052) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1171597) (lf 3260709) (lf 6125057707475405668378) (lf 1171597)) (node (lf 8781442908838841073806) (lf 7822131141761518780444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249052440094493458444) (lf 8855401025763917086774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443547845) (lf 141300398080068) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 3440975) (lf 801730898323456036) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 6862963501421172195358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 185823505596499) (lf 9372026971011221946454) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974385) (lf 6124958620587021942796) (lf 1974385) (lf 1974385))) (node (node (lf 103914386186389) (lf 3506557) (lf 7748434245155675324458) (lf 103914386186389)) (node (lf 138001260109995) (lf 7379535391378320605224) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 1157562552718147598) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371592886) (lf 9076743917160580661260) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 128104447402149) (lf 8043483061248158040088) (lf 1071984262045827142) (lf 128104447402149)) (node (lf 1564857) (lf 8043708252224643252268) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 1044925280483049505) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711701987074490430) (lf 882783596988366862) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1206988891270283277) (lf 3522861) (lf 9224119719063502241818) (lf 1206988891270283277)) (node (lf 11879702673) (lf 7895981168451274506268) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139655) (lf 7822338323837052616762) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 111059332055110) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 116560313417877) (lf 3318163) (lf 8781559996377811468324) (lf 116560313417877)) (node (lf 12282388647) (lf 7600869293167915466782) (lf 12282388647) (lf 12282388647)) (node (lf 64327403610181) (lf 666609719321985036) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 666609715362562060) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572614550798350) (lf 7600743184681767469072) (lf 1098971775351963690) (lf 86441664369572614550798350)) (node (lf 4094009373) (lf 9150539916047970631720) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 1157559254585868308) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812229816) (lf 7231817309306648477710) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959791659) (lf 9150296712871999160344) (lf 9224471030620763357266) (lf 3959791659)) (node (lf 46734412161093) (lf 7600959373956556062766) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 141298384814118) (lf 14967070927) (lf 14967070927)) (node (lf 3219847) (lf 9076707889463073259534) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2080514063) (lf 3506491) (lf 945840589646643226) (lf 2080514063)) (node (lf 102266796671155) (lf 7379535384781250838556) (lf 102266796671155) (lf 102266796671155)) (node (lf 1071978771065200842) (lf 9372062984415078187066) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980517093) (lf 945866977925742625) (lf 16980517093) (lf 16980517093))) (node (node (lf 1777817) (lf 3408241) (lf 801731997835083814) (lf 1777817)) (node (lf 3825541145) (lf 9371783745845017919518) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206549) (lf 141296639983628) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 9076545758776975998988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319057) (lf 6862900443329807499280) (lf 9224443987032766529578) (lf 1319057)) (node (lf 8523341883) (lf 9371729710346070769708) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 84671052955674) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 8781388847497343172622) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12684992683) (lf 7896017195049270280216) (lf 12684992683) (lf 12684992683)) (node (lf 1468220762757857351) (lf 9371846808334429126708) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056861) (lf 141298653249578) (lf 1056861) (lf 1056861)) (node (lf 3440913) (lf 6272586620770541846548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1187857) (lf 3342661) (lf 747687702794911780) (lf 1187857)) (node (lf 101716973740181) (lf 9150566931048665137180) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965201) (lf 9372081006510169096264) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 1071984262045827105) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073885339) (lf 3342711) (lf 8560199068592405823526) (lf 120409073885339)) (node (lf 67624193450011) (lf 7379481348182792060968) (lf 67624193450011) (lf 67624193450011)) (node (lf 12618104422856315822150) (lf 882794047180668942) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1684415537923153974) (lf 9076599801972504543244) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 3691323431) (lf 7822338300747308433424) (lf 9076707909254282559538) (lf 3691323431)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 1157562553523453978) (lf 6241869901) (lf 6241869901)) (node (lf 16980599029) (lf 7453250295785603809294) (lf 16980599029) (lf 16980599029))) (node (node (lf 91277957943849737030778894) (lf 7896161310237346398232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 50033081294923) (lf 7896044233139708969014) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 1157562554597195818) (lf 1810593) (lf 1810593)) (node (lf 3293467) (lf 8781415872393642328084) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 581647) (lf 3490077) (lf 8781532965983954173972) (lf 581647)) (node (lf 131403519221903) (lf 9372062965723380514840) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410416455883) (lf 8043681236124437119030) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 97867339972658) (lf 1712289) (lf 1712289))) (node (node (lf 10035389090458612408334) (lf 3457353) (lf 6567806592340562624548) (lf 10035389090458612408334)) (node (lf 99517816152213) (lf 9372080982320913285148) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 9372081008709192351820) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 1157559260625666158) (lf 8523735087) (lf 8523735087))) (node (node (lf 1286173) (lf 3473785) (lf 8560235097389424853030) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 6715425583125804515368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577650899) (lf 909815644944941070) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538359) (lf 909804095509413900) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12215189671) (lf 5829873772398985314328) (lf 1098986069003124804) (lf 12215189671)) (node (lf 516129) (lf 8855274919476792344620) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 801730904430362660) (lf 6241820701) (lf 6241820701)) (node (lf 16980549821) (lf 9076563774274997141518) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1400975) (lf 3457321) (lf 9224110711864247484442) (lf 1400975)) (node (lf 3288719401) (lf 9297870667660967264284) (lf 3288719401) (lf 3288719401)) (node (lf 13758980293) (lf 9371927874227233570870) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642281) (lf 1157540566109143108) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645553180693) (lf 3277139) (lf 7453367401470543560740) (lf 10182981059645553180693)) (node (lf 11437260579666835947558) (lf 7895981169550786134046) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 119861130461395) (lf 9372081016405773746266) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194345) (lf 7453124193896525578252) (lf 16175194345) (lf 16175194345))) (node (node (lf 8117288054694580748428) (lf 3441023) (lf 9224173771055123808298) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 8043681228427855724584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885015) (lf 765693303332282388) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393785) (lf 6567707501054132387854) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15637749927) (lf 6198817661073102192664) (lf 1108019656671526982) (lf 15637749927)) (node (lf 1548465) (lf 9371900847131911159852) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 1157559255659610148) (lf 6376087639) (lf 6376087639)) (node (lf 9445881518900173848766) (lf 909805195021041678) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11611021453) (lf 3227955) (lf 7748398207562563272730) (lf 11611021453)) (node (lf 11879653521) (lf 7527055294175667142684) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330887) (lf 8043735281518988918842) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080992018976014504) (lf 130849266253857) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12215107736) (lf 3490145) (lf 9224317882944665042980) (lf 12215107736)) (node (lf 16577454263) (lf 8043600158137004769310) (lf 16577454263) (lf 16577454263)) (node (lf 102762974726248130400518164) (lf 747686058225090572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867061) (lf 6125057699778824273932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819095695) (lf 9150269686876188377104) (lf 8781559999676346351658) (lf 12819095695)) (node (lf 12685107357) (lf 9150548923247225389096) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 1157516374034399258) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979483) (lf 8781343811501069385742) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12550791339) (lf 9371702677753190219800) (lf 12550791339) (lf 12550791339)) (node (lf 125908377215173) (lf 9372026949020989390894) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 1157555957258895398) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 9224317870850037137422) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43433863667727) (lf 3408193) (lf 1125984577425817626) (lf 43433863667727)) (node (lf 1482805) (lf 8855274910680699322396) (lf 1482805) (lf 1482805)) (node (lf 1071978770998050958) (lf 9150512912042392404040) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16174915757) (lf 1157559258209747018) (lf 16174915757) (lf 16174915757))) (node (node (lf 50029859676187) (lf 3539313) (lf 7748515307749944885286) (lf 50029859676187)) (node (lf 12416639129) (lf 8043708244528061857822) (lf 12416639129) (lf 12416639129)) (node (lf 9002984002601856041108) (lf 1157559254048997388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618513108) (lf 8560054939110678544396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 160532187676709) (lf 7895918111459421437968) (lf 7453367409167124955186) (lf 160532187676709)) (node (lf 8523341871) (lf 7600869300864496861228) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 1157536165243994138) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663513274) (lf 7231871352502177021966) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 103915460010125) (lf 8043600154838469885976) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101460473106039095364) (lf 9371900851529957670964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1056849) (lf 1044928579017981985) (lf 1056849) (lf 1056849)) (node (lf 3227925) (lf 7231871355800711905300) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 13490266257) (lf 3440927) (lf 1071938082557181972) (lf 13490266257)) (node (lf 131404458746027) (lf 6420178592157042720796) (lf 131404458746027) (lf 131404458746027)) (node (lf 119860593524939) (lf 7896134305132256542774) (lf 119860593524939) (lf 119860593524939)) (node (lf 1908965) (lf 1044932977064558625) (lf 1908965) (lf 1908965))) (node (node (lf 14026940559) (lf 3293515) (lf 7748398213060121411620) (lf 14026940559)) (node (lf 134702591025301) (lf 7379454321087469649950) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 9372081009808703979598) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 1157560360539963508) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 33537051025421) (lf 3219847) (lf 9003056034351061729318) (lf 33537051025421)) (node (lf 138001394393267) (lf 8043591156435308150824) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 1157552657113350158) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 1098955282677547020) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727649128485) (lf 6641530511643681980440) (lf 1071967769371164742) (lf 57727649128485)) (node (lf 466993) (lf 8043681230626878980140) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 882795697723179044) (lf 14832853205) (lf 14832853205)) (node (lf 2089087) (lf 7453286324582622838798) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1663147) (lf 3195179) (lf 747682205236772890) (lf 1663147)) (node (lf 3288702993) (lf 9150341751067296202780) (lf 3288702993) (lf 3288702993)) (node (lf 14027432133) (lf 9298276005921082507318) (lf 14027432133) (lf 14027432133)) (node (lf 1621357445551554600) (lf 1098986069003108385) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117108525703317) (lf 3424597) (lf 1044925280483328036) (lf 117108525703317)) (node (lf 135802102669491) (lf 6862972508620426952734) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 88520082333708) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 9002650696090946486284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 5756068777307456864272) (lf 8781532978078582079530) (lf 1302559)) (node (lf 4094124085) (lf 7896125290236420390952) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 88520618721300) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 9002677718788222386190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 128105521160357) (lf 6862900447727854010392) (lf 9224317903835385970762) (lf 128105521160357)) (node (lf 1515681) (lf 9371927868729675431980) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 765703198936973345) (lf 6376054863) (lf 6376054863)) (node (lf 1056889) (lf 1098956382189174798) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13758734477) (lf 3391797) (lf 9076563780872066908186) (lf 13758734477)) (node (lf 32439284441139) (lf 7527082315773431414812) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 8855419042361449857082) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1007727) (lf 134149076582470) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 3211625) (lf 7453250308979743342630) (lf 1253401)) (node (lf 3825655861) (lf 7600896314765679738910) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 801729253753634828) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675405039931916340) (lf 7453223273088327909388) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270367) (lf 6862891436130552741904) (lf 8781596028473365381162) (lf 270367)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 801729254693158938) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8523833403) (lf 6125057700878335901710) (lf 8523833403) (lf 8523833403))) (node (node (lf 24741897609229) (lf 7822194189957278826520) (lf 24741897609229) (lf 24741897609229)) (node (lf 125358017413317) (lf 9371765743541136310324) (lf 125358017413317) (lf 125358017413317)) (node (lf 778333) (lf 801734202965245994) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 9003083042754686468110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 96217938927759) (lf 3522881) (lf 9002920919765170602010) (lf 96217938927759)) (node (lf 64324987412501) (lf 7822338307344378200092) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965263) (lf 9150539933640156676168) (lf 7583965263) (lf 7583965263)) (node (lf 138554573095116) (lf 1157552661676752978) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1270064574955225115) (lf 3309941) (lf 945847186716409894) (lf 1270064574955225115)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 738678859104550926) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040562678857908) (lf 7231925394598193938444) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 98967590600869) (lf 6641602564839673528336) (lf 1071954575231598642) (lf 98967590600869)) (node (lf 12819325103) (lf 8855247897879028072492) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1157552657918656538) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 8781397854696597929998) (lf 2072701) (lf 2072701))) (node (node (lf 6936768500368374268044) (lf 9371783742546483036184) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 9371927873127721943092) (lf 14027399365) (lf 14027399365)) (node (lf 1827033) (lf 1098971775351734305) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 8560036929110215540756) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13423149200) (lf 3178789) (lf 9076707892761608142868) (lf 13423149200)) (node (lf 131404458745999) (lf 7379409283991684235292) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 9150539923744552026166) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007269) (lf 1107983372787269665) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252850316) (lf 3490125) (lf 9076563786369625047076) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 9297915704756752678942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1522266157846528083) (lf 9372062998708729348180) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 131957436039342) (lf 5460875833932270125068) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 85837127663781805736280076) (lf 3416479) (lf 7231925411090868355114) (lf 85837127663781805736280076)) (node (lf 138001528610995) (lf 7896026211044618059816) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 1098966829294845966) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371822294) (lf 8781559983183671934988) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10920940896786848227364) (lf 7600761203478323494936) (lf 1071972167417741382) (lf 10920940896786848227364)) (node (lf 1056817) (lf 8043699245025388494892) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 1157536165915082788) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 9002812826777043746830) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 42333143965709) (lf 3391789) (lf 8781397861293667696666) (lf 42333143965709)) (node (lf 7583703057) (lf 7379472334386467536924) (lf 7583703057) (lf 7583703057)) (node (lf 14832738445) (lf 8043681238323460374586) (lf 14832738445) (lf 14832738445)) (node (lf 136904835899561) (lf 1157562556342026308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 116558702772373) (lf 3359067) (lf 1125990074983956516) (lf 116558702772373)) (node (lf 105015642841255) (lf 8043564129339985739806) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158341) (lf 134151224172660) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 6124985642184786214924) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551816850933027127310) (lf 6641512492847125954576) (lf 945849385739665450) (lf 10551816850933027127310)) (node (lf 4094074925) (lf 9150512894450206359592) (lf 4094074925) (lf 4094074925)) (node (lf 9150562459341049888920) (lf 1044916484390002708) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775456473) (lf 6125012664882062114830) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8560118009301034123428) (lf 7822131139562495524888) (lf 9224444004624952574026) (lf 8560118009301034123428)) (node (lf 2105505) (lf 7822239238048180518958) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 882796790993436705) (lf 6375989279) (lf 6375989279)) (node (lf 2105593) (lf 8560199055398266290190) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552966797) (lf 3506487) (lf 882790194058133530) (lf 112711552966797)) (node (lf 102816619602099) (lf 6863008536317934354460) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300559) (lf 9150666026733141884986) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007659) (lf 137449758998598) (lf 1007659) (lf 1007659))) (node (node (lf 1261056277933719577) (lf 3506539) (lf 9002776811174164250662) (lf 1261056277933719577)) (node (lf 3825639465) (lf 8855274911780210950174) (lf 3825639465) (lf 3825639465)) (node (lf 119311307415701) (lf 1157532865769537548) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 7453232280287582666764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1319071) (lf 6346391609265000529936) (lf 9003056036550084984874) (lf 1319071)) (node (lf 4228341815) (lf 7527055302971760164908) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 882790198017556506) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140443) (lf 7453223274187839537166) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 11879686315) (lf 7379508360984463310872) (lf 11879686315) (lf 11879686315)) (node (lf 5302198343) (lf 8043618184630142189620) (lf 5302198343) (lf 5302198343)) (node (lf 778273) (lf 93463186325537) (lf 778273) (lf 778273)) (node (lf 3326221) (lf 9224470993237368012814) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13892837519) (lf 3227973) (lf 9224443978236673507354) (lf 13892837519)) (node (lf 93091568025198314593337364) (lf 8043735265026314502172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 9372026963314640552008) (lf 5436448785) (lf 5436448785)) (node (lf 138553767592108) (lf 1157560358258262098) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 102815008792731) (lf 3252619) (lf 1107976775717666854) (lf 102815008792731)) (node (lf 67624059232283) (lf 9372062969021915398174) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 765700456868823054) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 8560090967907697573900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125356406571173) (lf 9371765723749927010320) (lf 8560199075189475590194) (lf 125356406571173)) (node (lf 12819292319) (lf 7527091331768779194412) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1107974029354909722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 6567806580245934718990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 61026049810447) (lf 9371846792941266337816) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638143177) (lf 7379535399074901999670) (lf 15638143177) (lf 15638143177)) (node (lf 1810649) (lf 1157560355573907498) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 765693305211404308) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1269901) (lf 3309861) (lf 6272631660065350516762) (lf 1269901)) (node (lf 8781505959783715651726) (lf 7895918118056491204636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493409292) (lf 9298122883533751631926) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16443547813) (lf 909834881834975265) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 3457359) (lf 7453286336677250744356) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 7379472335485979164702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410953392339) (lf 9372062999808240975958) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209296) (lf 6272532573176966791180) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 121506572230805) (lf 3539325) (lf 8560090984400371990570) (lf 121506572230805)) (node (lf 138001260109979) (lf 8043618178033072422952) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 725164212334313492) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 9224317869750525509644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11879653543) (lf 8855139800492854706200) (lf 1099005860212703302) (lf 11879653543)) (node (lf 1564849) (lf 8855364991469339918380) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 1157552658589745188) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889967) (lf 7453367389375915655182) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1207006483456327693) (lf 3457327) (lf 6567806586843004485658) (lf 1207006483456327693)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534087) (lf 7896125300132025040954) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789159081) (lf 141300800766022) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282224793) (lf 3375457) (lf 9002920925262728740900) (lf 12282224793)) (node (lf 135801968418983) (lf 7822230222052832739358) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 1157506477490077708) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 7453151215494289850380) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613844549646) (lf 7822104113566684741648) (lf 1107978974740922410) (lf 10551960982613844549646)) (node (lf 8389107757) (lf 9298113868637915480104) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 1157560354097512468) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302006923448) (lf 693632412638461966) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1342104577880981547) (lf 9297870665461944008728) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 178125984563269) (lf 8855337970971087274030) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 909818389160312865) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 9224281842053018107918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5301739535) (lf 3522875) (lf 1044919782925189146) (lf 5301739535)) (node (lf 1089973376620331187) (lf 7527109337371195686940) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999913480378728590) (lf 9372080998813587701818) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175112397) (lf 1157540566511796298) (lf 16175112397) (lf 16175112397))) (node (node (lf 12416393365) (lf 3441009) (lf 7453286337776762372134) (lf 12416393365)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 909815644810723340) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 6567806579146423091212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 7379409277394614468624) (lf 9076897056040585953322) (lf 1351717)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 141297579507738) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857147) (lf 9002749776382260445198) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 11611234445) (lf 9371756720948718764056) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 909820588183601185) (lf 761889) (lf 761889)) (node (lf 3457297) (lf 7453178241490100633620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 26939175854093) (lf 3211591) (lf 7453232293481722200100) (lf 26939175854093)) (node (lf 134702591025331) (lf 9298140883638609985564) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448525) (lf 8043735291414593568844) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 1157555961688080488) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12550660251) (lf 3375481) (lf 8781559997477323096102) (lf 12550660251)) (node (lf 32439015923739) (lf 7527055300772736909352) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415315) (lf 78070023462926) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684412239320891446) (lf 882782497476739084) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 3691372583) (lf 9150503874056812068880) (lf 9224281861844227407922) (lf 3691372583)) (node (lf 17114325151) (lf 7379535393577343860780) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 1157516374705487908) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 7748398200965493506062) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97318524510375) (lf 9371900836136794882072) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 8043618185729653817398) (lf 5302231115) (lf 5302231115)) (node (lf 1777873) (lf 882803388063301665) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 9002776801278559600660) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 581671) (lf 3522845) (lf 9076680871163843870740) (lf 581671)) (node (lf 105015105904807) (lf 9372080980121890029592) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893214411) (lf 9371846809433940754486) (lf 13893214411) (lf 13893214411)) (node (lf 9445732885817342951584) (lf 909824992068845618) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10035389090458612408332) (lf 3490121) (lf 7231889378995314442276) (lf 10035389090458612408332)) (node (lf 134702322573477) (lf 6346436652957855711262) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 9150666037728258162766) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 1157560360137310318) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15944730714125) (lf 3506553) (lf 9002956955159259398182) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 7379508369780556333096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577716439) (lf 909805198712061966) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672215) (lf 945832893065248780) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12215238823) (lf 6198808653873847435288) (lf 1126007667170000964) (lf 12215238823)) (node (lf 499769) (lf 9371783753541599313964) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 801730902282879012) (lf 8389369933) (lf 8389369933)) (node (lf 139104664395965) (lf 9224137726864941989902) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1663119) (lf 3506473) (lf 6272640667264605274138) (lf 1663119)) (node (lf 3288719377) (lf 9371657643955939688476) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 9150666024534118629430) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129453998121) (lf 1157552660737228868) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243039680132481045) (lf 3293523) (lf 7748515306650433257508) (lf 1243039680132481045)) (node (lf 11437512784544570728486) (lf 8043555122140730982430) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 133055269994707) (lf 9372063014101892137072) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194321) (lf 7748272099076415275020) (lf 16175194321) (lf 16175194321))) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 882798990151155754) (lf 8117414157133615939732)) (node (lf 9224218816401005428890) (lf 9371846801737359360040) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384921) (lf 1157522970701611028) (lf 14564384921) (lf 14564384921)) (node (lf 66528306077753) (lf 666610814874189838) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11879653541) (lf 6346391613663047041048) (lf 1126034055449444422) (lf 11879653541)) (node (lf 1548449) (lf 8043744281021662281772) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 1107975676205760545) (lf 6376087631) (lf 6376087631)) (node (lf 2105473) (lf 945833992576876558) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13758505101) (lf 3277107) (lf 8560054946807259938842) (lf 13758505101)) (node (lf 16174686377) (lf 7600842270470639566876) (lf 16174686377) (lf 16174686377)) (node (lf 52232104501263) (lf 9371900854828492554298) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117020815994978472) (lf 130852689133638) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14362591384) (lf 3514795) (lf 6567806593440074252326) (lf 14362591384)) (node (lf 16577388711) (lf 9371765731446508404766) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530437) (lf 747674512614801420) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305913909) (lf 6272631652368769122316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14966579343) (lf 9297843639466133225488) (lf 9002920928561263624234) (lf 14966579343)) (node (lf 16980091067) (lf 9371909852132142661672) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 765696601867165722) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979451) (lf 9002704740385986658318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102266259734699) (lf 6641602569237720039448) (lf 102266259734699) (lf 102266259734699)) (node (lf 125908377247941) (lf 9372080992216517935150) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 1098969579348983846) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 8781695092272004923406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10671497359) (lf 3440961) (lf 7748542322750639390746) (lf 10671497359)) (node (lf 31339638579237) (lf 9150422815860589019164) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 9371873840927309676616) (lf 1712209) (lf 1712209)) (node (lf 16980418765) (lf 1157560357721391178) (lf 16980418765) (lf 16980418765))) (node (node (lf 50031738724379) (lf 3178869) (lf 9002893904764476096550) (lf 50031738724379)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 1125988426924900364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513076) (lf 8781415867995595816972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 7748515314347014651954) (lf 99517413531813)) (node (lf 8523341855) (lf 7822230229749414133804) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 945844442769276954) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663316666) (lf 7453232281387094294542) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12684992677) (lf 9371765728147973521432) (lf 12684992677) (lf 12684992677)) (node (lf 12101532535098593321030) (lf 8043744285419708792884) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 663585) (lf 1157552658992398378) (lf 663585) (lf 663585)) (node (lf 3277077) (lf 747678906701889556) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 13490266265) (lf 3473695) (lf 1098959680724058132) (lf 13490266265)) (node (lf 131403384971407) (lf 6641539521041959993372) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 9150512902146787754038) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 1157552659529269298) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879456909) (lf 3375437) (lf 8560054952304818077732) (lf 11879456909)) (node (lf 103915996881045) (lf 7600815249972386922526) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 9150548947436481200212) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 1126034055449444385) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237069837) (lf 3244411) (lf 9076843010646034153510) (lf 51129237069837)) (node (lf 138001394393259) (lf 9371756729744811786280) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401673) (lf 1071934784021995534) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 1107962482066505740) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999397) (lf 6862891440528599253016) (lf 1098989367538040902) (lf 57728185999397)) (node (lf 466977) (lf 9371846803936382615596) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 1157532867380150308) (lf 14832853197) (lf 14832853197)) (node (lf 69827243728991) (lf 7748434229762512535566) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 909820593553129612) (lf 3244331) (lf 7453232287984164061210) (lf 909820593553129612)) (node (lf 7583703085) (lf 6641602571436743295004) (lf 7583703085) (lf 7583703085)) (node (lf 14027432077) (lf 9372062982216054931510) (lf 14027432077) (lf 14027432077)) (node (lf 1621361843598065704) (lf 1157559257807093828) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 117110136316053) (lf 3539285) (lf 1071946878650204196) (lf 117110136316053)) (node (lf 12416639143) (lf 7379481342685233922078) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 88521021857818) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 9076437672385918910476) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696870927) (lf 5829855753602429288464) (lf 9002893906963499352106) (lf 34636696870927)) (node (lf 4094124077) (lf 8043699242826365239336) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 141297176854548) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445145505848) (lf 9076464695083194810382) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15637749925) (lf 7379409281792660979736) (lf 9003056054142271029322) (lf 15637749925)) (node (lf 2105529) (lf 9372026947921477763116) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 765703206922960934) (lf 8523604055) (lf 8523604055)) (node (lf 1056881) (lf 1107963581578133518) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95118293082253) (lf 3424565) (lf 9224137733462011756570) (lf 95118293082253)) (node (lf 168228903354419) (lf 7600869292068403839004) (lf 168228903354419) (lf 168228903354419)) (node (lf 100949364644900102929465358) (lf 9150566947541339553850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 141303619682374) (lf 909387) (lf 909387))) (node (node (lf 1261038684137005076) (lf 3260777) (lf 7748398214159633039398) (lf 1261038684137005076)) (node (lf 3825655849) (lf 7822257243650597011486) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 882782497342234636) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955171892) (lf 6272640659568023879692) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270365) (lf 7600761199080276983824) (lf 9002956957358282653738) (lf 270365)) (node (lf 12684992669) (lf 9372062974519473537064) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 1157522971104264218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 6272631653468280750094) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11068316686594672508940) (lf 7895981166252251250712) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 125358554284229) (lf 7379535397975390371892) (lf 125358554284229) (lf 125358554284229)) (node (lf 778329) (lf 1157522972178006058) (lf 778329) (lf 778329)) (node (lf 3178765) (lf 9076870019049658892302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 113810124972175) (lf 3547567) (lf 9076707896060143026202) (lf 113810124972175)) (node (lf 33538661720085) (lf 8043699236229295472668) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465169) (lf 9371900862525073948744) (lf 5436465169) (lf 5436465169)) (node (lf 138554573095084) (lf 1157555960211685458) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1270064576834273307) (lf 3342709) (lf 1044926379994955814) (lf 1270064576834273307)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254343) (lf 747686058359308302) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 801717704183922700) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682631073957) (lf 7600833256674315042832) (lf 1098976173398474802) (lf 1026919682631073957)) (node (lf 12819325087) (lf 9150395803058917769260) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1071945232335880218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084829) (lf 9002758783581515202574) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1433647) (lf 7822320290746845429784) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 1098971778372239402) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13423149208) (lf 3195173) (lf 9224281845351552991252) (lf 13423149208)) (node (lf 7010555477762724118670) (lf 7526983236581629083676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493458500) (lf 9371900852629469298742) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1876165) (lf 1157560356110778418) (lf 1876165) (lf 1876165))) (node (node (lf 1220629) (lf 3539277) (lf 9224137738959569895460) (lf 1220629)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823237144659) (lf 9372081013107238862932) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144046262788145326) (lf 5682236762817187397644) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 85837127663781805736230924) (lf 3441021) (lf 801734196858339370) (lf 85837127663781805736230924)) (node (lf 138001528610987) (lf 9150404808059149271080) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1098956383061966862) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 9002920912068589207564) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 97318121824421) (lf 7822122132363240767512) (lf 1098993765584617542) (lf 97318121824421)) (node (lf 96718788214909369626001440) (lf 9150503889449974857772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 945846087204503585) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 9076599803072016171022) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42334217707533) (lf 3457325) (lf 9002758790178584969242) (lf 42334217707533)) (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 9298059835337991585850) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 111055641034785) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087519273109) (lf 3391835) (lf 7748542328248197529636) (lf 954862087519273109)) (node (lf 12819292339) (lf 6862999530218191224862) (lf 12819292339) (lf 12819292339)) (node (lf 46734814781461) (lf 137449759055994) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 6567707499954620760076) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960966121102983182) (lf 6862873421732043227152) (lf 1044928579018211370) (lf 10551960966121102983182)) (node (lf 4094074909) (lf 7896161319033439420456) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1157552657516003348) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 6272586617472006963214) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1400875) (lf 8043492068447412797464) (lf 9224471026222716846154) (lf 1400875)) (node (lf 9445588753034933305504) (lf 9371765740242601426990) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 1157532867514368038) (lf 8523603999) (lf 8523603999)) (node (lf 2105585) (lf 8781559984283183562766) (lf 2105585) (lf 2105585)))) (node (node (node (lf 918828892453732493) (lf 3359035) (lf 7453367395972985421850) (lf 918828892453732493)) (node (lf 133602945179827) (lf 8043600157037493141532) (lf 133602945179827) (lf 133602945179827)) (node (lf 131406606491851) (lf 9298239979323086733370) (lf 131406606491851) (lf 131406606491851)) (node (lf 614443) (lf 137447611514950) (lf 614443) (lf 614443))) (node (node (lf 10330573028833030774804) (lf 3285391) (lf 9076563787469136674854) (lf 10330573028833030774804)) (node (lf 3825639449) (lf 9150422816960100646942) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 76970511835148) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028053) (lf 7748380185467472363532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319069) (lf 6420178585559972954128) (lf 9003083058147849257002) (lf 1319069)) (node (lf 4228341807) (lf 7600842279266732589100) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 84667093229594) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 7748371179367729233934) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 103915460059301) (lf 7527082313574408159256) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839069255) (lf 9371783757939645825076) (lf 5839069255) (lf 5839069255)) (node (lf 761945) (lf 93469293461546) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 9224480000436622770190) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13892968591) (lf 3260741) (lf 9224470999834437779482) (lf 13892968591)) (node (lf 93091568025198314593222676) (lf 9371900838335818137628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965257) (lf 9298276015816687157320) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 1126015363751493665) (lf 1957999) (lf 1957999))) (node (node (lf 12550643867) (lf 3277175) (lf 1125991174495584294) (lf 12550643867)) (node (lf 67624193450035) (lf 9372080983420424912926) (lf 67624193450035) (lf 67624193450035)) (node (lf 103367511432038939215151174) (lf 801729253887852558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 8781451896792614846476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 8043618164838932889616) (lf 8781560004074392862770) (lf 1368103)) (node (lf 17114325175) (lf 7822239236948668891180) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1157560354500165658) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227422780) (lf 7231889366900686536718) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 61026049777679) (lf 7822338305145354944536) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766045380) (lf 7527109351664846848054) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810641) (lf 1125993373518610465) (lf 1810641) (lf 1810641)) (node (lf 3162395) (lf 7453250299084138692628) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1400973) (lf 3326245) (lf 738675005982015514) (lf 1400973)) (node (lf 8781505959783715618958) (lf 8043492070646436053020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 1157536168062566468) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3162451) (lf 7748434241857140441124) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7527046288075924013086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133605092925651) (lf 9372081014206750490710) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 6567680478356856487948) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 121508719730843) (lf 3359103) (lf 8781451913285289263146) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 7600959370658021179432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901657) (lf 738671705165406228) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 9076897039547911536652) (lf 2039929) (lf 2039929))) (node (node (lf 128104984289447) (lf 9150287705672744402968) (lf 1099009158747635782) (lf 128104984289447)) (node (lf 1564833) (lf 9371873825534146887724) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 1071946878649925665) (lf 16980353181) (lf 16980353181)) (node (lf 140204578824383) (lf 8781532962685419290638) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1207006484530069517) (lf 3506479) (lf 7231889373497756303386) (lf 1207006484530069517)) (node (lf 11879686313) (lf 9297933718055750565916) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 8043699252721969889338) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 115459526115398) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429708441) (lf 3408225) (lf 9076707901557701165092) (lf 14429708441)) (node (lf 16577388723) (lf 7896017198347805163550) (lf 16577388723) (lf 16577388723)) (node (lf 64327135043605) (lf 693631310643806220) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7748299120674179547148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579279) (lf 7895891089861657165840) (lf 1125993373518839850) (lf 10671579279)) (node (lf 8389107741) (lf 9371900844932887904296) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 1125988427461771284) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854496202495295672) (lf 7453178238191565750286) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102816082665643) (lf 9371657641756916432920) (lf 102816082665643) (lf 102816082665643)) (node (lf 178126521434181) (lf 9150485876150976970798) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 909818394999078950) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 8781596013080202592270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 25840603766799) (lf 3211583) (lf 1071941381092065306) (lf 25840603766799)) (node (lf 133053122248883) (lf 7600896313666168111132) (lf 133053122248883) (lf 133053122248883)) (node (lf 1071971074416656526) (lf 9371864833728054919240) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175112365) (lf 1157552661139882058) (lf 16175112365) (lf 16175112365))) (node (node (lf 14563877013) (lf 3457393) (lf 7748434242956652068902) (lf 14563877013)) (node (lf 8120639513) (lf 7600977379558972555294) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1157552656979132428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 7231889365801174908940) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078370853) (lf 7526983229984559317008) (lf 9224471008630530801706) (lf 29140078370853)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 909811792090505242) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 9076536752677232869390) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318390243469) (lf 6863008534118911098904) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 9371864822732938641460) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 1157536166317735978) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 6125057704176870785044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 44531361898509) (lf 3293511) (lf 7748380198661611896868) (lf 44531361898509)) (node (lf 103915996995749) (lf 9371927859933582409756) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448521) (lf 9150539935839179931724) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 1157559260223012968) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14698143899) (lf 3408249) (lf 9002920926362240368678) (lf 14698143899)) (node (lf 67623924949035) (lf 7822203205952626606120) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384979) (lf 88520216068110) (lf 14564384979) (lf 14564384979)) (node (lf 1684415537855774774) (lf 8781532961585907662860) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100617059377319) (lf 9372026932528314974224) (lf 9076743938051301589042) (lf 100617059377319)) (node (lf 516157) (lf 7527109346167288709164) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 765702099425329185) (lf 6241869853) (lf 6241869853)) (node (lf 16980599005) (lf 8560054940210190172174) (lf 16980599005) (lf 16980599005))) (node (node (lf 131403519221931) (lf 9150548914451132366872) (lf 131403519221931) (lf 131403519221931)) (node (lf 6107537483) (lf 9371783759039157452854) (lf 6107537483) (lf 6107537483)) (node (lf 2105561) (lf 882803394304573490) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9224137730163476873236) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 11342651537) (lf 3359007) (lf 9224254823753788719124) (lf 11342651537)) (node (lf 96218744414351) (lf 6198817663272125448220) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698520779) (lf 9371864823832450269238) (lf 14698520779) (lf 14698520779)) (node (lf 1990885) (lf 1157536166854606898) (lf 1990885) (lf 1990885))) (node (node (lf 9731956877) (lf 3539273) (lf 765702101304426532) (lf 9731956877)) (node (lf 134702322573461) (lf 6420223629252828135454) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 9372026966613175435342) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735759) (lf 1157562559160598638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537051025429) (lf 3539321) (lf 9076743931454231822374) (lf 33537051025429)) (node (lf 103916399648939) (lf 7527082322370501181480) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568621101266) (lf 1157536164438687758) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672183) (lf 1044912086343794700) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1384489) (lf 6346382606463792283672) (lf 945866977925742662) (lf 1384489)) (node (lf 499761) (lf 7822320301741961707564) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 1157522971775352868) (lf 6241755165) (lf 6241755165)) (node (lf 16980353213) (lf 7231925395697705566222) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1400987) (lf 3522857) (lf 6567788572444494970906) (lf 1400987)) (node (lf 7583703087) (lf 6862945485923151052828) (lf 7583703087) (lf 7583703087)) (node (lf 14832738507) (lf 9298239977124063477814) (lf 14832738507) (lf 14832738507)) (node (lf 66527500509225) (lf 1071964470836232225) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243039680132513813) (lf 3342675) (lf 909817289648947236) (lf 1243039680132513813)) (node (lf 101717107957927) (lf 9150359766565317345310) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538430163) (lf 9372081028500401651824) (lf 133055538430163) (lf 133055538430163)) (node (lf 9445818464106941382832) (lf 8559928838321111941132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8117414157133615939724) (lf 3506559) (lf 7453367404769078444074) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 7600977385056530694184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 882786895388745748) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950943320) (lf 7453151216593801478158) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 128104984289445) (lf 6420178589958019465240) (lf 8781596046065551425610) (lf 128104984289445)) (node (lf 2105533) (lf 9371909854331165917228) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 1157560355171254308) (lf 8523604059) (lf 8523604059)) (node (lf 1056895) (lf 1044913185855422478) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11611119757) (lf 3309875) (lf 8781415875692177211418) (lf 11611119757)) (node (lf 16174686353) (lf 8043564128240474112028) (lf 16174686353) (lf 16174686353)) (node (lf 61028197523471) (lf 8043744288718243676218) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621220008) (lf 141303216980038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14362787992) (lf 3539297) (lf 7231889380094826070054) (lf 14362787992)) (node (lf 9076653869361651925158) (lf 7379535385880762466334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 765688905285771276) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 6567779557548658819084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140627843104910) (lf 5829873768000938803216) (lf 9076707904856236048426) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 9371927866530652176424) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 765700457674129434) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615675) (lf 9076491716680959082510) (lf 8389615675) (lf 8389615675))) (node (node (lf 1417261) (lf 6715389545532692463640) (lf 1417261) (lf 1417261)) (node (lf 1026937276964864197) (lf 6863008549512073887796) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14966972575) (lf 1157559255793827878) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 9003056021156922195982) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11745239183) (lf 3473729) (lf 8560199061995336056858) (lf 11745239183)) (node (lf 29140480991253) (lf 9297996768450533867548) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 7896161336625625464904) (lf 5436465229) (lf 5436465229)) (node (lf 16980418733) (lf 1126010965704917025) (lf 16980418733) (lf 16980418733))) (node (node (lf 50031738740763) (lf 3195253) (lf 9224254833649393369126) (lf 50031738740763)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834291348) (lf 725160913396727822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040563618382004) (lf 9002776796880513089548) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229469349) (lf 9297870661063897497616) (lf 909824986230341682) (lf 125906229469349)) (node (lf 96114251522628260181950494) (lf 7896017206044386557996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 138003407790235) (lf 1157540563290570778) (lf 138003407790235) (lf 138003407790235)) (node (lf 1135045111048782010) (lf 7748380186566983991310) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 11611185293) (lf 7896044216647034552344) (lf 11611185293) (lf 11611185293)) (node (lf 12101532535098593321028) (lf 9150548929844295155764) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 106390194915959185433296928) (lf 1071950177184858145) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293461) (lf 7453232284685629177876) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 11275534480) (lf 3490079) (lf 1125981278890934292) (lf 11275534480)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132458688581) (lf 9371873831031705026614) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638241477) (lf 1157555958064201778) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026940557) (lf 3391821) (lf 8781415881189735350308) (lf 14026940557)) (node (lf 134702859460757) (lf 7895963155152276619294) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 139654084813006) (lf 1157562559563251828) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 85835946946058649289785356) (lf 3375485) (lf 9076897053841562697766) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 6863008542915004121128) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 1157555955648282638) (lf 8120901719) (lf 8120901719)) (node (lf 135805995245751) (lf 1125976880844423180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10920724719606218145828) (lf 7379400274593406222360) (lf 1107996566926999622) (lf 10920724719606218145828)) (node (lf 1056825) (lf 7822338316140471222316) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 90164651393057) (lf 16980353243) (lf 16980353243)) (node (lf 69827243663455) (lf 8560090969007209201678) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1155085) (lf 3260715) (lf 7748380193164053757978) (lf 1155085)) (node (lf 3288670225) (lf 6715389547731715719196) (lf 3288670225) (lf 3288670225)) (node (lf 14832738501) (lf 9372080996614564446262) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803301) (lf 1107993268392067105) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136348821) (lf 3359063) (lf 1098968476817080356) (lf 117110136348821)) (node (lf 135802102669479) (lf 7527055295275178770462) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 141302814277665) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 9224011624975863758860) (lf 16443662515) (lf 16443662515))) (node (node (lf 52228882915343) (lf 6346364587667236257808) (lf 9224254835848416624682) (lf 52228882915343)) (node (lf 4094124061) (lf 9371864816135868874792) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 945837291111456788) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955257345633878072) (lf 9224038647673139658766) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15637815465) (lf 7526983234382605828120) (lf 9003083075740035301450) (lf 15637815465)) (node (lf 1450145) (lf 9372062976718496792620) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 1157518573862993958) (lf 6376054815) (lf 6376054815)) (node (lf 2105599) (lf 1125977980356050958) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112710479126669) (lf 3359031) (lf 801725400765317146) (lf 112710479126669)) (node (lf 168229171789875) (lf 8043591149838238384156) (lf 168229171789875) (lf 168229171789875)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909355) (lf 141303753916486) (lf 909355) (lf 909355))) (node (node (lf 1261056276323049492) (lf 3309929) (lf 8560054953404329705510) (lf 1261056276323049492)) (node (lf 3825655833) (lf 7896044219945569435678) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 882794047046451212) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 7231871351402665394188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270361) (lf 8043483056850111528976) (lf 9224317886243199926314) (lf 270361)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 882790193923629082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946306041455445753914) (lf 7231862345302922264590) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 11068316686594672459788) (lf 6715425574329711493144) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 125358554316997) (lf 7822257255745224917044) (lf 125358554316997) (lf 125358554316997)) (node (lf 778321) (lf 882798990016725025) (lf 778321) (lf 778321)) (node (lf 3244301) (lf 9224443971639603740686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 113811198713999) (lf 3178821) (lf 9224281848650087874586) (lf 113811198713999)) (node (lf 64324987297813) (lf 9150503880653881835548) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 8855401035659521736776) (lf 5436448841) (lf 5436448841)) (node (lf 131956697825452) (lf 1098993765584617505) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1270064576834289691) (lf 3162487) (lf 1071947978161831974) (lf 1270064576834289691)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 1157516373229092878) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 7453286323483111211020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125355869667493) (lf 8043555114444149587984) (lf 1125997771565350962) (lf 125355869667493)) (node (lf 17114325179) (lf 9371756731943835041836) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 1098966830100152346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 9076545759876487626766) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 25841409253391) (lf 7896107267041817853976) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 9372062981116543303732) (lf 15638012101) (lf 15638012101)) (node (lf 2105567) (lf 1157559256062263338) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 9076545763175022510100) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 109962438312080) (lf 3227941) (lf 9224416953340374351892) (lf 109962438312080)) (node (lf 8781505959783715651750) (lf 7600770212876601507868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 8043744286519220420662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876133) (lf 1125997774183022642) (lf 1876133) (lf 1876133))) (node (node (lf 29139004497941) (lf 3359055) (lf 7231925407792333471780) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 6641602572536254922782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 185823505580115) (lf 9150666042126304673878) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654017433774) (lf 6051171644292049518604) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 86322065875085) (lf 3473789) (lf 7453286339975785627690) (lf 86322065875085)) (node (lf 102816351084699) (lf 9371765736944066543656) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1157559254183215118) (lf 5973385241) (lf 5973385241)) (node (lf 1117028513516011702) (lf 9224281840953506480140) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 11342766245) (lf 7895909108658213191704) (lf 1126015363751493702) (lf 11342766245)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1157540563961659428) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 9224173755661961019406) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217805837) (lf 3506477) (lf 9076545766473557393434) (lf 42334217805837)) (node (lf 11879702697) (lf 7822194192156302082076) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 9371846811632964010042) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 111061479538758) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 116560313385109) (lf 3539291) (lf 8560199067492894195748) (lf 116560313385109)) (node (lf 135802505322675) (lf 7379508364282998194206) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158293) (lf 639588115115261964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 7231790286609372577804) (lf 16846315731) (lf 16846315731))) (node (node (lf 10551960982613844549658) (lf 7526956208386795044880) (lf 1071950177185087530) (lf 10551960982613844549658)) (node (lf 8389107765) (lf 8043735271623384268840) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 1098959680723755028) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 6567734522651896659982) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 32438747504683) (lf 8855148807692109463576) (lf 9224416987425234813010) (lf 32438747504683)) (node (lf 1613893) (lf 8043618181331607306286) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 91270270205990) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 9002920913168100835342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171471) (lf 3391803) (lf 909811792090808346) (lf 1171471)) (node (lf 133603213631667) (lf 9371765730346996776988) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 9372026955618059157562) (lf 131405532717199) (lf 131405532717199)) (node (lf 1630370142699995178) (lf 141304022384710) (lf 1630370142699995178) (lf 1630370142699995178))) (node (node (lf 1253525) (lf 3375473) (lf 9224137740059081523238) (lf 1253525)) (node (lf 8120639541) (lf 9297996769550045495326) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 88520081850380) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 8560036924712169029644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319065) (lf 6641539514444890226704) (lf 9076870034442821681194) (lf 1319065)) (node (lf 4228341791) (lf 8855220876281263800364) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 88521021374490) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 8560027918612425900046) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11611234469) (lf 7822230218754297856024) (lf 11611234469) (lf 11611234469)) (node (lf 5839118407) (lf 7896107282434980642868) (lf 5839118407) (lf 5839118407)) (node (lf 761937) (lf 93467145977898) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 6125012668180596998164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 927837191354318991) (lf 3293509) (lf 6272640672762163413028) (lf 927837191354318991)) (node (lf 101716973740197) (lf 8855419025868775440412) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436416017) (lf 9372062992111659581512) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 1126015366369067090) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698127515) (lf 3309943) (lf 7748542329347709157414) (lf 14698127515)) (node (lf 34638576050203) (lf 6641602578033813061672) (lf 34638576050203) (lf 34638576050203)) (node (lf 12617996333166656897094) (lf 882783596853862414) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1684415537923154006) (lf 9002812825677532119052) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 3154452519) (lf 7600977371862391160848) (lf 9002920932959310135346) (lf 3154452519)) (node (lf 12819226783) (lf 8043600165833586163756) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 1125988427864424474) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025498824769596) (lf 765690006676520974) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 91277957943850287122137102) (lf 9371864807339775852568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 7822257256844736544822) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 1125993376136511530) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 7748398204264028389396) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1663117) (lf 3408169) (lf 7453223280784909303834) (lf 1663117)) (node (lf 8781505959233624260750) (lf 8855148809891132719132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432139) (lf 9150566945342316298294) (lf 14027432139) (lf 14027432139)) (node (lf 1908841) (lf 945863679390810145) (lf 1908841) (lf 1908841))) (node (node (lf 1243022086335823893) (lf 3195219) (lf 9002812838871671652388) (lf 1243022086335823893)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 9372026973210245202010) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 7231763265011608305676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386137229) (lf 3383707) (lf 9002812842170206535722) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 7822320299542938452008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384981) (lf 1157515274120101908) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 6124985643284297842702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416524455) (lf 9297861658262689251352) (lf 1108016358136594502) (lf 12416524455)) (node (lf 2105535) (lf 7896161321232462676012) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 1157555957124677668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099733975230) (lf 9002893891570336563214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1207006484530167821) (lf 3162419) (lf 765696603746287642) (lf 1207006484530167821)) (node (lf 11879686289) (lf 9371720694350722990108) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534031) (lf 9371864826031473524794) (lf 52232104534031) (lf 52232104534031)) (node (lf 1117024664621449416) (lf 141301337702470) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14429905049) (lf 3440993) (lf 9224281854147646013476) (lf 14429905049)) (node (lf 12819292327) (lf 8043591150937750011934) (lf 12819292327) (lf 12819292327)) (node (lf 102762089264516544363790356) (lf 725164211797442572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9224038646573628030988) (lf 2007157) (lf 2007157))) (node (node (lf 12819095707) (lf 8043465042451602014224) (lf 7748542331546732412970) (lf 12819095707)) (node (lf 12685107381) (lf 8043744278822639026216) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 738675003700289562) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 7748326143371455447054) (lf 2056315) (lf 2056315))) (node (node (lf 11745468587) (lf 6715371531134182948888) (lf 11745468587) (lf 11745468587)) (node (lf 178126521466949) (lf 9371846805035894243374) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 1157536166049300518) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 9002956941965119864846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43432789811215) (lf 3350935) (lf 1098962979258941466) (lf 43432789811215)) (node (lf 133053390684339) (lf 7822257242551085383708) (lf 133053390684339) (lf 133053390684339)) (node (lf 8781650092566125297806) (lf 7896134315027861192776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517069) (lf 1071967769371164705) (lf 16980517069) (lf 16980517069))) (node (node (lf 1269787) (lf 3482023) (lf 882796791127900198) (lf 1269787)) (node (lf 12416639157) (lf 7822338308443889827870) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 1157555955514064908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 765688907164893196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 160531650773029) (lf 7600770206279531741200) (lf 9224480015829785559082) (lf 160531650773029)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 909815645750247450) (lf 138003676356811) (lf 138003676356811)) (node (lf 138005018534075) (lf 9224110705267177717774) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 11879686309) (lf 7822239225953552613400) (lf 11879686309) (lf 11879686309)) (node (lf 57729259987013) (lf 7822347327737772490804) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 945849385739436065) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 738671707447132180) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10035389081661512728588) (lf 3375433) (lf 8560036937906308562980) (lf 10035389081661512728588)) (node (lf 103915996995733) (lf 9372026939125384740892) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948559) (lf 9372026965513663807564) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 1157560359734657128) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14698373275) (lf 3424633) (lf 9076707902657212792870) (lf 14698373275)) (node (lf 67623924949019) (lf 8855220874082240544808) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577667287) (lf 141296774201358) (lf 16577667287) (lf 16577667287)) (node (lf 140204444672243) (lf 9002893890470824935436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100067236446375) (lf 9372062961325334003728) (lf 909834881834991684) (lf 100067236446375)) (node (lf 516153) (lf 7896044227642150830124) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 1157518573728776228) (lf 6241820749) (lf 6241820749)) (node (lf 16980598973) (lf 8781415869095107444750) (lf 16980598973) (lf 16980598973))) (node (node (lf 97318524477583) (lf 9150566928849641881624) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107553867) (lf 7822320307239519846454) (lf 6107553867) (lf 6107553867)) (node (lf 1777825) (lf 1157532868319674418) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 801722102230433812) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p35048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f41a3816503d5361e480884c9aff1ac43044d7582ca325e1a382949857182c3044c27868e08f41da4c2190060e543e38868983f37346e583b498371e743484c119b5a36bc1da4c0f86d20c72605c6b90c112cee19e8b3a97671e6c38d4855923e215220bc3f9082d1e663d385b10f312d263d3879896771ea42c48395022a218c584c9130ff924363d6869f115f0e5446e88df10cd225e26784a6911323cc486487d8d6a1822422c91f115d207648f889690270a440b947bd917221f23dcc7b50f661ee20bcc0050f7a05e43d887af0d721d8c18c81750f6a0ec41cf868f0d22085422b8e3b0caa37623dec1790f6a1ec43d783a7073e1ef430386910ec60c741068cfe8f7b05e43da87af0d1e0e7c0bc87b50f621ebc1d387bd0eca0c7457e86908f7b05e43de845719fd1ef62fb85ef0f6e15aa3dcc6250c4e325a3dbc6b70c111d7e3da87af0d1d1a0e479888882f305d43da87b10f5e17f42fb83ad074e0e7c34187650ec2181c35586b10d6e1ae4163831d0ebe13743db8e111c1237fc259866b0cda1eec20681c7037a361c1df88770f7a206c0af817702f22eca3dbc3a7073e0c7417887b905e21ed43d987b10cd619b43dd840d038e211440e8da3107e1edc409815f030e19048e64845a3b6369c42291dd114b21bc484883e908b30446c6475f85e20e9c1cf831d0ebe38243dcce711ce6477441f87b710261ed43d8866d0f76071c6cb826902c51d7e178875f074e0e7c18e87b9114a1ef4423881d108a47748f28c2a908b38548e987bb1b4d20768ef8e108f730bc43af87b9103a0a8432691e51cc920763d987af1c2a479458484990de61bd465047b985e21d7c1cf8175075a0b1c422881d093212548f28b090f72398c2a28d709613381c2a28d4c8f731ed43d8825110821ee447886fd0df61b0433b8c26908b1ecc3d88e151d1635d48f28e650a8a307c6058c20903b47941d3839f063a1ed43d887af103a21143778c29181e19fc5da8afd837a19b240ec6010bde11623afc175073e0eb41638e0f1cda3a0c74282a104a2210442387b90f7a23c4452875f1cda3a143d885fd0bde1bec24a86c10a0e306a3afc4f11c8d1a0e3d887af0a6a2d243af91eb23de181c3b18b0906321a0c7368e2902ea1ecc3d885fd0bee0ec41d686130c2e182c26e8e831b3e06cc73d84b303122cec59c84970d86229c0b087bf8f7e2072341c6830c9e3782341c5f70bfa184c26e861702ea0e7c1d882170f5e0eb430581b30c9e37bc6e88d7f09662cf43418afc9613184c7048dff02ea1ecc3d885fd0bee0ec41d683a709ba384425986170c16361c14a8e0d036606245848b3b0d862ce28f7d1eb0ebe2d2429a87b50f62182435586b91c1238446ff84b3092e22743db886f0cd647b620683bea3d717dc2f78b490ad647a630a91e4a3cf185430451e58f6a1ec462a51e38966471e24b8c53877e30968e4889c8f771ed43d887ba98331fd43f0c9090fc1303608280ec98171b0c3608c09849e2c5424b4b0391722292451c8d511451eee0eb866c8ebf2d2458186ab0d621d7c3dd80051c7d21163da87b30f5e30b4612867b18191eee0ba8249073e0eb416386070bee17bc2b587b50f62314c3dd8e830cd6100c74587b50f5e17f42f785071c9a13c460c8c1d0cf6302a3ddc5f70bde15ac3038c5302ea09241cf83ad058e14d442287bb10ea181c60487b50f6219ac20684231c52304625983be9813181c01581750f6a1ec42fe85f707620e7c10b864f0cd6100c21184dd1ba212cc60448458f661ec442288a3049a304424b4c53854235d462982fb005637ca62ac4230cd5314e1508e8b1d0a14d43da87b30f5e471c24b88a50f7a211c1278c5518b219dc6294c558f6a1ec43d786c318b619dc62a51c7895612cc7188407079d2c0e5a485350f661ec43d7876305e21824581829f05421c5473991c7092e184c30b88a51d16369c3de884723a5473e24c8251162b229445c884696071ecc3d78251107e211c3db87bd1026229458a8499160613a43894b158c26185c3058e711b2e39ac134818902c12c0e12888470f7a229424b849902ea09241cf83ad058e471c12481750f661ebc1d883ad074e184c30a86170c160a540d98b03239a2c543778b1696070eb41d88175036612cc6c691cf04d22c0a8e3c6130c2a3a2c2598e3096931ec43d786b70ac21d8c5a483190c12471c8f191e5000a38ea8f2c175073e0eb416386010bfa0e9c3268e851c8e184c30a86170c160a8474182951c520fd46cf8e7b04d20f7c5e451e39c1e30ae3268e0698231b143638c2a981330245d9867f1821478608280a699ff00040028cfea3bf3a2c8eec2a104a1476e13491d9a3a6475e0b1883f23ab242440951d18f661ec41d683a70dca474414951d384d2093a3e6c9090f9947463d987b109a21b8a8e5c8d510892d263048b492395222e45c888aa39f36340c48e24969305d41cf83b1042e184c30b860b238e2d243278d7ea39b368c0c48e7c96930eb41d8817503662d243278df296932d248e6864f1bdd473638f864d1cb92d263da87b30f5e2d345a4867d1601472e6f486551cc14726484886ea38f1ecc3d785030e254716082803ea38700146ec487b921621ea416c8f3105947063da87af04121a426bfcde5031235fa8dfc4750462189434f51bd87620eb48ddc17d0365) (ReplayFast.packedGroup 6 0x127430452238f5e1ed461482310f6630b416d82f512061f144118192a3bb1b0428a85810e5e13048ee88fc9d1f21bc3da87b10cd6103433681c705ea1ebc3d98c2d185e30547478d3509a2133c73e8e250d8639c673883be9d1f1ecc3da86409ce321e43df81629af736440028d7a9b6b36d40028e189c23206c43bc8b910ed2b1635d860890df1ed43d8866d0f5e1ecc6168c2f075a0e9c1cf8bfd0c121aec35b8d7517961b0c4378e8f247121be3da87b10cda076c56242f585ea21bc658c61317fb1ab4304486f90de1ebc3d98c2d0f6230bc3da8c290c462c5c1d68cb10cda35d45e586c31c220bd43108c05001a39c43dd81971b8e488c90f8e8f17f939c63d787b3185a1ec46178bcb0d86368c1338d390162011c5629226996321bc3d787b518521ecc6168621180a188c58b87b1185e17dc1d983ad074e185c14a800b001a2f2c4b989e50d860b5c0a8823308f214747088da304ce34e406a87ed01621f0c91587d9024e00bc042486f85ea1ebc3da8c290f6630b43108c050c462c5c30f87a507620eb41d3839f0d76098412e886f0c2e06cc14e800b001a061404a897313ca0544119847903860b7428e80d50fda1f0c3ec88db01061a7402b8675043521be3da87b10cda19ac0e0804b1b2d0bd63d787b518521ecc6168621180a1ec417a8cb10cda19ac4378431078239c2426c84d244b240448a4e718f621ebc61787b3185a305436087b5185218846028623162e00345628d97016e4892437c7af0f6a30a43d98c2d0c4230143118b170f6230bc2fe85f7075a0e9c26e886f182a00340b286c1053a02cc91591e4996348f417a87af0f6a30a43d98c2d0c4230143118b170c3e1ec461787a50bfa17dc1d883ad074e0e7c30386150c2e13740d98c15001a061436085150b0227946588e711c5a0b7425a8d3901aa1fac13080b324561f040e1832312221cfc3b7523d85ea1ebc3da8c290f6630b43108c050c462c5c3d88c2f0f4a17f42fb83ad074e48f430a861709ba0a5460a800d17961b0428a858113ca0cdc16b8cb10eee026c48d80d5247f1f243f9523d85ea1ebc3da8c290f6630b43108c050c462c5c3d88c2f0f4a17dc1d983ad074e19b43358d7517961b0c19b886f076e10c41e08c150a2a16043bb89150f8622ac2618095013a48ee0948a5690df1ebc3d98c2d0f6230bc5e586c31ce21ed46148621180a188c58b85fd0bee13747168c15096a003405b8d3885eb1ed43d886130cda19ac206923b0c121abc3d787b3185a1ed46148621180a188c58b85fd001a279428e82dd001625cc23c823302a21afc3d88c2f0f4a17dc1d983a710de1b4c26f8bcb012a0cdc06a87eb0fda1f043e1884b12221f6443282730eee1dc404283950b1215ec01782f514ae308c5fe80f9024d21be3d787b3185a147416e87b5185211e40a886bf0c462c5c31087b1185e1e941d683a70dd630540b285810526025406a87eb0fda1fc43e087c30f8e22a445f8905098613042f3872b077613bc37e886f121223ba91dc7b50f62184c335866d0f5e30a43d98c2d0c4230143118b170f4a17f42fb85ef075a0e9c1db842307821b8c3758c150d521aac35781650ad20a4c611800b012a25cc283815108f2477c60e4d3b9a761c7c69a5239863e2ff291bc111246b1ff43e092338fd60352747ce8f1bde0bf4708523180360c8a917c7b10f6a0ec41d381eb0cd948963d783a70bee0ecc0948a5719c634e408292251ae12ed606b80c2958b338c3d786010bee0ecc1d883a7244a35c40938a570046345c9058093158a25cc070803100ba2ff45bc81bd176948963d785f707660e9c9178129244a295a913cdef19c61ebc1d883a7244e368a912cce30f5e18041d983b1074e489401380210126060c4b98197006207ac5bc522f81be1ebc3d88c2f19621e9404a922b14ae162419e8111245b200c3e389190eed48ae3d887af185e03d407b8bfd184648a63a487651d1d489e0f581cb16f1488e6e39223244b371c3d783b1073e009c0108def1a2e08540f78bb4a4470e9c1cf81790641487e35b921ea4431ae418d8260a43f1ec43d787610aca05e290ec26f02c5486e3da87b10cd548663d785c50c09485e2c880f7024d48561b680fb028d484e31c873c947b484c198832d1479484e518833b14cd48463d5850f0b46179a907c50f0f560b441ad86f3241b0e5439691ef10c947ae8f58114a4170e7c2f78146a40f1e9c2bb874d0bce481c3ca52098bce2d24903c91d117548160aa834306d20ed2901d1f50ad54806308817099a7149c2704ccf999e334c1da51ff8bde17c41da51fd8782164c21a51fb8b1616341e751f98806116a8fbc863072947d625184a50d6e15ba739ce73072947ce28791eaa3e31f2446351ef8f8623fa8f5c5e70ffa244c45e51df8aee477a087cc21021d20ce4898832a3bf168c8ef427186a609c28f2c1550b36014c09351df8a1612442f384bf117a477648988a891871f1c46185e6a1870cec86151cd8bd6116a861c585039e106c41b8893918a224a745c2cb0dea0e545a48e7390c2247648f891c9c1f430c2a290be84e30cac165824b072a383c1384e159226212a707c84b1226218a704c2ff135537fe0778d8d91421fde47987f69b1736346c583b49b9b183c1e642b386260acc6d7c6b904c136b631e873c9b4f26ec36189b89b2f)) (q (ReplayFast.packedGroup 6 0x24c093920b190e25f453f8af100be038c6744ca18f4a24443bb4c9b918a1fc2644c2270d4131663da87af04221a42614c33d02292c5e3618b16975f1ed43d886130cd92bce3da87af15e618849234af38f6a1ebc9218c7291531ed43d98c2880e701cc06b88a8950312fc45d48a99c5a22a425586010bee10d4390c5f707660e9c39080b29407179c4bfc7ed120222fa454ce2d009212ac05947c5805210d229dc7c50fb501ce25587b30f5e18541e6925d00e6053c0a88a03001225fa039c7af24ba1ecc039851701ae280a25fc91f100d01ce3d987af24ba1ed46528e2d08460edc2c087a50c0217bc5d7853b00e622a42f340739c5a0edc211925d175e10c42fb83b3074e173c0398127097d01ce3d987af0c0217bc0398ca101fa2bcc2d98c890042116a039c7b30f5e18042f785a50b523224579807308b512fe2c080950f661ebc3d285f70bde2a04650856b0ade123c39f84bf0eea48944554a81895602543d987af0f4a477c2d48c9b15e602f405948a988d611e4644897f08b2116c03786908a77160404a87b30f5e1e942fb85ef117622f445f87cb0f821f0c40387fd115224443f684c3097e1dd4363848f0e7e2fbc2b48ca10e92151c2a1853b18b204446b18a8101e602a45798a03026e0dfc0684baf8f661ebc1d3833d06620cec5408c59175e03d48f2525d89561854716843108460edc2c080950f6a1ecc3d887af0f4a0ec41d386c10a2a130c45488ab0f821f0c3f589150eee1dbc1c283890662035492e86e7052219b40f580d7038227aa92ec6511cc538b6255925f0f621ed4338923918ba1ebc30085fd0bde0ec41d3921b0c0e185c30583f524ba1b047268e2d077249840f5801f0032398c68b845b087a3192930c7b10f6a19c40ed8ce3082200ac731525d8f661ec43d7925d24c207043b18c590e8e38ca930c3b1074e07ac6e8801f0caa387292fc615079d49763d987af0c0217f41db83b907ea31da92dc0d5245e045292cc84111e3242c4785257832e491292ac49524a72c54126525185720972426c84d04e5493e00d920aa49b035c063524b87aa0ef2924c7b30f621abc14386e49c2338441de52478c4e2d2a922c61b02e1490e3118b248e47136c391524187de0f2a919c3bf1ce338440b04da38f6a1ecc0d186408fbf1f243ef4c818f661ec42fe85f70dca1b9c35684de98ff240c3974c5d8f6a1ec4919924104c61ec43da8671038e1ebc3d98c81190631fc30085fd1b461b04921921b0c161854738862107ea3172738cd9b1ce23892921c7b124821ed433881690cd5368e92087b10f6a19c43d787b3190231fc6d1816502d22cbc31186411cf949063d887b50f5e1ecc6408c8318fe2f7491c86c31b46185c90d4da38f621ed433881c71b46486c30586151cfa38b43108623247b0eec91dce1102bd48e63da87b12467184c335522f8ffa244c3f5522b8f8a23728e8c7b50f661904006863e91071cbc1f389030dd7237c44146e78dd6181c3734c2d83ce19b2614c60b0c7d295e440890111b525ce04a84e690df1f2441347238c320f3a390c029024d127604287d90f861fb406942f58f5e1ecc61687b1185e1ed43d286010bfa17dc1d683a7073e0bd424e86070c2a185c30586130e2a32bc73f8e7d0e461b043618721182a2f2c27380af052a02540568a5704c227942c4833d01aa1fac3e087fd122204540888775005e037c39f8323038200ac411c4350ce112763d787b3185a1ed43d885fd0bee19ac24e88230a2a146428e8c15180a27941e080d709bd208e24e87b50f6219ac3d787b3185a30bc3d285fd0bee17bc411809510de1afc36086c3182a2f2c26e80ad015e108c4f28a57029e162419e89730f821ff448881110eea037c2b58c230a8e152472d49738f5e1ecc61682dd029e48ca437c2f50f5e1ecc61687b518521ec461787a512e621bc52b49739046025417a87af0f6630b43d289730e5e23f448287c10f8e24443f891d113ca489e0a780d4a44708cc23c86a0a3a31ec43d78c2f0f4a02ac0548c151796160458bc3370eed25ce16e82d713ca02a45e54823893a1ed43d8866b0cda1ebc2fb83b3074e208c4b98a5700a604a24b9c2f50f5e1ecc61687b518521ec461787a510df162419e87770f7624441c582db05ba1f0458b89e511b21a8400684751809208e3d787b3185a1ec461785fd0bee1afc36084e118291eee19e85890e5e1ddc47e86499226244224ec7b50f6219ac33682f50f5e1ecc6168c29185e1e942fb83b3074e21bc58b82db0462208c04a8649093a1cbc47e88ff0f821f0c48888db0d42175c23c877712e60cf4028923a893b1eec0ad8823012a1ed43d8866b0cda1ebc3d98c2d0bfa17dc28785150a32307460a8c05093a0f0427391d1009609840e0922e8f7719243d787b5185221bc58b82310f6630b416d82f50f4a488c39785dd0d42236c3e1882103251926411809510de1ed43d8866b05ea1ebc3d98c2d185e17f42fb83ad074e1afc36086c3182a2f2c273829d08460f043dd864923bb3794747c6551cb9208e3d787b3185a21bc58b82db091e1ec417a8c2f0f4a477474792270f5e1ed461482310f6630b416d82f50f4a064c41088230f861f1446d87ef0d42179423a847901aa30144b9800913c9489e3d287b10f5e30bc3d98c2d05ea123c4378b1705b6477460a850f183a) (ReplayFast.packedGroup 6 0x4cc64c850f00f625f43e180d7000e00245a5864705b6337469a872d020a04d203dc7af0f661ed46528133193201ec5f6833b05ea0b6c0f98b4a85eb1ebc3da807b17da04cc64c8863029a1ec43d787b5194e0cf43d2833b072a22f43d787b30f6a329428787b1194e16240a687a50c0217bc17a8af10b5e0d842f38bc308e611b462e8c8700ea101422d42f58f6a1ebc2f783b301760bd41a9835b18ae2f0c038921483e70ecc3d787b30f6a329428788bd0fae1ec46538589029a1e940068c7308ee179c90880830b5e327c02b8af101fa482a099c7af0f6a218c3d88ca7067a05343d98ca50f4a02f405f8af105ea0b441ae839501ae1ebc3da807b17da20240a681790f66329430083b3076207cc19d897d000e024c3e1864700ae34d466e810502650cee0bc87b50f5e08bc115822516962eb45e181bf1b2d07ce3da87af001200344be822f169501ee40487eb0f5e1ed40a681790f66329430083b3076207cc500807b0b9a143c64c80bd017e2bc417a835d0276015c049897d0f5e1ed43d98ca500f61464639850f19321fac0f98a0105ae218c3d88ca7067a05343d280bd017e2bc417a835d072a08bc0068b4a80f71ebc3da87b3194a1fac0f98a0105ae1ec465386c304c623f43eb814d02f21e94397833b013a324403d87c312fa371c6718cbb0109371e0bc87b50f5e11cc23b8c5d18e6350e1e08e2c997705e43da87af07620e9c1cf822f045608945a58bad178600340df8c7303d611dc92b807f00ae08523e1c00700122bca03dc3b30f5e1ed43d98ca50fd607cc500833b05ae1ec465386c30f4a23f4395886310120cf40a681790c020ec40828135193202f405f8af105ea0d74099839500ae01ec3e14135917a20243d887af0f6a329c2c4814d02f21ecc65287a50c020ecc1d886f305ea02ec57885af0bce04d402b807d0f87024c4be433b8f5e1ecc3da8ca505ae1ec465386c30f4a23f4395872f0fd607cc50082630676035c69c87b10f661b9c2fe86ed117a1ebc3da8ca70b12053465287a50bde1f0c30c84cd1a6232ec1e08c7315e6001c4be84770bce13bc2838c9899771ebc3da8c5d079600cc004897c8f87184c640433b82f2035c65d41f385ae053428e809701a105e63d887af0f6a329c3d98ca5005e07cc500814f0a3a0b740bc8bed244a48d2151c14f0b12025c61441798f5e1ed41d387c30bee0ecc19d81791a86006c0928a7f003e007435f8dc715e200bc15182b905e9356e0708c569a871f0c6a187af0f6a17dc1d983a7003a006400d801f024a356c53f4d438f861ebc3da85f707660e9c00c801b003e04946a18a7e9a7734ec69c48658f661ebc15d86b50e291f0e3d787b30f6a32940f98a0105ba14740a7802f0f62329c04a926101aa1fac3f687c10f861ff43ec8c2914fe011c0208049175a25f462e822b08e6021219dc33b0f5e1ed45a581f3075a0e9c007926310ca0a4c30d804302dd496e0a7925aa4c71ebc3da833b16960eb41d38865052d49863d887af0f6a329c2c4858114fe02bc6484865812a1ebc3da8dc715e21ecc65281f314020b7428e814f0f62329c3d283a7073e03443f6801d00361f0c18e886518ae0cc41ab8395045e08a44be804317590cee3d787b51b8e2bc40bc87b3194a07cc50082dd0a3a053c3d88ca70f4a0eb4930809524c635d45d6833b01a2030c3f6817d0f862f0c432836104420e52931d26124721afc04a87af0f661ed465281f314020b7428e814f0f62329c06887eb00921f0453f858919430cf4650526182f20eb41d38197052549763d987b1099a1ab4371524f872a034c432924792021fb291aca7f0b12025c91a8c28a48721941ca4dc78766006492741798f6a1ec43d783b307620e7c00e8019003605e410a920b17862bc402e897d008a010c33841798f621ebc3da8ca70bee17bc1d3839f003a006400d801f19de05e4191856f1a32315c6b8c749193d358e0a780d5010a1f2e3f689010fb11f1e64880af17d907ce01787b50f5e1ec465387a503e6489404a8a7f029a162419e8c2910061f1c48c87770f621ebc3da8ca70f66329436086c3192202b45f641f3805e1ed43d785f70bde0ecc1d883ad074e0e7c00e80190036007c912920b14fe2bc46a182a305ea02fc64c85af0f96038c0708c9f18ae15bc18e8179057208546778c1117861a440f98dc28f971ec43d787b5194e0cf42c4814d0f4a0e9c1cf81130ff6200c3e587c7100e246409b877306ae1cfc1918c5685471ec43d787b5194e0cf42c4814d0f4a17dc2f7835d0546044c3fd88030f961f1c4038919026e1dcc2d4873f0ade327a151c35d0f5e1ecc3da8ca505a21ec4653833d0b121e942fb85ef074e0e7c07180e1193e315c2b7831d0e7e05e412487730546243c427c91f109d356e3d887af0f6a329c19e85890766482c57887b3194a1e942fb85ef074e0e7c6b88d1701c603840968c9f18ae15bc18e873f02f209243b98dc7121e0ae43e582f5109e0b441514d438f5e1ed41d9920b15e21ec465387b3194a17f42fb85ef075a0e9c35f86c10d8632445f684e1052e1aec6ad80c909520ae4129856f18ae05e40708d429ab71ebc3da83b324162bc430085ef0936327c22d80e3190e33a46b1843d1ab548963d887b50092011c3384e2d8f6a1ebc30085f707660ec41d38435080e00940148405193e))) (q (q (ReplayFast.packedGroup 6 0x1cc3d28c7908ea14642078a0501ae0b5c73e8d0b1c8234d432383e7110a231447084470d3e46fc1198b4f000e2602223c7b10f5e18042f78675088e1184645464780961ec43d785fd0bee0edc25e87c285af1ebc3d8840f140a035c3d98ca918f21464039847500961ed43d283ad074e191c0d181ad000e0a744c08bf104660b5c36286750d3e18fc46e860f11be111463f46c58c0217bc1d8839f0e51103e454840e888b012c3d887af0f6632a42fe85f7075a0e9c14e84e717e21b1464a440f8f621ebc3d98ca90f4a0b7463c8519029e034c3f888c500e611d43f9886d110e0f9446388e10c0217bc685840f0bce111464584610cea1a6a207c0730f621ebc63c84750f6632a428c814f05ba034c3f9886d110e0f9c06583b30c020ec40088093008a007c641840f1cb91f7604a87c389ce3252394c461043a1ec43d78c8b00e62f1433f87b10f5e322c3da8bc50d2a01846874727918a1f72371c23308f20202025c04b0c3e184c35f87b10f5e1ecc65487b50f4a1b8c3948a0505ba147439788ff1202236c393861f00e61ec43d787a524462602394c04b0c264742393c00b0c81105e3d984168dc71ecc0258613082f1ed431f44078af2105a025c3a7009617dc1d984070252006c09244078dc61ebc3d887b3195201cc30085fd080e18841fa8c78880f1ec43d787b31952101c28e82dd0e522a0a203c6e30c0217f41fa804b0f5e1ec42038a830d7e1ecc65480730f4a31e423a86210a321c9c5a7823105b61cbc47f890111b61a82393c7af0f6228145f8800713021c9c3fe801f003a4772393c7b10f5e006c0138cdd1b2e00c45d846e38f5e1ec4541814d00961afc3d98ca900e61e941db89110dc631e423a86210a3234d473587c307ce0dfc1c582d105b60b7443f8885110230bc5a78a05123e23144808007100e24143ec8981017e02ec3938085193a2bd408284ef026d220e2a28ca28dc71ebc3d88a830f621ebc3d98ca90dc61cae16d82dd169e003450246e39222012c35f87b10f5e1ecc65480730f4a1b8c502851d14fa188c5a7800b130208cc23c8a7f0e562bc464183c1192a026469888831a592bc60a68033093929fe039847904661ec43d787b3195214740a688ff120a240446287d90fe2021406a80330132320c1e08c9494fb1ec43d787b319521b8c502851d0e53053435f87a50e5e241446287f101a51b8e488814d0c261afc3d887af0f6632a403987a5001200344c08b4f046611e43118e6b1c82220c73f87290d5223fc371890107821f6464180330109220e3d887af0bfa17bc37684f10a0e3272203c7b10f5e184c02586bf0f6632a403987a504c60b5c64086e7076e101c3e1c4750c421464441440798f20f0491c404b975e012c3099249247218042fb8a7d09b610d43d887af076617dc2f783a7073e00ac012840700520c740a3812718b61d943e18a8294fb012c30987b30f621ebc1d986010bee17bc1d883a7073e1b9c37182910d5a07ac0158027004607040df856b024e024c0a3807b178a260457a805d19d129a630686088097012c91c4a0180be2bd2409c61b102525f62c4922d1851244630c925c9007231440148af8d521822431c6af0c11212e30c860880f701ec53e8a6901ce289203dc07b15b2038c62848118c2618223feccdd1ad6041469a47c98f621ebc3b247c78f9220423e1c7af00f635246bc82fd1a991f0631182db02f322bc350407b81ca03845774073874e05e42fb83b30f5e1ed403d8a7f02521f0491c87b1194e38b426d807319211f061d381790bee0ecc3d787b500f629fc3e081270f62329c07a921718ae48a464f47c1874e05e42fb83b30f5e1ed403d8a7f02521ec465387b3194a1b0436187c686b7053491b433b8a2a053416e8099246d07ce1298320826b1ed43d8867080f71ec43d787b5194e0cf42c4814d02f21ecc65287a507620eb41d3807b0f821ff44888135162e1ddc3ba8bed0d7e0a7404a811101be07cc5d681eb0e7e1ec43d787b5194e17dc2f7802b03820cea0f9c7b10f5e1ed4653858900f61f043d287b3194a244419e87770d8232441ad8179038e07cc1e28e2c86b7317409a807b0f8224443fe87b10f5e1ed46538589029a05e43d98ca50f4a18041d983b1075a0e9c91c8671162e07ac5f6829d012a30a4019897d0046024a09ac7b10f6a185c09a866a8677315c2b78d70826b1ed43d787b1194e1ecc652833d00f61f0448885890f4a1ddc3608c91026a05e46a1413580f61f0448887b10f5e1ed4653833d0b121ecc65287a5026a3244360877685eb18741e6413580f61f0448887b10f5e1ed465385890f6632943d2813506760bd458b8bec867705e43da87af0f66329430083b307622bcc3238cdd020a004c6b5802101250bd60b3816503e71ec43da866c826b056c03d87c110961ff43d887af0f6a329c19e8589029a05e43d98ca50c020ecc1d883a7073e30a408880df03e62fb409a897d01260bd435f833b035a0d6c141802300ca0c746ad8af086b71ecc3d785fd0bee0eb41d3829709c234ec28182bd0e310cee3da87b3002a2bcc32380ad1a690bd63d787b50f62329c2c4807b0f82328209ac7b50f5e01e40188135175907ce36182d704e904d60b2801280f71ebc3da814d0f6632943f5807b140204ce28e82dd01a501ee47e81790f5e1ecc3da8ca50f4a) (ReplayFast.packedGroup 6 0x219e45d85e6872b21a41ca485d90ce0e521b3c85d06cd04de0a581368273052c09c408382a2020a09dc14b0275201e2dc880690ff1ebc43f47ed8f621fb2441c15911051fce0ac87f2893b0cdc24e46e382a21b8a362c57d0d892fb63d69222978b055490b4bc382a648525e0c48323f92ef61738d74824b0554092409382b2024a091c155024504860aa8120824f055409346a78f6a1a9a5dcc7ad237d1cf63d9873c8f471ebc3d1473b8f661cea39cc7b30e711cde3d987368e6b1ecc39a414782a6051a3d0c7af0f411e7e3d7879e8f131ec43c44bb1869a4792435c6811bb12086480882090c30e542f391f110d5118e430839488bb0e54436886a843f118c2f6845c843308641cd821e975f1adc6154bad8d6230aa5abc2c51681237623c85e71182237c46e92229683068c0c14a839cca13c472d468196822a0c0158b5680e71a0433c807296af391c3268e3a840f0b141034b4f8d5620425a0c02b1682008c32680031a0d2d360018d1896832a0c0118b409697000c6854b438572081a5a0c0031a1d2cce15c8260840f081c0c2470f81861c3c06244178f621ebc20b4af38f661ebc57945678f621ebc2b386b10ec12bce35a82bd0e292a0e8e087af0f6a1a441068a8300022bca598cdd91bca0f7c6e84b1d8e3e1bea540c7b515022c74313862318c12c763da87b3190a18946314b018f621ebc2b0876091eb235447a4a7d94fa3a12578c7b315e12a063da87b315012be658e8df295eb390473f84f11cd52bc65788af51602188457c4b1d9bc213c46ec47b98f661ee458e4af3800636e253ece4709e239b23dcc7b315e61ee453e4b1d95e631c43118b2091ff1ed43d788fe95e31ed43d98af095e71ed45794aff85720322579cb410f7231ba53fc7b30f5e01cc5798a7f0c4a31da57ac6230c4a2ef2578cbc115fe189c5dd404b8e8e1d2c0254a8399fe33ba540cb311666188458e4a7f8f661ebc5798b4c94fb18845a14a05a3863042500cb570cf62d524c0c3df077525de342867f00e525c64b8897700c625724bfc1971b85244602f8061156523fe5dc8c650cfa318206ac14d01320b6406a46d18da21b7c3044883847e024a43fc5bb0f45209e06d80b690470ad4130836d0185201e23d91f88ffb120c2c686048d3f1eb434f47f38916024a3f8c2270d391fb637085950f111f763d882e90dae1ce2094c15502511f6e19e87748f87183c92047a58c2a0f2a395c5210b7e11f43024729877211bc20d47218bce2a0409d46c5829a0cbc07281108c8f05440198587022916060a683390062045224ec7a90b021b1c3bb444584d209bc7ff440f8d5a1344253413585ba1474068c5e712fe0342025c04b004604d400c804a826b17dc3008135081e10d4012804a882f1ac43b1440f8f621ed41d883a70ce207ac1d9c6170cd50b5e1f7863e826b04d41f781350c1e105a09ac04b00ae1ec43d787b3195201cc1d985f7074e006401081271506053422286210c4631e45a7800b081e00344c08a0508f20b7428e80830fb6237c3f780d50132025c16b8c9517e20f040b28134888b1ec43d785f7009600641d383b30042049c54180230762127466e8de50ffa191c26780b90506366c0f584448c8f012c0128e5d004235ac3d887af0bee17bc735856b1105177630a83cc893b383402587b10f5e0e9c1cf802100460c746b58de505f6316a222c1cb1761109691d83bc826707ac411404b8f621ebc3d98ca900e604cc310862318f22d3c207800d001628144c0814f05ba147423c849d0f5e1ec403987b3195204cc3108c790c462d3c0058981001a281420783b30bee0e9c017804b032e1b1433a8425012a04a45418031012e2ec40b28bf0884b01cc23c87b10f5e1ecc6548a050a3a0b740a787a501aa1fc446288e10d39012e01780730f5e1ec43d98ca90266188463c8623169e002c4c08479001a281428e82dd029e18042fe861f07ea103c1d985f70bde0ec41d683a703660b5c06a87ed12021f64041804b084a02cc390812708b603c45008c8a884b00bc3d887af076617dc1d883a70782320c019803515062ec4093802703d5012e02587b10f5e1ecc65483ad074e34ec69c829d1a3e21945f882691a490b5e02587b10f5e0ecc2fb83ad074e0254094829d1506025c5f841338f621ebc3d98ca905ae1cac16b840f02660fbc21287af0f6217744c081510c8e23143e188dd11be240c3f887b319521e943948b4f001a06b4502851d01aa1cbc04a84448f8701cc3d286a08e53061c3da87b30c161902323c7af0f6217744c082d702660fbc212840f0f6632a403987a5104a238434f86750d8a05d40d18b4f05b606422eec7b10f5e0ecc30083b1012601142ee8043176117763d887b5038e19c2223c0990b06496a212c04b0f621ebc3d98ca900e60ecc30085fd0bee0ec42ee85d708f211c44c08c830126002c0048051009e00bc5a78a0517622a0c16d833924b602643ee413385ae103c03987b10f5e1e941d986010bfa17bc1d88d0b07ea390422381330d3e11e423584711302322c6418093084a116a099c2d7009639f420787b10f5e1ecc65483ad074e237447188df10da209c0998a05001a2d3c16d819302b6035c69a829d04de2fc2099c7ef195e1ec43d787b3026632a2207c0730f621ebc1188233169e002c4c042d780961ec43d787b31952)) (q (ReplayFast.packedGroup 6 0x85422b868e8f7312cc6354429874e0e7c21445678966319a214c4170ace0c72201c6810f6a1ec41d883a70f72100c338801f03d5100e3dc84290c0e47a43408dd10f621ebc68c8e330ec2100c3af864f1c51346634086531ba110a634087b50f620ec41d3866b0cda10a40f547b9a3d248ec71286811ba238642fe860107ea19f43da87af0bde0ec41cf8b9b0c9e194c7148e330d1e115c58086b1042a388c2838e3109e2065c3dc46f78e3e1bda580c6b71601345e24a826924a5336666c8d170d02194c6f74d178cfa0ec41cf8d170ebe1a04012821a9a2f1ec43da8613080a19aa66cc7b50f5e33645a7802b19ba1a3c22b8cdf9a32000c72b4cdd9bf2193c7434cd98f6a1ebc3408def0c9e3a0c34784571a2e000c7264ccf881a0eea5dfc67d0f6a1ec43d786710cd606f43038762977713a46144b9d8966124a5cdc6170c112d66324886895e339ac2598e7c950306041634a7f84d248ca33ec67d246a1a0453f8ddd0c9e398253fc64d246a1a0432a8de8940348ac492497790be0f9a47fce5d1c760f7c70e486b9cae38cc1ef8e8082671ed43d886010bee0ec41d381328cfb1a0491a87b50f620ec41d391e9247648e44358617003e07ac338840d0cfa39ec6cf8a7f0312061c0c08dc28cfb0e9c34083b103d617f430083f50f6a1ebc47f88d512ee2a040e5867d14022d62540c3b1075a0e9c1cf8d9b1b160f7c6c8497787620eb41d3839f19ba33641ef8cce8cfb25dc3da87af173619f45ce4a7f8d0237a47148e471cf6367c66f81cb12ff0f7c91e486ba47648e42fe860123d20fd41fb92350f6a1ec4336866b038e1034214886b12fe23fc32788d492ff17f430083f50d0237a47148e471cf6337c1ef83bb15e229fc54088730b620d8c3e7803d0ca611b40308797089a226c492486b874e1a041d8886b03d523fe3da87af11fe25dc5dd867b177d21ae435897ea4771a043da87b30f620ec41d3860b0cda19ac3208429035a07aa4bfce47000a25fa435c1972476193c435523b8d020ec41d683a7073e00143278c10a47317bc3009235004a118291bc087002548d63da87af0d2148b634687a2a4530b9439d52258472006c04952238126090c00a52178246049c1a480b6a42b17cc2f5852b0a4a480a909c5970686049a908c58b0add482e35c828304bd086610c821b046e060a903c377028d47f635b8565094d47e632491f69a930a7c6a451f1853e060a8f5c4e9095612928f2c5651ab547760028efa9acf0d1c11a83b49acb359c6b283b49837083c60d51d18e3e18b28e1c6ab0dc21d9a8e0c1ad0c2205ba8dfc4b30d993a2e150824c9d0b141c0624e7f89663fb264ac6b904fa3252739c26302e138b606b80b69c1b06640c04dd99ce61e5a6e6c4871105371e274849490ff1d9c3b1837510fd36e617287389b5b000c7a54d798996129a0d8c1b10e7135d6244852707e9156e2a9855b0c0935c626484a69ad718641e54d5b8d6e12a26a6c1a1055a060a6a4c2630499350e1088d3b834606020cec201033a060269cc4b7092934d63558a689a630fbc6e64d2d877600f43e9c7d310f1349616e88609a3f203c1ca4d0f8d7233a2685c0011ea1341e44d88bc99ff12ac1e74cef8a461ce2674c60f0c11338e06b8014997709a41264caf8df61bdc3d3835f19532fc43cb4c9999320bd2653d05f00063d12652c29f1947061c0c14ca18e3e1b2a64fc15702a6031264ec19703053246648905a993312ac24a4c958616097a648c0031e81322e0cb816e99131aac3b487670f3a1dec1da4c8784d60932642c61d02e5320e146817299031d443044c7f8c0e05ca63cc59d06a204a20cac195030131ce3658c71918220fa637c19702d531960cb818098c72c0c40d4c618422060262ec26718a5316e25b826b24a9315e1348c53a3ae0932617c2b903092cce35c8b3290971aac4254c2989661252613c0d701652fc6461892696770a7c37d4b318c3a0f3a58bc71f096e1b2a57cc6b90636097a4becc530929247e363824e92271ae412f490b8a8a1262484c69d245622f2480c6fd09321e2c29a87688f830d7c745423184621f02479c14d23d5043e0a6810e91d30d649034135829e04d2472c14d12f91eee3d487ba888f145c223433b8b060cea46fc14d167523563408b3091a71a0457c40d58a2e03523f8c7ad0fe11ca62bf87288fb71ea43ed48cb8f562c5a462c7ad191122e63d99212910b0b9c613486d8f6636b2397c7ab0e5d1cb63d5872c822705340894111829a044208ac14d02291e563d387948f2f1e9c3cb47938f4e1e4a03fc15100fd1dc63d48770810b0544042408182a2020234dc7ad0d351a863d686a0819f053c06740cd829e0332069c14f01a51dce3d487728eef1ea43bb476f8f521dba3bac7a90ee91a763d6869c90b721b442d483990da20e2402c86d1009217e4628884901f2314407484990be21223f4c85f0fd11f4e42f87d28ff322e43fc47e791721f9a3e8c8b90fa1226e46f889a9123237c448483b91be20ea41ac8df106922c648088b091572404455488192022202428c90110a122d648988b4911f244c44748579226215a459c91f1165232646a88e88fcb23543f247cf91e61f3a1b3c90b06cd231e48588ca9183242447248bf9212232232bc8d30cad179e46385e6917b23042f348bb917e179a434c8bd0bcd) (q (ReplayFast.packedGroup 6 0xd4c16591f6950716243248b0910661dd40898301039908b6116869c94fb17041ba87110f3d18d631a860894cf047c0584a058f86138c27385030d66162c2544a01a45e489a03ec80f118601f409c49038b862f0a47fc5310e7923562b088d38d6e129a454c431079522163518692855f1a8c33741a183420abc0c1404b8096359a435c04b1911156e025855a8ffb012c3fe472b80961caa302c04b11090ed60259204864f012c302432580960ed214dc325072e0c9a14cc29b07420a62432c4f107b117be2f78aec90a3038c533482f90ee23aa415c6cd092e20a658188ea8f93318c24b47b59ce20ef23d9c3650f2d1ec614f84e918b51ebe48e87968f2729b457080e118791d7e5048aa501ca2a623a0c08700211a06371867d8a762002300c8c711e218b465286fa8bfb0b7428e872d0d3e17de91589028bdf313c0708a7a8acf0ae406144298a8a125a20bd1ef11750ec625983bc875b472c12643a78e862b6218fc87707790b5e25583bc837b1bb43ca4133832e0052039c1370f8e179a025c681009606f416b8e5d02660f6c3da87b10f5e18042fb80731cd20c7c73283b10ec61d9430386ab0d721adc29a866b0cda398c7038e5b08521c7c24c889f113a23c44608b1d075a0e9c21a824b0bba12ac36543b185e2012c16b80731cd21ed43d884170c0e1adc335866d074f10a40e382d70096396c6ee813307b619f40f686010bee0ec41d381bb075a20c421a81eb16063262214c31f05ae012c2144417a3ce0b5c02581bd11fe04ca18fc2d7009601cc7348417063e159a039c04b00e50eb602581bd05ae04cc21888fe873f14ec40642d78caa0b5c1cf875f0d0219346f4439f809618042f7845918b2116a16bc68107620eb41d3839f0caa28120dec13307b622a2099c7b50f6606f430a82d70265115e1378160826706f430a867d0f6a1ec409981bf0cd904ce099845683b7072c90e41bd826606f40ed84579bca012c74741db8f6a1ecc3d8860b0c82061c6d181ad243619b420681c703b648f46bd41db9b4636d20dec04b0f6a1ec430085f7037a182c336866b03b610d20dec1330096397432884571d0104ce3408133009617f418f81bd1bba105c02586531cd106f609985fd063e105c32881bc863f092402587b30f621ebc1d3839f05e20c7c18e86b10ec21c4c38a85350aca13a414f91cf1cb619546f045fd8266159e579804b07620eb41d3839f1c0e195460f44038d522042099c681026619543268de90ebe19f4201804b0c0217bc22d440387620eb41d3839f042228120dec6551bf104ce02581bd1c3a100c7348e650cfa07b43da87b10f5e17dc2f783a7073e04cc72d86b7243e1d8c3b08b9b1b7e0bc42b28d930c12184c731871f0ace21dc1dd83bd081a12ac3388bbf23ea071c6ee831d09d206ec415882911e2475437d8163053e098c12e45678e3e0bc4025867d03da20c446788eb11ee18b40c38183053e070c37d8ddd09d206ec252815d076712ac6504133809638743d887af0bee17bc24784571bba04cc1d98d930bfa21e43df88490ace381c35c87630ec20c6c2b5456780961ec43d7856705e206e43b181630d5609a473145fd80961ed43d883bb077a1034259866b0c26398a2b3c04b0f661ec412791d304c6398c30986ab0dc9115e02586010bee2efc00e8434837b012c0de86811bb906f602584031cd21ebc3d88e650f6a1854336866b08622d3c731871f037a1d8c35c8e070d6e1f2429a83b1074e06d40f58567113e229c46388490c5a061c0b8826308ad159e72d84290931115e025824d1d160a7c0c18dbe837b012c3da87b10c2a19b43358431038e19f40f683b1074e0bc40de8ddd03d618240dd86b9105620bc70388c7239618b412781871ce50ece3da87b10c2e30b2099c04b0f6a1ec430085f7086a0ecc0994429950638ea201c04b0d0201ce32986511bb9012e3d987b10f5e18042fe91e919b21a0491d83f5009601cc39f8c350ca637946f9871f18ea1d0463b40738096100c2fe860123d248ec1fa8cd90d7e17dc2f7842900e63a0458084dd0a0e2bd45788c6680e747a466c923b0806012c214856700e61a043c98b0119ba115c5a647b994021a723c9c429009619f43408d1902ea17f430091e924760fd466c86bf0f6a1ecc3d785f70bde137428387b918ce31b46358c690b5a1c7c39286770c461e4c58f892302fa21445ff835f05491ee602591e919b248ec20184290ace01cc34084b31bc2193c7368457000634222b3c5fd0c020fd435f87b30bee395c7208e4f16021c7c26e87b91c7d10a6025867d0d023464201923b19b21afc8f487b50f661ebc2fe85f70bde21ac58084dd0a0e10a47208e3f1c9e12cc38f8c8f1926323431286f51672304c0cb91bc885347a466c923b0806012c03988d50c9e10a422b83df169501ce2fe860107ea1d7c03988d50c9e10a673d83df1c8d01ce3af86810d7e17f42fb85ef19ba2c0426e850700e639b453e856680e717bc2fe85070c9e01cc4698c5e809719f43408d19247647a44328429186a012c3af8d8a986b2354329886a809719f43408d1910ca0e9c1cf8429063e17f430091e924760fd43d887af19be012c61b87411869337e6c584570cfa1a0468c88650852337a6c5c6811b16192c3298de89b1719f43408d1910ca10a466e4d198f6a1ebc1d8839f042e) (ReplayFast.packedGroup 6 0x4afc6af879b0c9a35b295fc15302aa04046bb92bf081600ac6a392c30ed24b143cd864f1ad94b162ff85f102b2180c1ce81571b161e8c95d86090c2a0fd400852c38d6e1ac4742c5ff0be2054c0ab8e84a57f054c0aa81011aee494c6b7840d0846354446983bf10ea228c95f92c18ece19943b452bf8756054c1d283af073a055c35b8d6524361252332c66519014af63b387650d62362a469c3ab074a0ebc1ce84ab0966234c6b252bb8c161a8c615920d0ea219aa6a0c15302aa04046a052b58d66140c2544d7782a605540808d77256a351c01586511abd4ae6201879ea41b1a8c3484d41a41a350295bc2330d39242611984791211349628e8d24a56b054c0aa81010ca635da959c8b70f8e04da33ec1130cfa0212958c57b0e92153a957c60d0e6218fa42cc209030101f61ab807d10b20c12906c0051aad2bbe16e851d24190e9e1d387490e8a2bba1d3c3a715a14ab667e92ab800a33b294cd23f0fbe4a6222cc5f10c061162954c5e70fbe020a3d9c5b50f654a9e09687ca94f729ec23c823310c20e540848c9b244d29ee1198a7aa54b08cc28e82dd067a4a9453dc131025e0e543938c9b14f54a9619e858908f208cc28e82dd10c2179c09687df0dc6041409a435d82a62b440aa836506ba01ec94f8bfaa537326c393851b25354a8e2ff815305b20b545488abf0dba21b294ec5ff0756054c494891b0f2a1bb439c86bf0daa4a72950c5ff0be20eac1ce87050e7649ae9358738a52f054c0aa835306b22b0c8ded29f00f53a4616c822f072a46f439392968f23054c0aa80e1253e01ec0ac896508f20cbc2ff83ab02921f7439d8db9250a2bb43b2861f0d7e3a443b98917123248ac46187911cb54a7e2ff85f107560e74383873b24d636e294ec77315d94a6e23b9299a44e4a5e0828084a52b491c91351bd845e46f2949c6dd14e54a4631b8016a51f054c0aa80e701ca1d24511528d82b2054c4ac823315a54a2e0a9815515aa038c532485182a60554428528982b2054c4ac847908da2b4c3438acaa50f054c0aa8157131a038c4d54a7b8dc604149134a7982b205240aa815714c229ec53c894f133229dc17982f90f520b74119847908ba238c34e4aeb94f20384575528581c21624576528382a605540ab89b501c2266220bc7ab05ba147420b872ca503020c29d885c909f213c152527f859e347e68f813aa4fb054c0aa874d0e8a17ba93dc15302aa1d0c428c85115ad49e62f88603004600ac22f527789e234e293ac4e91c8d0c26184825ea4e7072c0af5271829a05440a589470012284a937c7f701d5384e0a681510071369670982691b4949b62c88126a4d734d43cf52698a1a16ac2f3405380a63782933c2e90dba1cf2932c2c51b35498e4418481091a1a52930c34f046a07aa92ec6b10ed137fe73585471bfd494e35587790ecd492646388149663079c30b8e6d086219bc5988672a487187426783cea48317243cf523b8966328266cc36902e633649225239896a125a91ac1cb23c2058c917c7e5103148b63cd868ea43f0824349521d82b2055c0084b9d896630945ce521b89d20312902c15302ae0b1406151d7a3ae093a8fac7310dc947a60888137097e1fea8ded227248e490a747c37d06fe496a743c5b506ca04e2741c6af04b90c7e18f88469d0305640ab8187002d39f604c80970f69335e0028cd69cf71ae418587629c33120470c4e7385ce0b7c0c14e718c0e0d1c1a586729cdb079c0b94e6b8a8e1262734c5910251399600780150916220a696c4111a59398e16f8e618c2e05c272ec015001e148424583269cb708cc23c869e8f970b7428e80d30f96020a72bc5210a0d0db635d8e5b04c20db40a385011cad396e35d83730182051c72bc5bd0951393e2a384969c9b06140c1825d04c20dac11b82e705020c920f1c1e503be0c920eec1dd03c60c92723c495184b30941de47ed86961fb2720c877119d207e324881e9c7f148c39a4e3b857e0612719c7e910f138360cb86111c1a05c4645818306e20b7c0254e318c3a05c2099ce23001e1fcc0994e2986f617240a34e2598de0b7c64e4e2385c6060a70ec1d70c2e19ba70cc23900de024a703c5bb0eba1e7a1bcc3791b1537e61ba879e9be716dc19385210a3e0bd266fc5b719bd37be20883ba9bd3075c30b86729bcb170c9034de18b3604a26eec871077937462cb81289b87125c6dfc829194136d60d481709b4712243534d9f832e307a6cdc2110309364e2c98326983f05bc1a381708333185c0ea83a3072e0714011817302de08741a58199183d364638a871b0a461cf26c5c5c5245935ee17580c29acf0f7c1de4d198ac2356a684c8f51199337e29087fc99bb0b94914873d0e06204266cc2e1191d32661048c99177e0dcc6494c998b8e172434b4c93804e051a647c23d06820c92646c4bd0779322624b8c778fd2229a63ac15902ae31d22b3c15302ae159a63ac197001d31b626e881309bd31ae453849498d305640ab800e98bf1aec2524b318696197c3f68b3098b319b4337834b186b16643c44c2d88fe1a2c11d86a6983f19cc3368c13890a1a9a5dfc20903092d3630a84cf079e0f3425284a707da16dc3fe4b4b8f361c4a59cc0cb053e031a580c6b904b92bd61728db90e7a1c0c6154af38e1236e2578c5230e752b6628186b3094921b6176886c8597))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2435383858f422eb43d1410b82ae27a41ae88d30a3a1eac0988115020e05644ba814902aa180c1d786dd0c3e1a9c085845d070a246c5c0803119c2015432f85ef0b121dda085c15713d20d74469851d0f560454083815912ea054c568807d02920554115822517022edc08586630d1217bc61e807b0b121ddc23985b516b11b763d587bb0e5e313c483866108ba08ac5c0435d82620454083815912ea055c03e85ff075605241ae86dd19661cf430f8179189622e494846dd80fa0d740988115020e05644ba815713d2054c568814902aa184c9298c4d00f61e9c36e8c4b046629ec22e85d50a2e246c62187770daa313a36ec613179d04c608a810702b225d40ab89e902a62b4403e814902aa0e3c16782dd05aa18044698bd3253e01ec2da81310dae1b742f78c430b12145c04c877711ca2464018803311862e043c984790cc6312a098c15713d20b7446982cf0c0217fc57a411582ae27a42ff86bf022a0b3c16e860115ea234a08ac3a50bf21afc08a8c4f0f12055c4f485ff0262025404c8c4309ce138446fc6150f6d04c60ac8975158a2e04115810702ae27a403e81490262177c2ea851d0b02234c401835d072904c60ac8975158a2e04018822b02ae27a409885d71ac504c60ac897502ae27a45628b811402160208ac15912ea2b145c080310456055c4f48589022a234c28e82dd0262025474788de8263045446986c118861b0c5e9815713d20b74098815912ea2b145c0803104561afc083807d0bfe0eac1d285f9053a139c0ad83c1039e30cc94d8836822b1afc0ac8975158a2e04115811518961ea4083815713d201f42ff83ab02921cf41ae88b90c6e2c6c61982d925360e52098c6bf02b225d45628b810456045462585ff075630f409888d30e7a22e431b8e81163504c60ac897508e62b145c0803104561afc083815713d2054c568807d0bfe0eac1d285f90d861b0428e82dd17a6310c0988095053a139c0ad83b7218504c62c487a911be04c44794ac58d7e041c0ac897502ae27a42ff83ab074a042c2f78589070a0e2c11782331636312c45c866311a630f4361851d00662f4c0b2829d012a496a1c2c10b0bde16240ac897502a62b442f88603022a312c3318c3d08e600cc1c2853b1122020420c805700ba017c1fb8bb718821a2c22f438582b225d408585ef022a312c3318c3d00661974083815713d217fc1d583a50bf2200432382a3012a02645e9829718862b1427041158b121ea4083815912ea055c4f4815315a201f42ff83ab02920554952847911a61cf41ae861f17da2384471922b0e4e11745ca82cf16361804436929f186601ec28d85b51179042e083815912ea055c4f483a50bf2198433487890cce312c61e80330b0e042c4008115012a0e1404b8bd2870b0eac1d28c0b052d042e0ac897508f208cc2f886030a76224491586e308321a7402b844107ee19d422f8c40820f01f41c283870672042c19a8107067a2e045e98c4f0cc2312c0ac897508f2055c4f485ff010a358c39385170a3a238462188d30d42187c9334cad8eee11cc5ac4179846611e40bc4c7d82aa05644a78a6100fa08ac1198a3b0cc229da626c5f1073a22bc3cf4adf8cbe49ea456c473006621a444784188983054c0aa807d24a630e43b780e30afa4a1c35f81570daa1b5c05a8acd156a145c04c82d509811dbe03e8c39250e494c35f815302aa055c560807b0ede1b5436b80b514be29242bb851705aa026c260cd3d0a8e1304456923f244d1dbe0a9815514220d942d48159129617fc1d5815710a249ec2bd876f121e245c48e922b0f2a1bb439d861f17da2b7c5314c39a4a61afc03e85ff075605640a9815502ae03940738947158201ec3a685a706b230e451183310ee2243c48b891d24561e54376873b0c3e2fb456f8a1e9873054c0ab815513061b5436b80b51432283404d8d3c95d3054c0aa807d24a62b0403d8a1d06ae4a0c35f814905e649f417f86d50dae29cc52782d5013647dc70a827294ef054c0aa8a7701c22ba25e7c8af15d52e5616c808502161172575c5ff07561cec0ac815715bf18e49484ac18be20e7495c48d380fa234c62645ef80fa054c0aa85ee94df0d643ca4a538bfe0eac1d285f9012a026404b829709c22f3a4fac3af073a0714011821c92f7075c0e2497981c2293a469c15302aa2baa300c07d02a605545fd8ac101c6294a03ec15302aa040403e8cbf003a351c00f86551abd01f60a98155020235dc9298d6f07560e9430185f9075e0e740178d41257e01f421a861525821ae435b86b11a9635946b9860111a60f342ff815302aa17e40ab84ab09c2125445380c3016221246a448d38c0617e421a8bc111a605540ab889f092a12dc0598d1a91a70f6c29b83ef1ad118060a98157243501f60a98155020235046bb92531ade0eac1d283af073a055c4bd86070d6e1ac46b28d7300fa0f2c67f921b07b6125444f85370f8635a229bc71f0c0101f61d585ff1aee494c0a9815502024afc6af897b0d621ce41ce83a5075e1adc6b28d6f0e7e32b40ac81490bf2055c6a884dd0822234c61c8c7b12f229ac56f89f518fa0cbc2d485370a3a195403e497b9aee1d9c0a9815502024afc6af92531ade17fc1d581591ada35cc39c8c2b0c1235a430a86670e3e35442088b9512f600c45374d6d9aee1da40a981550202) (ReplayFast.packedGroup 6 0x17bc0aa8159129e08ac51d807d14c208cc53b866314da161423983870726054c50e81490fd6491c32488bb0eea16cc0848a70825f04bc0deca0301a5043628e82dd249d042e1d7839d0d1a49e410d407782aa0564040894f02a6287402c807702aa0204530807d02a628741ab8157133205241d285f902161cfc17987890c26313403d87a70b6a2ba41d3410b80ee04340aa808114c2054c50e835702b2253c2ff83ab0292020c393810b05f2234c39c81bd0fba494c5278cb506560e5217cc15502b202044a7810d02ae1f2c4cc410b82aa0564040894f021a020c39381571332042c3e588d2821701dc0aa808114c2054c50e8357029206f417c8395065a0cac51d8a4f0cce042c37f860885f305540408a6100fa054c3d687a7196a29dc03d8751039f196430441bd82ae05540408999059e0b5452a8a4f253e042a03bc10d02aa0204530807d02a628741ab8159129e073c2e5807705f201ec20d80830faa10fc48e81bc887f073c03b8155010229842f783310f52054c50e835702ae26642ff83ab02921f5c3938649072a1dc416e86bf0e72234a20dc15302aa020450e8159129e17c4301805700be29c4230808102aa054c50e8159129e017c538805d148e01f417c807b039e01dc0868a610cea1a2c3d987b914ed0be60aa815300fa17bc0e785850f26020450e8159129e17c41ce82f914e2106c02e8a470d1a362c3d086b12581106e04081550bde073c0a985cb14c20cc43d48a1d06ae055c4cc814924fe295494f83a791a60b7468f435d901e04ea17cc155010217bc0e781530b96298419887a9021a28741ab8157133205644a7814900be49fc52a929f11a60b7494040778bde054c0aa8081143a05644a78a6100fa17c41ce873f06021d143b6810900f629c43d0879f00be100c6898ded041a01da0e7c155010229842f783310f5204340a98a1d06ae055c4cc8159129e01f40a481cf0e8a01ec0848a7100be16cc93f8d2514aa4a7c46941098e7e17c41ce815302aa01f42f7808114c21d1403d879f0f4219d42ff83ab0212100c53c873d0dfe30aa0e7c1550102298419887a9021a054c50e835702ae266403e85ff075605243ba890f1232246c48e845d059e0b7416a8a5511a6293c94f807b0b6a1e5446186ed0a2e4a4c39c410d82aa02045308153143a0d5c0ab899902b2253c03e85ff0292178c2eb847308f211b43c98a7714e2198c32f85ef147a04243ba891b08ba0b6416782dd14522954469863919b9042603e85f102a605541ce873f0e8a041e03d86870f41020603e8153020e4a0c070810d039e04241bf82f9252e234c28e80810bde4a143ed82a3922a07de92380d2810301f4083928301c204340e78109252e234c28e815302aa0d6403d835515660bdc0ac8965065e17c40a48603054629dc23c835d0ebe19a43338ae10066161c0fb88e10e4e224c4618081083210fc02b83f715c61a3422f41f782b2054c4b284790be20e7495b867503ed0d7623c8031039a20dc3938084854717c41ce86590d1207de3d08d7f0f45073e0ac815300fa041c070896502aa1eb43d48a7715da197c3308ae100aa00cc655410d82b2054c03e810701c225942f88155073a08ac11282330ebe2acc53b8661021a1a24098c7a10f4604563588766821b05640a9807d020e03844b2823314ee0554115875f0cc62b840198661250a17bc32e832f25060eac1d28765074e1f6c6728919003a079c4018df70c8e0a8c17d8609012a2afc70b86af053904260a9807d020e03841979283029205541d285f9021217342ea85110a2e147428d8ae715ca234c56d92a1254601ec22e929d0e7e49f436a87888213054c03e810701c24a0c0aa8109059e0b7416a8ac311a62afc94f807b021617bc942927d0fb62464487891d021a16b4573870915d61e4453b410d82b2054c03e810701c225940a488c308f21e5453b86ed15d5042e2ff83a50bf21f7436b925d0f1104260ac815300fa041c0708965065e4a0c0a4885d08ba47dc1ca8835112248ac48d8b0919364a6c0858e91021a04544308109244d045603e810701c2054c5488adb02b225941978603075e172c08a869d14ee18ec35381310bde1dd41d386870d122444571413182b2054c03e810701c22594197928302aa198432f875f15c200c40e785811cfa106a08ac05702a601f408380e10be2180c33a844908c22b8a086c149020e0cbc8fb810b08ba246c42e922b0a7605640a9807d01c225942f88155073a043404085cb006200cc3af87930cd2198c2f78a770eea4adc39f83a70cea1e82085c15902a601f408380e112ca0cbc0aa847308f21e4c53b865f0cc617bc3af80311505041e03e83ab02b2054c0a481550c060ebc1ce815715a227a44ba8107022a04c41ae88d30f561474085861324a6313403d83650b6a29ec62586dd0c3e1a9c33a8589188230b45db84030c12089402e86af10ba49fc41d860103ee05d41634589829201f40a98ad102b225d40ab89e906ba234c3d5851d0262041c0aa810b0c26494c626807b06ca29ec62585b5022a11b402f810d04562e0433085ef0b12230c48c8776821b2174430853b021a0202085c15713d20d74469851d0f5604c4083815912ea054c568807d0292042c625823308f24a9c53d410b82a62b4403e85f102aa180c1d7839d02160d941b0807b176e)) (q (ReplayFast.packedGroup 6 0xe1c1158a310cc6198452d8cad10a104260aa8149250e05644a58153142216a40838a6306ca04bc239811515be296a083c23308f204ba066c15302aa284403e80590c26494c626807b06ca01dc0ac894b250e02043d581490af615e42bb826d10a2296c52f8a630cd21b841198a3114920ccc086405980fa01dc08480cd01c605542bc8a5b0aee297c0ac894b020e298c040928700b205640aa894b08f208cc16e851d0bfe17e404187d90e4e491c470922717da025431084e707822962084c15902aa01dc03e80cd01c6252c0838a6308f208cc2d48081250e0b7428e87ab029204ba083c15902aa01dc03e80cd01c6252c2d48081250e0b7428e87ab0be2054c0a4839d04da041c51381090bce230c3ef923f12320be4518822b0546296c32f813510a228f439f874310c201ec1b087a10d12290217cc26d02aa4a1c16e851d07560e943308851119629240b2829d012a489a151c15902aa252c1158035010904d613681550cc6197c51e877510a1042603b807d019a038c0aa8107144e05644a58081250e0b743d5815308e611b423b8a5b14ba2964331863b14620424115807b06ca0cf408a410780fa01dc071826d02b205544a585a901024a1c16e851d0f5617c40a98149073a04d4239846d14b6297432f885105461cfc3a181068547038c0aa81591296052494385a904da04d42398a5b0cbe21443318a3d05461dd2136c1550af615e4428865f14b504d6117812f825e4aa208ac15902aa252c0a485d708e6296c331865f147a214422e891b0ee90336040807d00ee4a1c16e851d0bfe05640a981550bf22564508857d019a01ec09a833d08e611e45648ad30cc6197c3af8765067200c4672844724b610c44b98acc819b054c0668a8902b22564040807700fa17c41ce826d08e611e49448ac915a61e8c3d0865f022909b6943815302b225641178155142215f416e851d0f5605241d285f92532246c47185e70a8216943ed8acb10a21e243a8810b15a630ac084410b8c462fb2066c15302b2256403e81550c060ebc066928d045608943af8aab0cc62b24239813505f21a2435340cd80ee054c0aa8a110afa05644ac808100fa4a1c16e851d0f560524066807b0b4e042c563826d067a04d4239847908da2b245698acb0cc6197c616875f10a22aac19c877506c647e209ac07d00ee054c0aa807b067a169c508857d01024a1c28e87ab02920e942fc88c312321f6c42887890ed21ae435b8a5302690cf61d285f90e7e1e2493d426d82a605644ac81490c3e18ec19e410b88ee042a066c07702a60554508857d02b22564040807d250e0b7428e87ab02920334136861f05f20cf646e8ad285f317c41ce86a3070909b60a98155142205644ac81490c060ebc1368ad30d4e4a24085426d829204b623c810ba532179a066c15300fa01dc94380810be20eac1d7839d0b9e16942d18acb159e03340848ad3025a1e8c22c870b0e222e6c0d9802502160612096c15302aa28440ac895905ba147433a92b72532238a084c603075e1a1c35340cd82a6168c56785cf0be20e7430f80cd0d422b4c35187a30e1630aa066c61f02a61694565854102aa28442be928705ba14742f883a50bf20e7446c88db0c9247bc3ed872d10a21bb43c486651b164aec3d1408180ee01f42ff83ab02b2054c0a4815502ae0204071857d01ca25644d58ad518d20424436873d11722b1c30f80cd15a64a3428d87ad17da238494d88c3059e169c8de8600821331a403b807d0102038c0a980e515aa15f40aa8603075e1afc3099253189a130403d88510b4e49ec19e8777121e24740848381251a1e5c31c86750d4d042635f808100fa01dc07280e302a62b542608851067a15f43bb89172456243c48e81550c26494c626807b24f6169c634815912b217fc1d5810906fe1e54376873b0c3e18e406686a115a5042635f808100fa01dc07280e302a62b542608851067a15f43bb891b123205543099253189a01ec3d38c6902921174084835f0c0104260a98157135605644ac85ff25362b1c31e8cdc819b11e423b8ad30c6e2b1a040c07700fa17fc1d5815902aa04243b7873d01020be4943894b019a04b423c847714c618dc52c412d82b205544a58a27045e0e5404140cd82b205544a58a27045e0b640a98a11075617fc39e861f02920e9402b805f025a29741d38a630f5a2fb40bc88e111c6326c43780cd032602540ad826d053a29221d3c5f10c061a8c230439582b205544a58a27045e0eac2ff873d0c3e055c39388e10d424a4453142f9875617fc03b876f0e7a187c03e815902a605540ab80e7140e0be49488a1e85f3054c0ab815500fa01dc073898302b2251c11782d908f22fb447088e30e4e21bc041800103210bce3a68a6e810301f403b8109075617fc3b7873d0c3e020443682f302b2054c0aa894b1422298c119847917da2384393805901050bce1d585ff00ee1dbc39e861f00fa05640a9815502ae039c4a38983143e284c119847917da146c470872710be020c00183e48213054c0aa928b01ce2882040c0770bfe0eac0aa808114ca1dbc45c408180ee01f42ff83ab02a605540738a21187222e203bc07d0bfe0eac0ac8155010229844a78077045608bc1198a3b145229dc32e810911a622e431c88af0e750426040807702aa0e2c0ab89990a3a034c040807718fa) (q (ReplayFast.packedGroup 6 0x14dc42048e79f023df47c1826907be14dc4738ca0921323fc7da864f1ef1241e17d824e92073cf432a8f3491ff193432a8f7e91d3006c0a348e59f6619347e248e3855a35ec0c148dd86d6061246cc1872465234e2fa85fb09cd232e3cd87609173067c0c148ad8c0e1a3c32c87609153181c34786590ec521b6346818490d72324650485d8e3e3eb241bc4a5106e12a2428c1f7101520ee0ab815501611f663ec8f2b04ce3e4a41bc58b09cd20d643c83be90070a7c0bf43ad82c207a61d6881883c307a40f083248fd7195400e8f808fbb21e43edc7bf10921dc23b7c76f07791f66134826f1e451f5613487708f97195400e8f7a8f833e2c32a8f728edf21e43da88490edd1eee1ef8fb31f1e006c7a08793003a3df23dcc1a310b11ece8ea91c9118205841de86270d951ea663886cc8f27151417d8c088f231e6c38a47779036211c3b8c1610edf061c8f8824c8edb0aec12e475d9ea600743a1c6551e991cbe30382c50f36117c0c1871509fe18cc176873c8e4f19347d846e184d21ed236ec2691d151b5e79386551e411b4e27e84a48d3b0c641be46418c823d42332c01f0cca1a2e00e8fa309cb19547bb44e389ca17cc2714665803e1992333c26902c1199600e80051ec219547b246498ca219547c24641800a3d2a31ec4e9053e1c7438b460185fe151c8e745ef90521b2a2f1c2ff0a8e30222e7c7a70f81085e10b81c48b531eb446e410d829e04322c4c14f15dd16062958a0484631eac118457b8b4e23a21b1c61706c5105e0a784168ae711a49344133832e04ca2b8c61b19b10b2e19582ca8a8301644354081844e020229fc2e11cc506560fd8194880f119c203410b85da042a03bc51d00ed130630c84db0799118635d84a888bf1ac45d944598d622d2a224c2090d2d041e30b810680f70dbc03d4053869a014a223c6171cd910fe1bd9240883731d470643a785de23fa1cac52315e50e1e30a88a8870b0dbc70343818d7609821bfc61d07950df635d825e86cb14d427484a886c7075c0b9433d8902024a17cc6a30c810a8e15c82a305ef39cc12e42a385720974130833f053909b62bf8418842f008c09a417d8ae617a42b841798402061209ac0d7249a240c0614131858a0612097c6b5057a0972096c5190c421cb208ac58f0f11042e29488b882130d143ab8788820f079c0b740cd844e1a7a040c67f0d3d01f611b837102fa085203dc75d0b761e8203bc2dd0e5901662f8815302aa0e7403e807700b20394073810700f6042c06685cb0b9e169450b808114460cc43ba8917245604c40aa815902a6251c33a8687256e287a040c15302aa01f4083807b00ee016407380e50216033429f85cf0b9602040ab898305ba05644a387ab029204243a886650c122854333875f00aa00d466d84190056225466482f7022904261d285f90211042e1d285f90e7e4a3c084cac10f1103360a9815500fa041c03d808100ee0164072815701ce260c28e8159128e1eac2f88149073a04241be8355141604bc0668a230eea2464461847908da287c50b8689257a1e82066c0810f5601f403b805901ca039c0a9815702aa260c28e810906fa041c03d8353141e0d54505812f026a20e417b838102b2251c2f88149073a033445e922b021628540bc812d0ebd05e601a81cc821703340a981550cbe19a40858a1e825f054c0aa83a50bf215ec2bc85771446285450c86650da21e22085c15502b2054c4a383af073a042c34e8a070cea05f44fa82168213054c0aa807d020e01ec040807700b203940ab80e7130614740ac89470f5617c41ce810911c604bc3af832d045604d42eb857b0af2288c50a865f143e1a7433a86650f4104d648d8153029205542f38775019a288a097c15502b2054c4a38149025e179c2398479142a198c50f412f82a605540974109810201f403b805901ca054c0ab815501ce260c16e8159128e1eac0a481150ebe0424097c57b0af2288c3348a14821301f40aa815300ee0164073814901021eac0728159128e055c4c182dd022a1d7c083807b0a3a17c41ce8109144604b63308667143e242433a8c810f410456196822b08b90426040807d00ee0164072815302ae0554073898305ba14740ac89470f560524198877508ba2464119822b1186287c3af84730cc62852083c08100fa01dc02c80e502a6055c0aa80e713060b7428e8159128e1eac0a4874d0b4e0d640838a230af60cc43ba89191236230c22e847308f208ac50a8a1f0cc61d7a083c05906b201dc040807d01ca054c0ab815501ce260c16e8159128e1eac2ff81490c06041c2bc8577142a286432f8669143e1d7c19681790c3e188450983c107e9041e03e807700b2039407380cd0b4e02040a9815702aa260c16e851d0f5605242f3923f02a6055c0aa80d3130503360aa815902a6251c2398479142a197c50f405980ee054c0aa807d00b2184c92980cd01c6313403d85a702b225642be8081250e14743d58149020e22b42a4854517fa39da083c07700fa0334071815302aa01643099253189a01ec2d3815912b215f4040928705ba14743d58ac9020e198c3af83390062496c04b8ab5088e18243698acc820f054c0ac895902922b4c946812c819b054c0aa807d00b2184c9298c4d00f601dc50885a902b2252c35f8081250e0b7428e87ab029203340838a630212) (ReplayFast.packedGroup 6 0x14d423091f1018202fc4c1834908c503e60a6814b06fa0bc407c8d4501d21fd43f0925911fe164491c52599a461aec92e80c124b1497669186bb029e05340a58983017e496625284ab1ad103e61be80f901fe053c0a6814b08c202fc927c0c1130503e61be86bb061203e48f885972483006c09452398b2e47c246ec2df11b939363578e4c991312dc64491e085570aac13c825ca467083c71d522f81ae39928fcc0b1016e165c09351f58d5e097a811c58b0b760c9a810c091035e0fc400b4e7d841639f2707ce0f204640842a1901e9c1f383c2a48547216947c635d84a6a3db185c33651bd857a1c6a7f1c503057a032273fce7f21c6439425b8fe29cff46f473f8fe8a37b12f425a910485a70cac16951b18d7609728d6c6b504c131fe63f825ea357167409344638b2e0492169c2d308c5466e12380928ae315c412f514f86e208ec19251438a5a1cd26fbc60b1bed447630586a3218719bc335834f0b2a1e22851c18b02c141ce2c5851f0b6e0c9a7a5cf4b07993fee06c80c69fef031c0628373058d3dc600190c89ea30da40644f4b879e337c2534f2b830e0eb26c9c3cd0796147c6c94f23a1922e560018f6090c712cc5ca460d8c1a218a748c2912489173e2d685ce8b5305442d44d2587ee3492099c3a9026537fe3068dfe9d1f1acc3b6408188d6020217cc60b05f13a060ab81550166348273ec1fd064939de1a0831c9cdb1de43b04e6383ae204a70ac1ad02e118f625982690d96125431e824c9c0f09346298847038e21dc66c4dff8d5247d268fc7790ce532d665a8d1e9bef1a8c31f4c6b89e231aa6f6c6551b3f193c8c54bcf89662f3c6354d8b87be35ee2788e469aef42b46b9c64d214d35be877864d21d135b638e86449ad305340a780a09acb000c7994a5788ea0f9452b869a9ac72f3c4534d5f89e212526a8c0031ee1352e0008fae9a933f3c3268fba9a8f351c8c886552279351e3298651226135066a091a10c9e44f26a0c6530c9644da69ec5472321349664d865120e5347e25a88a710f248e41fe83be9a371954326911c9a271a8c3214cff89564782672c4bd194133866208c8699b7193432a914a8f470b84163437b86f61e8a66cd1ed0ce5333e3558608914b22946434cc99b1a303265fd1470c9e46c265ac2670fb532ce531824c995b32b489f8651229d32b63298655235532ae8a4864b2285326e326864b20dd320e42284f8984b12cc6128aaa92e725cc0b041e983d228a20eac1d519051f2e63a87ca8e631cc438947cb9b3e31940cb8c8b030605c411a83710f95012e739804a98fb0f6c6674c7180023c92634c0011e75313e0008f88989b182c89a4c4b8c164622621c26b215d310641f88c1194130f60008faa987300047d14c33855a22e2610c08d064910ce1a18120885b10b42194bed84de2f4e25e89038822240a08fc11f06492f3e3df88490fa92ece25e91e0972b12f47fb4b4b8c26447a58dc6130c16454a57ac6130c163f1a579c61322712bbe309860b23352bb620883be915322a43b185b90b1e15aa077c0ef04a12bae30990fc95d32c0c47b4ae786e20852572cc210c8d2b8e17f913c95c312dc24b4adf85ca1cf256dc6150c2e428a56ac89111792b4e3b586cc909f213c4874ad1a3922952567c6170c2642ea565c7b3107d2b160a6814f013d2b0e30b861321212b065818776957f182c8334ab38c16184c8d64aab896610a2541c3df2281240e48191e094f7001481647d3897a1eca01fc7d3007d29e61ed801494ef1e6c3b44a71831249ca537c59b02452996137923494c71f8441f4a6184860cf252fc00f0fe60052527c4b5149d297613482fb0396475a52dc0031d3d296613482671ff529562598d6694a7061c42c4a4f89663fea524c0031e71291e104813081df03bc520c7f9108d28f6135890694770a7c6cd4a318c164112514c26702c1289e00180051ec51f2625587c8943b0614170818094270bfc6ff4a0f832e3182502c1a9051205aa500c0cb014927d6008800f07b6061c91e49e9858a060a4bcc4b3084925d625a82672465252e13784b7129525ce91780a4929f318c22b494b814a48bc22b491b8f7e115a481ce33077d239e11c83248fd7061c630468b896612d4806443388660c9a332c82f0d950c7e18f86650d1612ac48d8e731296035c3ddc295069202ca3aec2e90e791a2e00f868b1ce6007400f801b0c161eec303891b0eba252c14a834b067e192448187c10ec638a447380c5015a12923aec01f0eb919263248fbb0ca63de23e5ce7306491eee3dd87eb003e1f2a435c6551ef51fae259801f0fd51eee00f868b003e246c3ae87bb0f971f2c7d847bb8c16098c00d801d12961eec48187c1077a21ac43c865505f621248e98fb69297181c15c813504c1246e30382a305311e46303879092230af4910431f92220c7a48cd259163924462558e2d003e24443f5c7eb1f6d244625e801f003a1b5a160c2c1041e0612388c6070e221da43b08345181d23761b4832481cf0da446e40e381c6039c50680e5157d039e073897881c729245e980e3156923fe1a18124863f199430392510036007400f860b0eba1f04345890310d6195417d8fb71f66474c1ef831e90d73de47c08f7d11fe194413483df1f0a0ef4397887510d63e0a473c4e90a06239c32a82fb1f6e3ecc7dc91d307be)))) (q (q (ReplayFast.packedGroup 6 0x36ac07f8d2301ae053c0a68151022e0a3c192800119e2022449d80af1255045e0a480d7022e35f46d5814f029602dc05884d909aa10fc19283511bfe378c0d98189002a003c4d1848b0fe60514193443f81ae02c40a7815102960e8c8fc843f048603c4496443f801e02243614115869a0c9411e8114822f078c40940ff814635f430d8d6902921f9c423824d04c6078c0b940a384ce32cc6b440919bd6036c6ef8149012212ac25b84b31a46373c06b80b701660b7c1a48d311bc6028c6f882bd05860a54192861d034a003c11f816e8147035c0a7815102961bb439b871f1372250c06089fd00822f1424889fe812337ac06d8ddf029e05340a580ff057a37c408b809104c610fc0518d230e8a03044d980af13051d160a7814d1ba613c44cb80af13f1028e0a7814d014510fe06d8ddf029e053406b8d230147028c3f0889d24ee374a08bc0db029a05440a5811701ae02ec06c8947087e258208bc0ff057a37c406d8ddf029e05440a5892d018224cc49e409181fe0af46f882b5055237ac06d8ddf0292045c6be8995133a02dc0588ac50b2e267c19281270122090c57c80150f12149c6dc832702821d124cfc14d02960e8c1da8119122635146fa8e4f0a8e49bc450499d9bd6377c0a7814d1a4609bc4a589d71316061c2cb8cd3002926566f580db029a052c06b80bb01b2348c1378a0d157610fe2cb84e0822f0ad415482bd029a05240a58c21064a325408b843f01ae02ec0038a191c62138a21fc14f029a052c0588983132a030421f84e3132e268471886ef035a1cdc4ce4117876a0d3463f40ff9bd6036c0a7815102960a7c6e4899f1a46035c508826304d202dc0588d7d0b2e03fc062892d0a3e308426e8117004201043f9809308561e9207fc29f1bd6372406d899f1a46035c5088263016209a46be853f016e165c07f8dab02920dcc5118011001e149c0d284dd064a0f0c1a68172984308fc121816a958b299c6104a11853e37ac6e480db1bbe267c69180d701fe36ac12688471606125424b84e9142224cc6f84a11818a053c0a68151142224ac511c0650d85284650287e30a6a35142a285471bb637d43588769004a38a2502c0f30686303a4cfc14f029a267a07fcdeb01b6377c0a7814d053e0ae415682c5057e372407f8d23096e267e643826b06fb211c3f380a281ff37c46e48deb01ae0df407f893389e2374a07fc0ff09290df66f58149095612cc05b80b31b9e0d2414a83250c3a065c6458115847e003a07fc149113e229c4788849163a09346f182691c1a35f207cc535029a052c07b80eb1a89036e07f80f901b6372408a8d2304d6099c6f58d7d24ae36ac1be87e380421b0e0008cf086fb03fc06d8dc9022a348c1338d7d01f209ac6f5861b1b6a05cc922814f029a05440a5837d0996251c003898289970d34023812086fb05241b981e2822b03fc07c80db1b92035c05b80b1099613446f582691afa045408b837306fa049c00c8041008e051c0078a05034a47fa1bec34d0237185c0b94117816202dc0a78151029624b40628041072a47e41a886c2822b008467880031ba503fe14f80db1b9203fc69180f9049a211c3fc81151bea053c0a6814b01ae02c44d480f11a8a0bfc0744115853e036c6e480ff1a4603e40a781510296035c05889a91266019402080c101e2346401640f981b6372414f826301f2348c07fccb3158903e60a7814d029603e406b80ff015e260c06080fb01fa47944c689991bea1fb43a4899e81ff03e406b91fd016637d41a480b323fa045c08d814f029603d40788bc5135626d420787490f1226ea07cc26301b637240a6814b053e351407c80ad015203fc29a80eb0fee210c12640ff9a8a37240a6814b094e128c35b80c1053637d417f8a1081f3036c6e48d4504c6053c0a6814b053e03e44c180c1049a211c3fc80e901d60bfc29a8d5b1be903e606d8dc9015e0d2460780f90b2249b407f80c10b7a007c90140ff829e05440a587e281f335140a7814b094e128c35b80c11c1237d206dc0f901fe036c13c827f022a035c1be80af24da47c21bec14f029a05240a8814b130624ac1b9836d01120c9208ac14f029a052c00c836d022a035c4c14115829e05440a580a90fc5036e07c8e2d01f203fc511837d06d213446f5811508c20e54361834501b6369e06b91f881b7053c0a8814b01b602ac3f1c0411259036e0a6814902a2052c058894701b6308208ac37d0fc60454263814f029205440a5834301560c8c496808f0ab51f8e3f1837c94470df435d80c106da129400c87e3a426045606b80b081ff03e435d811506fa0c2457c80ff081e11848f88d791bd60e543c480fb0d8705340a587450156283451186c314411d160a7814b1b4e26a208ac0f90d76053c0a5827f050e094c6f585630aca04546fa80fd0e8a02bc05484a5136626ec1ca86c113711d160a7814d0296260c5088a23015a1d142528a7d1449158e129846123e202bc06081008aab0d2409440f981f21aec0a7814d029648e42b184a523e202fc2aa9241249d158e69180f904c62b1491c801b198e1f8c3e7814d029205446e885630aba15542b28ddb0fda00e401d81c7081a10446e784c50ce21e942448326a4830d249204dd1a47203e412984610036030408083491ba148e669180f904c62b143f187f7029e05340a58d4501d6) (ReplayFast.packedGroup 6 0x5244d281f5135606dc4d3807d06e208e410d8215134619d40ba82a7064a0d244d4815d031e20846378d3f1246236c1808797045a26f434489b6854f052c0a789a5009e0b7c1538e2513520e6e0ae8d3f05f636020fac14b029e0544496804f036a0da41a1831d04a6010404841c1809a220a074c1b7134d02460748120809f013c0488027003a008c0e081f50296053c0a8892d03ba0e6c91185f5090e049c1a683510ce10e6e0a5814f02a224b40ee800b0fe639941d181270b360df62ce867083eb07040278023003a009c0158091029e05441b98e29028e17a42f685bd0b8e485c093921307460d4404989450eca004449f8939126a1d245e08e6707f224da0e0c04f00460074013802b0122053c0a681510296260c49583731c52051c0ee89a10bda171c4cd8093132619ec11c86951a1a397c21e8e42834b0fe4733411f801e0b8408a40e9a42602da06dcd991a66099c7054091809e035c05d80bf029a052c04884ab0056047c00380db143649c45038023004e00740e081a505e203a20eec48d233503a61ea814d029634a46aa80e90fea1f846b441c1803a05340a58a1b0bc206fc11f888314160cf42468a17143e0f4433f862514ad06960a6814b143617840e282391c32024c50b848d07a2287c67d8e350c4a110452b411f829a05440a5894701b7165c013801d0245028e1dc84911c3d02460a681510296028c04889611432002400e80270046074406d4091803a009c0d280a3038203e40118151029605340e88947034a07040ee81a5014602fc04884a5094600ac3599215240636e42dd811e83bb001c05f8c5f05c617d40498ad9073608e454041d1817e048c2c884a283830f341e783db14de49c20d2c0a3017e05440a5860700461294013801d01b60f6c004927112c20484091834906860d442c8895712b21d9c4b389650d8e1d2474640db829a05440a580db0bea048c4a38a19090e0f2407c40db81b6177407cc0f91c3e34bc25e8e6e81f303e469384b71c5503e625984b51a6d036e0a681510296258450c809307460482051c6130146036c07c81a5029a052c0a889470746007401181c101260d1c1a5848d0ce1069607c83a3072e0b8c0a8814b069a0d241a8817300561ba437386af0d5a1aa4355853124520b1c0d18027003a008c0be81230bea024c4ab895112ca254c0ae8e0e81f3036c05180f9003a06940e0c14d02a2052c4a39271143228545068007077249145038d271b12099c0ae8dfb141207048fa40f981b6028c05f826301f2317c0e8801d034907460a7814d029649c450c8a15077200ac0138d271c36353c70f8545013e306407540f98292036c05182e3029a05440a5829301f2045c192837106ea00740d2894724e2286450a8a0b000e008c1dc816f24c633dc6d981f51c4d06960138120823f05340a58a1b24e228645108a15144a0ee43778e2e822f074407fc1a502dd03e615f81950649036e0518091803a00ac0488487086a16640118883233619b2048c14d02a2052c4a3859b0121028e30c83cd079e0f6c938859b009202460138122809f05440a580db1bbe024405184ab009e035c05f80bb1a4612d46e78619079a0f3c1ed800924e2258c2cd84910092259407b8122809f024405184ab029e05340a8814b053e03e405b8263050e372412688470fa2013c4968745198e00ec01c840d038e184c92f8dcf077210444d68ddb091600948cd866e809f0a7c06d8ddf012203e405184ab016e0a1c6e48263049a211c43b82911afa0a3c16f80b302920dcc08a8325009e373c1d68187002a003c1ed824707761034309866e809f02cc30c84c1079e0fac1f6804e81f3036c6ef8091014612ac0a7814d0292348c25a8dcf0c320f341e783eb07da03e41b980c1009e265c24889990b7a1ff2027c1490b360c9c0a09217009e077207cc14f029a05440a58983125a166c0278053001615540b789a5134626a40ae8d7c8147028c15c893a8147047c6be811701b6377c0488149053e37240518d2301ae15c405b80b10b2e135426d8dcf087e0ab415f80f923f20c940cd8015001e0f6c2458e47064e13a40a080c481f30a7c6e480db1bbe03fc6f8811f1afa028c69180d70ae202c4048837d108e094417881191a8a0bfc6fa8933092a22843fb80f924a510fe14f80db1bbe03fc6e4811f1afa028c691809101ae15c405b84db1b9e045c6d584d9087e1b0c16383a105c247e400a83db0fe6391c3f1c13d24351b0e1cb87e323f10df606d8ddf01fe0df46f84571853e372406d8ddf01fe37c4131824d108e0df6581893c823f02440a7814d02920a7c08f8dc90ae2098c148824d06fa348a2b8c09124ae24ea08fc6af050a15c208bc11f1b920ad415480ff1be2024406d8ddf02921b0c4a18d2301ae045c00749439ad21f8444e893d92661252361c0ff1be2047c6e482b91b560ad406d8ddf02a2052c36180bf0176001c49989628d871b0c0eec14f02a2052c496801b0032007c6a281471bb616f42a2893e823f02440a7814d0292054414f893b055a0afc0ee8d7d0146348c06b8117001e24ac0cd811e83bb065c30d81dd02dd24ee6d580051ba51b0e04386c28e8b053c0a6814b0082260a26cc14f02a2052c496800f06e61e8a07fc091053e0af416282b1058637246d580ff00321b0a08bc08d158a0a3c19240ff8292)) (q (ReplayFast.packedGroup 6 0x14e02680bb003201040268373009e06d40a7814902a2047c007892f05c201f449881b7126a03cc1da8e29028e09142de85c70092007c4a08695127e24e449b867f07f2397a026c09102a2052c0a78053125a013405589a5047e036c0a7814b00a602a429f8151125a02ac4d2823f02920d3419283750146269c026800b035a26b401082c3018a077419e926315e226dc4d889b90cfe188473c40ab8296053c029804d009e06d405580f51356063c07440ab838e02a4027853f02a2052c0a78053125a01340a4816b0692028c4d381b701ea26aa054c1510296053c029892d009a013c0da80a90156269408e811906860d441a489ab137626a40db89a7031e268c0ae8d1d01ee09d40d28da904d6494c6d0418f804201f208ec04d01ea013c02680530296053c0da80a9015626940a8892d029226ac0db89a701460b8406dca79135a00843f940ab869a07aa054c1510296053c029892d009e08fc11c89a5134e06dc4d580f50099014e06b805281470dc44734053812231e40548007012201340c780a31cc2014a051c59702520e8c1a6802101260774243867080a7063c05580a90012001c048804d009e06d40a580a3079234c41e680531bc2181c30c8a8515362a5c18483a701b6189c55340a3817e0474094834d01ee128c05184870f89047605f859b0b22047425180a3047e07aa051c14b15462a6c54e8aa501462a820c7c0ab015200240038091017e0b8c0268149069215546f08e690bea165c1e484a3031e0a4c15a8325047e091c338418f831e00840e0418f82962a840b7861b01f102ae0548009000e024405f82e3009a013c0a581c7031e0d242aa8de11cd217d42cb83c9094602ac0b7861b004203d407c922503a102ae0a4814b052607d415a8253064a08e4055418f838e02a40048007012202fc171804d009e052c0b582730686063c55b8abd156a06dc5548e1906462ae2139c0a9000e071c0b5800901220134027814b025237842fa8597079207d407a8021244a02ae13980ab077207420c7c1c702d6052c1a1818f15262b5c07b815d1a3a069413582fd1b42494c6d4418f8686071c0b5814b031e2a2407b815d1a3a06941358da124a6194c6d4418f86860e5c0e3816b01be176c1c8838d07120e0c0db82750eea243c48a885510420c0c124837d02ba34746d4818f04d605d46d082c70c261aac37287070ec50df60a58a8b150e2a3c70c8a8d06470f4466a81cb1b1d09d60e3816b02960bf43a481a502ba03dc54841a59b020c24303866d00420772054c09105c601340278151029602a44aa81a507460d341a18351069225644b3814b02a2255c4a98371036a176c1c8838d071203dc010896500fa08543a4895102ea05740c7881f0ee908d6248854c834b0dc40a481291bc2453c192859d046a19c2054c091009a013c0a58151017e258c06f85db0712174c07a8959036e254c07b834d12ca04a42cb859d12c2259c24887490a9a22cc48787748123006c026c04d009e053c0a48151029600640d280a9125a022403389a7036e26ac1a188dd012102a60d281c7009a009400c804f02960b8c05480890116019c0038009076a0c8c05580d70242048c1a4859702d60f240e881f5077209ce56381b7155907d666681cb1b11074656681b7156102ae55781b7159102a6026801902a2052c054895d0b36035c09140a98296054402681a5009e0064054834312b206dc4aa807512be009406b80bf0246258c2cb859112c207444b2849107f23962054c5e10bb60e341c48151029604840938095015202ac2cd859d12ae25844ae89670d8e127448a8d87115609d4261815d07722544006895a834b013400c804f029e05440a581a5125a254c1a68bb104e625720d2c04d004a006402781b5029e05240a5808900d207d41a68bb1099607ac5e281270a7e185c2ce83b5064a0dd43b2837d136226bc4da89bb13561d240d2437d800e02a40b841f5809a01a40458089004a00640a7814b134a0b8c00483b503ea0c8e2cd8123086a02ac2ee41f582962a6454d8a9f029e269402680250032013c54e81f505f60c0406b80bf02422a8c1a483d11c02244c72842a78c3a05ba0faccbd1aba10443d28d4e809b07d406b804d0082048409183a30bea024a026c04d03ea0b8c02781b502a2052c4a982a7073602fc090812312c60e5c1d1834306a20d242cb859112b2259c4ab896103a225940db86c709221d244aa8e751cde150410d42a782a2052c153804912b90a9e0a8814b009a254c0fa82e3009e06d4191895906d20d0c18e83b504a6255c1cd80bf11fe258c15385970b2225544b084a312ca0df4248895102d605746ca439b81ae07d21bec15102962584206800d0336256c1e483b919ee07bc6d94323809a07d402780d7029605440da8953036e255403e895106e20b8c15383a3069208544ab816b05720e6a153c40d0292453c1be8124809b07d402781510296071c1a68bb1009a25740238273836a176c1c6838902a2052c090926d024e025405480ab12ca16744ab896112ce1b1c139895906d20c8c18e873f049221343b942738d8e17842ed838d0712174c0a887490ee6243c48a88b31b0e22ac13984c305f60ee465e8d2d256107d60a78151029624b40fa804d869a01340e085f5024d07d60a8814b029e24b402781b50bca0e441c683830ba6) (q (ReplayFast.packedGroup 6 0x18c01b815702a6031401182e300b212842f88603005638dc22d864d1c8a082490f86090cba0712171c063006e055c0a980c50a06008c1c182490be20e94301839d0722037c19082e30ac20e1471b845b0892193472242e381be00dc12485ff0c060b8c90e83c307e90e460138d5685c700dc12483ab02b2054c1ce81570186003c06281a305c50a4e0e1820910fd018e0ab8153006e0314124839d02b2018c1d580c30a060b1c00885ff02b2180c0ab829280c700dc12483ab02b2054c1ce8157243a0e44061800f018a0a7c0c38503058e31d41cd83c30042018a1e1c059074a0e7419086b70c120f0c25343b5874a0e74014802b0639018e0018062873700dc0ab8153018a12848f341e984ce07a2031cce719d6018c0f4439182aa055c26780b2871b108c3d24383806e09241d58153073a055c64f80c305c7140c163406399ce099c675403780c600dc7429205070500de031838d006e3a140a9815701860b140028e8105c634821c6c063071a3a1490280051b89018e031838d8bfe17c40a98157018a100c28340639c7a05540ab806301660b8e41d84ab04c6054c0ab80c3018a0a7c274925480c734ac71e8e49006f054c0ab80c30f62031201ac15902a60b8c01a838d006e254c0318968871b05640a981551292018c4a3403582a6055401a805f00662822171c38d00660b8a1c6c15902aa25b401b894c846f1ac45cd4165846e31d40b2437d800633b20b2c165046e0eac0a9839d02ae030c163870f17350cf60028e0282cb0cf411b815702b2003c0b2837c870700146e0437d8bfe17c40a98157018a04bc283433d846e1aec5cd43238002000c6db42c385863042185ce37000a36f2184c0011b6d0b8e0a98155148a017450b42c3800a375215accd71985091e35c8b9a846f0e941d781eb048e185411b4247875e0e940f582b5046f006c30482470be217e411b86b70ad608fa15ac60b0bfe180c1fa921c848f17c42fc856f048d0a4e00781a307e909d60018e0284e71ac4465424780b20e941ce9230847f0e941ce805900360c7211bc5f1074a17e41ce86b90d7615a4918805883ff05640ab89f483eb134c26b832683e320bc65041298b3a04a20f7c6111c29074646091be8383164c27041b7831e06141bb8324834b14b46dc41938576063a0c8c5290949063e0c18237030905de0cd81ff03010546291875c82931ad43b6411fa4be0fd208ec52107e903ee28f8595064d03de1b8836b07320e5c14e82930d5e0982079c373018d03a61a587888157137c6b584e081530c2c48940818102415c69e9186810302048cb854920b102062a2854320c5014e1fc8579009f21a445a854e809b014c05d8081009a05340a8814b128e019c0a6804d0296014c0a88947000e281c0409271009e17942f08391071a174c50580ab113203dc07480f3015103a602b83e5110e21bc0c881f1089e02a2055c14b029a0134029808124e205444a38007140e17942f0838d23de220407d8a17015603a451286ed0e0e2884313872c81f705340a5815100d2251a055c88123de01340a6814b1416014c0a88947000e281c040927100ae0b8c2f285e1071a0e0c2e9868501d21bb45a489251136113c1e88a1b01561c243968a2081d303cc1f2861f0c4e28842989228815301a450b408180a6013402785e5072205340a8814b01d202a44a39271000e07745038a1f0c4a020450b833d1c3208fc5058a0901f6208446d86a081f70e441c68191032607bc0e58cb6810318940a8814b029a251c0da85e50bc203ec5128375023a02045dc8a0b0cea08e410d411d91c2217c1f280f387a203ca07dc6250bca17841c8867b0d3e238442f83d307c903a602980bb00a601340a681510296251c9388007140e03a407bc61f0c4e28842988cdc81d30534026814b00a605444a38007140e023493880f7009e06d4074814d0296281c2f285e107220e340c8882510be0f541f240f780a601340a6814b017603ce05f8a1a81d305d45738177141502ae30f862714421c2457840a98176014a048c61702dd014e0268053029a053c0a589830182265c1b98151125602444c3823f0086024c19e87f30bda121c4c9898f028e26441e8802901fa38d41fc89988123053c0a6804d0296260c027805302a224ac0da80910016122c4c280a903ba024c4cd83a3047226240db898d178603ec60785c90b8e094c4d086951326262c610867b02ba3672054c14d029e0544026892b0296260c02983730036011400f8147132216f42e3899913260fe468080031c6902460a7814d009a052c4c1804f00a603044cb8151125606d44c78015048601f44c481b7131a2f0c2f685bd0b8e024c4cc8993008a007c1e8899107f238d2029c14d029e01340a8892b029601944c1404d80a601341b9814901520b7c1a483250122022407881470bd2049a048c091009a0d240a78151009e06d4079837302920b7c19280e9022a02aa079c253140902a6048804d009e053c0a880a901e60d0c08f811d01ee047e0798343074602a40488053009a0dcc02781b5029e054408f807d0156024c2f6816b81e2051a08fc09100a6297a08ec071015503de032804c81e70134048805301e2036a074c237001d036e8fc8120815724c449781b7126902a60488053009a0dcc02781b502920d3408a83a90a7e07aa048c0bb0099) (ReplayFast.packedGroup 6 0x28b407087ab029a0ca42358b67029602743fd8b09123a12fc459813900be25ac3428b650a2a0cec43489c508d200245af4685869e0d141a58b5d06ae0d4451680e1064603ec5b485c116de13e63a687970882153a0a5c34b069e11ac5b38351145a160c387851f16c902761a5834f068a2d741ab8351145a03843d5814d0652044427c8b650a2a198c04e814b12d513e61a5834f08d62d9c1a28b5d06ae0d4451680e10652165428f80fb0a021c12235c34f068a0d2c5ae835706a228b407087ab029a143c09b84bf09f2219c23584670d091c8632f8b6089f30d2c1a78351145a0d145ae80e106ae04dc40588b10a1e0e5c2c1857d16ca2da438785eb0a4e2d7c1e884f90dda1bbc5b787530f3d1c3e1a7834b06a228b42be8b690aea08fc1a7834506962d741ab8351145a03842db85bb16ce2dbc28786ef0e1e1e64493880f026d1c3e1a7834506960d4451687ab029a19ec5b5865f16c2161c233870990ce12fc3314705826e202458484bf0f5605348f48113012a137c38288670a3214745af89c507822d84004803312d51c16234846716be0f045b046e78daa1ce236cc34f068a0d2c5ae8357026e202458487c7097e17ec23285f506a228b40a683290b0e47a40898095006625ac246848b09022dac5af8b630f5a15cc4338b670a32146c5b689c50daa189c363c50309c11b0e07080e5152e2da4321c5bd028d027619488091612044c01787c7069e0d2c04e84ab013200245af85130d7a179c3d68b6b03ba008432f86428d7b0d3c1a5846f08ea1a165b0867f8cbe2daa331cb5d06ae038409b465d88de21a45848113005e00cc049896a8c87026404e8b61097e00241e48b5f08de0ee42898d5310cd026632189c501322d92321c09d012e272a31ac25f058d18ce319863514d615dc53646358af215fc53946338b06161c2be8c7a8297052c236805f0b661c82313c53105de1ce2311c6f50f29162e0a7851d118515b62c5849b01fa15b2266c3d109f111e638285230b82188a227c479089d0b5616a84cc8c4749ac5784605830a0ddc1cb818f1ce60dac13086af0306030c06b819705390dae19f836b03fd180e15c803080970dc402545ff9ce60ae413f85f9836e030a2f8c6a30d1d17863058d128b3b11f411f45938a46031a19cc49b0dd10cd62e18506865f0cbc19c833516b915c606385678b86030a2b1cb350afe2caa2adc0011f5915560fa83cc8a9338440b14543892238848ef40f381e6051a2a0c0051d9114fe4319129096e3fc226cca4f22591356808826722ed133604d92268997119c1fc844c8943166c339449d8b4a119c02942db85b6188c396406f893a01b40378a94893b2a7c0358b54871f14240a7838f012e02645b48b6516d6168c29487ad0bce2db491f82dd01a50e3e284814f093a168c25085e70f5a0e3c5c184c381ca0d6a250c805247e1b1491382d516b9127628485eb029e2e045b48b8b17520b543d6835b244e037c07087ef247e1d7c29d8573028e2e6402b806d12de113e1198082869b133c1c140db8aca48842b18af88087035c9178043001d011e06b80b1008e0d3406d443f827a031221ec5bd0b861182216c0d701890f0e0cd819f03fd04962ce835102490ed63588a76875f1ab4266838287570e8417391f8874b147c283439d8d7a2e6a1cdc005072300047bb4383870612921c2c26104ba039c19f81fe806300c4726438380623d2a025c0310095028e01880a286fb00c473e433d8062364a0fac03103e903ee01880fa864f00c48a743258062408a191c03120e506de01881b6822b00c408a4321806210b20f0c03103c1078e01881e2863b00c472e430b8062337a184c03116990b0e0188c8e856b00c46f942b18062156a153c0310ff909d6018872a84af00c490c42538062181211fc031064d07fe018832482cb1b6429483a70e7a0ac40634159858a060c38b863305da1b64294873c82af0af48d64155854e18441bf86630c85054e0ef8245054d046e30c88ae8123061c93940638c26347a030c1d70121017613483ac806f1ae418c8260806b0c641c04031806e00d42b380311b6e008c0008cfc80b312d47234037800600d42b3803100464aaa01ac0370062008c13a4031806e01840188035047e332a01ac0590032159c02e80590032159c002803480b300c42b382b480630e940308059073a00c4010831d0ace054c0ab80c304ae046c1d58159075e48740078635036500c6018811b006e0eac0ac83af02ae487400783ef0366159c13a403180c6046c0188ceb19e6340c0aa8cf88063018c0ff83af073a159c10a85f90c0600bc21a81650be2116c01841ff80c6046c01b8dcb1c0a37f46c181558822072c0ff411b98ea018c0b2806100b2054c0ab80c302aa094c08d4155806e0cf46d8406380c20164031815302ae030c12b8567075605641d78c2b001e2e6c0d94063870601860318025064101761be8035861233f2018c15902a6055401a897100ba2d4c0188a4280bb01740308adc80c7018c2b3830b0caa0e741d583a500c6159c1d782c28643018c2b392ad0ace0c8a171c6150ce509d667a803704e9018e03180371c063a1490280051b61018e01b8dcb006e19543298e050ac2385a01bc249006e018c1718dd506420e1432a8e36870b15841c1c3b500b10c8603182e31baa194c72942e38706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c803405f869e0d2c0048b5f16c211bc1a28b5d06b200f40398351145a053490485ad16ce03ec2928b65078e026405a83b92005016e376834f068a0d2c5ae835900122d7c0298b6d0a3200f40398351145a05341d186a70cea197c5b0846f241216b427f8b6680a700f4039834f069600245af8351145a05341d0865900a6016c3c1865f16de1cf41d3873716c214242948523138a0264304870308de2d9c5ad85ad059e0342029c6590c120d3c1a5803d00a62dbc31c8af700e600245af8351145a05341a28b5d0d9e017c37687330e0208fc5b385990b2a163c286809d96c22d945b4846f0af5017e1a7834b06a228b40a683a119de1ce43138b670a1214a44e280990b5a0b6491392470d7a22ea029c659072e017c029407386960d3c1cb87ad0f4e1eac5b58b6f16da014c32c805b00bf1ccc640879e80b719641d087830c121bfc39b405387420e5c11f87810f0a1e7c39e86ff0c5e182201ec34f069600245af8351145a0d145ae8329074617a42f580d3007a2d8402d80530f4e2dbc2e482570b762d8c5b4810107f2102c6b0405b8bd60d3c1a583a10a2614642868b6516da2d9c28286e680a711bc06985a1029a19742f380570f8e11cc54b85bd0b92171c5b48b6f16c61d34029403d86960d3c1a28b5d06a228b406985a100122d7c0a68329081a016c4b5803d152e0d5c02f892900e602742f384750cfd02761a5834f068a2d741a88a2d01a617ac2f48b5f0f4e2dbc12b85bb0b822d8c0808b6707a23562039c5eb0b420d3c1a2834b16ba0e8428985190a1a2d945b68b670dce16dc2e086ed16d22dbc3a6879480bf0ca41d188050f8e044c239802f00ae024a01ec0d30b4205342de85c90b8e170c5b48b6f16c62d9c3a687a706b211a42b9850d1186216c40289270606044c311824d007a1f3441f405b86960d3c1a28b5d06a228b406985a100122d7c0a6832908ee016c4e2851b00be2a5c2de85c90b8e170c5b48b6f16c62d9c3a687a706b215cc433885b11660c1432a854e80bf17ac2d085e906ae027402f8b6304ae2dbc3d38072813b04e440684bf0a76219c1c9808280b70d441a7834b145a0d145ae800916be11dc2d0814d013a2a5c331805b021902762d085bd0b92170c05d8b6916de2d9c5ad874d0f4e0d642868bf10c45016e23b85eb0b4217a40a6805f0cc62d8c25f82570b7e2dbc5b387a70a1a219a004c32906960d3c1a28b5d06a228b406a800912d6088c11f80d301c6044c0198b6100b6168404e8b6f0b922a5c1ab8139021b06f4406409d86520d2c1a7834516ba0d44516814d01aa00244b58223047e034c071811300662d8402d85a10f4e04342de85b906162a5c5b18b671d0e0274236880d097e2db4433853b0a1614442278b65138a2dac36a8637074d0436194834b069e0d145ae8351145a0354004896b044608fc06980e30222044c0198b6100b600bc2d08b690e9a04342a6854f026e0fdc5b38bc10b861e0c3bf8b65020212dc83a410d869e0d2c45b87df0219016e017823f04ea2a5c2e3805b16c509d611f85a106ae017c5b1827504ae16e45b38b6f16d21d3495981378a9a153c24883f717822d92071cb5d145a08fc06985a10ff6247425f88b301c60d5409b8a9686ab16842de85c90b8e2da45b78b6306b213e2071c7fb116612fc48e880516ba28b406985a1029a038c5b38473152e16f42e485c716d22dbc5b187a706b21d343ca846d0a9a13ac2f3422386960d3c004896b06a228b41a28b5d06520e5c284852d0a5e17545b689c505ba021c02b925b244e00cc3f78b61037b14ec086c44f0cfd021e1ad806981be1b0a004c351069e0d2c516834516ba0ca41cb8009138a01a4284852d0baa2db416e87ab06b6037c07086c3152e01ac0058b5115ee0d54111810c80d30d2c1a78009138a03541a88a2d068a0ca41d1823f010e1fcc02b800b15ee0b640de809500d202620decb5d145a034c1ad81110a221fec5b384bf01c5034e07080e5152e16f45b44069869e0d2c1d1808700161fcc06a823f001227141a883a10f06139c1e087c316c21cf45b687ab0a3a034c233806916c5034e57b82d90b4228b40a681bc810f035411f834b069e00244e2802f0016021c57b82d900360d3c1a5832906a228b41a28b5d072e1b0c08987fb0ffe12fc923853d152e170c5b3851101a514f62d0834f068a0d2c5ae813786ae04da071c5a116ba170c2db8a9701c611ce1ab813881ab0d441a7834b145a0d145ae83290b321e042ca858f16c22da407286850ffe200458492470a7611cc0048a2d16ca271400580d515ed11ce5168b610db22d745b480e516ca053402a896b006611cc38280b5138a3ac475f8cb90a2e21a429e80291d751c160068085045e2bda36cc099001a002457b896b006611cc11780848d0b044c0888033013200244b545d58a4e14bc04c446b869e0d2c153809d16c60d145ae835706a228b407085750baa160c2be8b6516d216e411f852b138a0b744288136854f0d3c1a2834b16ba0d5c1a88a2d01c20e5c2f685fb08d6161c2be8b6116d20a9c243848508f62d7c4b58b6b16c6188402f8139101a48ac72d86750cf62dbc3a987a088d711941a7834506962d741a88a2d01c21eac0a6814b0cc612fc433851916be120c36c8b6082971eac0a68b650a2a1c2204ec34f068a0d2c5ae835706a2) (ReplayFast.packedGroup 6 0x484202dc7ff100247bc91582db0fe22bdc8dd8b5080a71eb434c80090bf60d3c1d086d50e7a014c305866f0bda17d420f8569093e1822029c3a1001217ec37386ed0daa1cf423285f506a20d3c1a58a2d029a0d145ae873f0ea61d546bf8b6f19d218c41ac84dd16be123c24d8b670a1a16b43ca8923124e22c446184f50b0e0f445b0803d88f62d8a004c34b069e0d44516834516ba0e8400485750b96175c2c185870afa2d945b08b6900a62dbc1ac805b16da14a436a823f0dce1cf42dc86ed0c3e2d8c32f8b6b0cf62d2401e892480b70d3c1a2834b00a62dbc1a88a2d001215f45b4858316ca0c8c2c38b610bb2172c2ba832907460e5c2358a970b7a08fc293852b138a19fc16e8b5f16ce1bbc5ae83590c4204b42c488fb0466089c48e896b16a22d2403586751926086a029c34f06960d4451680090afa2da42c38b610b062d9419285270a5214ac5af8b6d138a19fc16e8397069e0d2c1a88a2d0afa2da42dd87530f421e7c37686750bae1884080812c807b48ac34d400986a20d3c1a58a2d068a2d741d0839700122d7c01e807300a62dac04e806d16de01bc11f87810b2a1e142c787a10e7a2da433a8b6d0c42033402d8b6280df0d3c1a5806d16de02740048b5f00a62dac23a803d06a228b41a28b5d07420ca41d183970a1201bc03b85230a622d9c4e28099071e1d4c3d0879f0cea1bfc3838b5b059e2e6c91380870fde366c91581b317722bda03bc34f069601bc5b2850900da2dbc04e800916be014c5b58475007a01cc1a88a2d029a0e5c5b686210176230c2f38867120a238440288b300ee2d9c06787a10f3e19d4376869f07161cb2067c351069e0d2c516834516ba1cfc3a98b6901ca08d203bc351069e0d2c516834516ba0ca41cb8525138a026405a86c500ee1d4c5b440bb869e0d2c0048b5f00a62dac5b6862100de01b45b7809d007a0d44516834516ba0ca41cb80bb16ce14944e28099016a01dc3a980d480ef1e7c53e90170dda1c2c03b825b11fa400458482ff022102ee1a7834b16be2db43108351145a0534194839709d2168c2d585af0a662da45b18a970ea61e843468b51044e483c05d8b5a80df0d3c1a5806d16de00245af805316d611d401e839701f614a4069852b16ce2db43a989c50c421e843cf86750dda17f420b82270b562d443468b6280db0d3c1a5805316d600f40048b5f00da08fc037852916da1884071406f807a01b411f8509013a0d3c1a5800916be014c5b5847500e60d445168345019e2db4310877f00de16b45b38525138a026405a90170f1a1e3c03b81018bee1a6a037c14d07460e5c461814b0b5223844b5869b118a19d433d8b5116c601bc70c801d0435033e284814d0a4614c45b389c5013216b445d9247019d02761a7834b00122d7c0298b6b08ea00f40398351145a0d145ae832907460e5c30f809d0efe182c3c387a1047e2dbc31f85290a120534291853116ce02642d688c30bce23cc2d488e1100a00bc4b5869b118a0444049867b01c201ba036c03d00e60d3c1a5800916be0d44516834516ba0ca41d185990b2a163c5b08b6516d2144c03640e3869e0d2c0048b5f00a62dac23a803d0b2a03ec11f8b670a5616b43778417138902761a7834b0012014c5b5803d00e602742c7823f0a1219d430f834f06962d7c23a8351145a05341cb877f1bee1a6c399852311c21e7c5b388c30b5a2dba04ec09d0c3e014c004834f06960d141a88329072e2da406680d301aa14c46fb40cd8cea0d3c1a5800916be014c5b58475007a01cc1a88a2d068a2d7419483a3047e16642ca8b6116ca0ee4289806d16de1a345a880cd12ee238206acb6516ba28b45b480e516be2dac23a89c5071e2d9c291833b16d9034e1a7834b00122d7c0298b6b08ea00f41a88a2d068a0ca41cb80fb01a50276004803d0139034e5b3852b071e271204ec3970efe17c46158df70dfe1e7a02dcb650a2611d40a685a51186179c47088051772396c3628af712d6001c04c4053807a0d3c1a58009068a016c5b7809d0d121a1c0e28053069e0d2c5b28b6316be0d145ae83970efe197c32c879f16c20f1c304887d07721c2c5b383d122c2461417e912480a70d3c1a5800916be016c5b7803d013a1a1c5b1846900a62db428c807306a228b40a6839701f62d9c2d5877f11761e7c45886ed099902761cb877f0f41016e1a7834b0e4200f43c3823f00b60d3c1a5805316da00245af8351145a103404e85b50b5a2a5c5b380fb0a4a2d9404c80b5077203045ad86f1200a19641e3409d813a0d3c1a2834b0e962d7204ec351069e0d2c516814d007a01cc0048b5f00a62db428c846f10ce24742068787047e0d145ae83590f2a1bbc5b380fb0a4a1dfc32c8b65013202d41e383b9200d01b6237814d01ca1d3424e85a70cba2d8c2f38057100a1f1c2398113152e00cc036896a80bf169c654405b869e0d2c0048b5f00a62db428c803d06a228b40a6834516ba1bb402d823f0b3216542c7809c80b7014c004805b1bee016c30f85f30dda0d3c1a2834b16ba0d640048b5f00a62db428c803d00e60d44516814d0efe197c32c8b610c1211bc359805f01a62d9c2d68867117a105c48e8891138a1e54295874d16ca2da41dc856907ee1052069c34f069600245af8b6108de00f41a88a2d01f614945b283c7138a026405a83b9082e)) (q (ReplayFast.packedGroup 6 0x191c2d885ab0b4a08cc4008b6f16ce2da429d875308f21b8c53e8b6d00ae2d6c168806906a6043a02dc39706520e841a8834b069e0d145ae800900a601bc01e8a2d16ca160c02d806902221ffc40091ef112201e45b5807f16c611ec03b407f801217b41a5834f07420e5c2d885ab0b4a16cc5b78b6716d22a5c3a9847901821e7c5b68b5b0dda0b44096407986520d441a7834b145a014c5b28583068a0024037839716ba016c034811110022244242807796c200cc394405b872e0ca41d0835106960d3c1a28b5d0012014c037803d0ba217b423285f5145a053402b805b16c616c42d585a516de2d9c5b4875308f229f43d08b6d16b619d4168835300ee2dac242868916c200945a880330ade089406f810e80ef08cc310890c80b711ec23f8b6116d600cc3408646807b28b40398b650b0617b423285f5029a016c05a807716d61eb447988670bce00cc40e880516c20444362848301be03840348b6916be2a5c02b80bd24062d9c1fb803d07a2112a03bc079145a2d942c18465091212145af8b6100aa0ee401988f30792334202dca2d00e628b45b2858308ca053403b8b6b0f5a22f42f3853b100a113c02d811080ef01e45b28a2d091212145af83c916c201541dc80331d6d01be03c839706520e845ae8a2d00e62d942c18465029a026403b8b6b091211fc2428b5f07922d8c5b08055077201b40198cd100de179a03bc09907420e5c1948b5d00e62d942c18465029a1eb403b803316c2120c23d8b5f16c601b443388bd097e21143758663152e02f45b383d107c612d427b406d8b5616cc0368b6680ef08cc3d68b650b0617b423285f5029a01bc04285e70fae2c2408980df01c203940348a9716d202f45b392030b56114c5b1407396ca160c2fd85cd0a26145428b850b16be2db44e28b67090611f4245848908f22d845b1896b16d62dbc1ac867b00e61a14070806c80e71fec400891d24562d2472d86ed0c3e1cea029c0090bf60d441a7834b145a05341a28b5d07420ca40298b6b091212342428b5f12d62d8403985df0a32143428d8b6d16ce271436a86e7072a042c1d3858116b62bdc04a8353045e0b34572407386a20d3c1a58a2d0012014c5b5848516c2161c23f8b63091a25ac2448b5f0bda11940a6832900e602543238801100a14ec03b85e70ae616c42d285b316ce2dbc5b48a970ea615b203bc351069e0d2c516800900a62dac2428b61091a25ac019846507260212039c351069e0d2c516800900a62dac2428b610b0e12344b5803308fe2d8c2448b5f0bf611942fa834516ba0ca41cb806f112a01cc44383b707c6101c1e88b6916ce126c0554073872e0ca41a5834f068a2d741a88a2d001211940298b6b091a25ac2428b610066161c2fd848916be01bc23f8b630bea053446984df0daa2db43d585e70ae616945b3849b16d101be40287df022601fc02dc05700d1014e004846506a20d3c1a58a2d029a0d145ae87ad00a62da42be805b090611ec5af8b630b4a01bc5b385730a1a0f4440288bb0d8a220404a83e307ca0edc31088d30daa2db2037c34f0696014c5b4800900b611ec5b185a509062d7c243896b068a2d741a88a2d01ca15f43d685fb0bda11942fa814d072e01bc362809500ee2db428c86211186219c47088b31cb619d433d8b6f0f421cfc3bd80730a9901de1a7834506962d741a88a2d00a62da403786c5012a00242fd85f507421b5436386e680df0d3c1a5805316d2002402d847b16c616942418b5f06a228b42be87ad0bf611940a6834516ba0e841cb87fb16122474434851916da1b9c23c86ed05e62dba02dc34f068a0d2c5ae8351145a014c5b480e50afa0024232832916c2016c2d28b63090225ac01982330cf9016e1a7834b16c20d145ae8351145a014c5b480e50afa1eb40048465029a0ca402d8b6d054e2a5c037896b006601dc08991f316cd01be1a5834f068a2d741a88a2d001211942fd87ad00a62da41538a9700de03942be85f5029a122c2408b5f16c614641fc88671166152c24786d109c101de3d6814d0066044c5848869017a14744e2406f8afa053404a86c5161221a4287851d00dd016e1a7834b00b62dbc1a28b5d06a228b40298b690afa1eb400485fb08ca17d40a683a1072e1b5437384790e7a1bfc5b38077012a1b1458488690a1a2d7c1f484a909b901de2fd85f50952138202dc34f068a0d2c5ae8351145a014c5b480e50afa00242fd85f507420d643a685a700b62db436a86e70dda1e544908b09116a1b142a6809500e7123c270405b8b4e0d3c1a2834b16ba1d341ac8351145a15f43d6800908ca05341538a9700b6249c461858b0a1e01be4e280bd16cd016e3ca86ef0de2016c5b340538efe014a02dc0c116b5014e1a7834b00a62db400485ed08ca17d41cb805b090e120c23d896b16be2d8c11985190c42107c350856911ae123c24d884516ce0f442d584f50dda1bbc3cf8b6e80b71e0c02d406d817a2a5a02dc351069e0d2c5168b6100a62db43d68699001217b4232814d068a2d741d0832907460e5c02d879f16de0d641188af70cde28b42c385fb08ca17d430a88d309ba025424d80b116ce001c28785ad12d600cc479405b96c2161c5b686990bf617b423285f50dda430c303860b0c2e185446984dd012a126c5b387170e26143c3d0867500b6044406f8069004a) (ReplayFast.packedGroup 6 0x1a9c32f86610cea18240b686cf22861cd42f985090a4614a43c48109078e1cfc3a886b70d721d5404c803d00be01e45ea8b0d17b22f745f58bcb17c62fa41968353045211bc2bc83b90b461244710886080f3026c03c8c05180e308c60a89e5012e307204dcb2f168e2cf45928b451386025e23783b90136150a03cc22902ba01e404b8c45186e31446248c3f09220ee4852409784960d4c6c29097213e086c13884bd01be025404b812514e901e64f989f713d627ec12583b9212d017e0a789e513b6270c4f5815d0496360201ec0b500be01e401e80f90dea369474440f9829e26fc4ef89e302ba12446ca403d866616b43d3803d0452173c07c8bfb17ea2fdc4ee846f0772026c8ef40f98f4e0d643d782d2807b1e9c07c8797124e24a422e8221007a04a42bc857f166d04a65968577165100f63d388c3007a11bc5938c2d15f503e61ac835f161d01e62d687a701f21e5c493812900f22c2c583857908de230a094c14f0bb617944e789d513ae0ee40944079845216b407c879712521e9c22e832d00f2274207cc35906be2f1a03cc5ad0f2e07dc491405f8f4e017c114807917ca2f6c4ec8bd10b4e15e4237814f06b20cb4430405f8f4e2c4c595856313822cfc1af846f029e017a03cc3330452057407c8bf9182e27841ac85a7029e01e207cc7a706be03e46238c3b13ce169c2bc846f029e218207cc24b212e427c84e84b3092a20a436440b58f4e02d46008bd718ce27bc6188b21029e026c114815d04e102d63d385ad016a2f245e68b0513a60d7c1968229029e376205ac0b516322c4458f8323164502d6199822902ba053405a8bff01f227b20a6cc0313e203e60a785ce816b16b424890c11b2a1bd45f9835900f1026618e80f90c6602d416a8099065e053419289cd174a130c5bf43258f4e16b4192846f065222ec94a89ca863b2de45b78bab174e2e5c5c28b8d1746092c24883b922c903e607c82d596e22e1c5af8b8916f60c8c5c540f98f4e03e44e68b9f17222e945b3814f0afe11bc2d38a0305a903e63d385ad064a11bc07c8095063a0ca623787a7077215fc09489c716ee053c8ef41298b5a1e9c1af86f51c5e482207cc129005e03e2192cb8f17262dcc5be8b610647124437a824b22f903e62d687a708de03e418ecb7513962e841af86f5029e15e490440f988de03e4394857f15a902d65178a35146602d451f8633147228dc1af846f01f21e9c2d686f524110b0e35d82b905850c1629085231bed0c0e30887b685e709bc6508189123623b216ec7e911d90b2e11f85eb0bda0ac435b82ca85b7107411f42d987be3232168d1430e6a13141e6405987be01620f5d20b050607ac580419188b2100c304819108bd0b3e3558e6c859b0afc8d842cb8a0212a2161c25d057f0a2c1c041918c16181c1ca819119b90a2e19f80e7031e0a2a153c60f069902a613f80a8852b187414181eb04b90a2e73981fe84eb1ab43ac833884b71dac45191cb0d621e6c13987630a6a0bc448f849684af1adc1a6404d9ba600140018dab19e201346cd8de70c9a00946ed423b89fa3fea09ec13d176905261e68607094902ee92680d7029202ec2b38e57079908d606b80b7051e0a2c2fc4233850e3a0a118d22d0d2e08ec57341718966362a025c607030605c40c0804b02dd08be53381fe844f0a340ff4225834e05ba111c5fb239901b60d1806c832716f490341498d6a0aac0a482bb032609841b5818484370cac12582cb10ae0c0a0f9c52d0e7107ae1b4817302e20b8416141bd8c3a1f2a0acc26b18823a2a036c18107de1f0c009848700ce0114036414b88621f0a07ac4c70da502e635786190dd247d405c834501ea46aa09cc2690396314a09bc2df058e0e5c14a412d9762166c0b980490692049a089d057003e3b02088ce3b057e0ddc06140fb81ae043a059c0d7016e02cc73980fa821f0054007848b07e9043606b84a7094a02dc05985010692164414a82e70639042e06b81018f7602da07dc349052903c6924862c81cb19941df40e38ca24572070c3a307520a5206ac0d7016602dc08c80f1052a0b7c06140d3a15209a48ca40cfa3d62c72066c6070a06056456c40c18a06463a05ed217016502ee06b86070bfe4942055c40b0052190a04fc33f06d207ca04ecb9b03d5021e3cd8690810b395c03fc5530d6e35c203cc7a706561d346ec407786261da41ba826080e7006c00c814680df0e5c1d1821a80db08e4049406b84d6093c531809e80d319ac930866e80b7148411f40538d5a1344252403d8b6211a44614033848a18ec6d14009869e0d2c1a2835107420ca41cb8b5d145a0534004846500a62d942c18073006625ac246848b0902121c5b58b5f16c62d843d683b9007a02640368007117a2bdc375862507cd00f61a7834b001200cc4b5805316ca12345b587ad072e0ca41d0834516ba0d4451680730b0611940a6803d0bce201408880e100d2019454b403d869e0d2c004803312d612045b1848b16be12345b58351145a014c5b285830bda11940a6834516ba0e8419483970b6216ac2d285b316de2d9c5b48a970ea611e453e87a10f3e2db45ad86750dda0b443108353025a243447e822716122d44088806b00d100ce029800906960d3c1a88a2d068a2d741d08329072e01bc01e85d100b62d7c241847d09122d845b18b6b0066))) (q (q (ReplayFast.packedGroup 6 0x8b40c5861307be0cc41b383c11de10d9e2598d7a854b08b40c58613054a0cc61e08ef6854b0a94116818b06620f0477c43318662184c116818b06a61c7c1e0815b0c0e3bb41ef80031d3a008c76d836710ee0b641de84171d690d9e467864f0c5a1fac77a435383160f72198c22d065b0f04173c18b0c2a3baa152c0cd0459033e30388cf119a21dc47a80cf077908b61168ed1054a3b3476880031d32009432a8ed2854b000c0118e9884db0b6411cc82f19c908b6116802307f108b600283f91dbe00940e6c6551e0507266148ae91639062e30a818b0c160f8c11c82e704d207241d681891d9e061c77d81cd1dba193c77e800318c23a7a0e6c02314b507260c586150392477476741c9853e062c0c6c6151df6000c74f80231b363b743278efc8317062c3098f0b031a3b9c01180031d5506360c686551e29063600180251d55062e173860b07c61854134818b031a061c0c481c9197620fc3d987d309663b440e68eb90c0e0f9a0e4c29f0316182c1f182e7031a06240c381831da106360c582e704d2182c1f18607075a058414f8819119206342558ca10d9608b438e81c90e2e3c320e4c5031e19063630583e305ce062c13483ad02c220648e591d306a6232440d88770c0e2e6c309826d091e07240ba818d077e328436586cd0e4a0cc43a38585109e1dd20c6c249097a0632136c2e7031609a41d686071736184c124822d096609b40e4422d8c160f8c173818b045a0f8413481611032472c8e988c910362c0c43b83bf0d9a0cc43a385850eea245c448841907fa125c782426d897a12cc0598ebc845b184c1348161103621dc1d887b5095632343038b9b0492063478241c99e0a2b6476882a11e190636303810d1d71062e30583e30c0e2e6c309824907be0e641d882d9077a12ac0c580051daa0434759418b85ce182c1f183df07320ef425d84ab07a2260416c83b104d2181c15283ad18ae061c0c5818d039213a425281cd9d7a101c0c041c99976210c4448841118e21ec1ec800307f6119c0c0826d03da223444a8893111e207447081c90c5219e411641c990720cb43d586c1039a0e240e488690b621694221874f0cad073641c832d039a193c22685d30b6216cc1b3845c865b0cb40dc81cc854b05d4173860b07c60f7c1cc83bd095626041d88269053e328c0b08815103221ec46391cb0c5a18ac38e87250e3e11c421a84e907b20fec136889323a6214c1a982a4886b181c38b84a51e310e6617382690c160f8c43c88770f7e21240b081632146474c65d8189031a0cb41a981b9039a20cc3bb8cc5198247da173c60717360b9c00183991d2d105e255810c8733008c7628655004a3b2a173c60717363b220b5c0d7024a0054121806503660e64173816b016110562f980bc880f035c03342398c26185477f4067802a003c03382390fe50fe600080051d410fa635c876681730a1c05c43e781ea03ea1f1c3e307ce195478843e787ce009475343e39dc60f8c0158f1087c70f8c78343e780063c1a1eec3c107b90f960c8879b245a13ec45686a505610f8e001860b1d4e008c32a8ee287bb182c77943d189720f741de43c7878e2bba095c12b17690f1e1e3800315e90f1e0118b1b078e195455943c7804a2bd40018aee87830ae40c743b98a8a471a0a5c607025e0af40a5434f869e0972028c0511b990abe30582ae875f0f0c0c043858c2e182c85542f78576063e0c7860705ee0e120a5c79b08be35fc0a58714874f1ae4130876704be0d2c16f81fe874302a40ff827905522c021c9c00520390e3e22a823e8717115c6318d38870f0bac7114383854207a21c0c29f1e550dee150805c86d712dc22f879109d21c742f78d3886430c84338435f929e2b821adc2a1031201721acc551047d017e5a7805e86ab1b94374852924510d3e1458260828f3a940e58f5481270e5c1d181470bda024a1a2c2c50191052e36d8150825b1874096400b8296002a042c5e901090cee25b8158864b0c9464243398d6a46f203bc6b900ed02e626d80b886671aa4398432f8c2a315208ec47d02390cae2e4837a8653008c64c43258c3a497c3f68672806700cc1bf43238caa440218ec37706e2030a187c0051f110bbe2df85c10d2d0bb62df85c10d1d0b9623f8696800f001c06142d38b4a0b4a16ac28122da111484c423d847a004a138c5ab04e10b4e26585791a0d0b262c287ad16b21dd215fd03f09e2410a140c28104ce09a4806428198863f7a13dc2b11ab509c628683d108d2320c433424184821a9a125c00520a508a60029058844316342b585ed0869086e26786bb0705005e1f78d3103de06b4056801683cf0fb417a852b002101ee15e81570a0601ec0f341f79d1e0aec15f41e78d761c6a0e7c27b050207fa0b6c56523fa2be418d91c282bb0a1c26880b682ab1584205410785f609a43d491d2815f108c30a838d0a4e0f3a02ac5471992393a005c3870862111c0f3810707d60fb408f800b00aa0d240578462806701840198e1c829b0ae40c7860503fd04a60d683ef02a9049606b801082131acc30440f98c320eba05ac72f1afd026e012801f2446004204cc6552079025e187876280f314c4177873a80bf14fc26c914c807b00f40e786a90e021c0c1d380c6807b196401e87370d9e182201ec6590ed61c741d483a105920bbc17482ed05ca) (ReplayFast.packedGroup 6 0x18546bf418f846a41ac836901f029a11d4022848f20ae13c40c18187031e0e2c7ed924d01ae159c1d280b2831f063c605427b88f200c211ac23520de194c820802304f50a8e9068399110908d64258030829b0cf423a403188ea0a8c01882c508ed00c682a8045006241ac259901f0546415c23a906707be27a40a681870dc24142018c2a308ea0b1480f905508ee419c23a80450306061c0189051046a13a492680c71fb6032c1a74235a0ae0f7c022847500b2391c11a8fda8547011482a847520da0a8c14f83f320d612cc82b84f106ce357c0e483db113e419c0d183d311e211c21f9d06d0546407c82a905707e60114278829f087a419c02c8fdb030e11848288d8b075a12ac2414461857211d21f9c3f308e910f623a81a307e70fcc8348c6100063cf21f9cb4f19350ea6131832b803a035c02380b1016e484c0e242a3a0aa11d402282a3075241ac82b836707be0caa1d4c04520aa11d423b906720ae13c402c8fdb1b1608d62558234869f12d40cd40c381863794063433da0de326c329833d20d10a8e0c1847484ff0ae4828427981ae493400c811101861414474414d8d6a04bc151827904fe053219ecbbf20810cb61fe80d7249a159c72b833c8657068c83342bb8d6a0aec1a741a58bc2069417c42ad839e47d213dcf3d0006415a11dc4f120ad04de14884c1001a04da024c61901ae136c1e78c27016e0d24024423999c6005406c832c826f136c05b40cd824a338c12182e1036502961d880a39c82474203dc6b300e90116022905708ea000c79e8a0f004641a43279040808b419402286b308da40b403ac0cd0c1101c62308c5f00f60af47f1845f0879011680f906d0472011482a848b20d611d403690670e3e09a4124905700ea41940388fdb0532028c1fd8c87075a000c1ea8841030e3cf446388f118c218a437c867720d1028e14f823b01921cd45f386f517de0cac6cd8e2880e312742268149085a181c8fd85bd084d01168368239049211d480f905720ca0edc022906707be01c48358269090a061c0c1829f055a028c7ed88a505b1028e07d80d7098e0402038c07520ca1ab40298fdb04ce129425583bd10f21fa442480a516720932022d01f0472187c23a8b41053e04dc83580711fb6092403a804520c901c613484bd190e2afc41f8e0711822b4a022cd4d1a76068c5a0842d01ae338c007806700e204041f883f301460074022806f04f6447209bc2cd20c901960ec81c4808310b406b924d06e6003c09b82c700ca02c41d4804114bd0e562de842c80eb4194281848d00ea11d4274906520da12e4835848120aa18741ca9067032e126c0259051069a0fec7ed441b883611d225cc48d093f186c3e58474891b4194281901f072a419c03a84e920da120482a848d20d62c7447c8849093632ec828449ba0ca1aec8f3448d891a1206836839520ce01d4274905720ca0edc1ef848120d62c7447b88ef10ee22fc16c91d11fb6061c27e80fa8907098c716439588ee11d483281a3059a0e541e986090d6e326c17c906887a7187c55f42cd8d5a29a211cc47520ca0b0c828407588ea0a7c64e90650a0608e482a829f0936120c833906d1c7e415c27482cd20ca11d445c81850306061c03a84cf021501d6835871f203e41441348fdb053228a440a80030a6e3cf41e9807517c11276267810c893708e4246d055091703e483244838472415423cc06d08e908e680f829f059a414482b9065076e11e483383df090641b4240906b04d213f4242818701f63f6c11c8c8c890b474492481608907140c83244818c262ff48324479853e11de5a08474859b4194166847594f6415a239c4fd05960e8406b902088e335b437d446d800a415a235c2891b6911a60018f30884f0fb4213428b8f361164294845c84bb0a2c12e431788d240e486b831702ad11a648890250632055a0cdc26712e501262cd8049024d0236046819b001d0f861f08ed280b716dc02d4465800a413a079c0f301890e662e28398887b10f4908446383ae0c9222ec71315be1c6a1a8c35123550e3e2058451071d115e3b5866a88a712241c6444f85fe093a222c61521850c062648359047e10642544149899e0522035c10500d50bf617e911515c640fa17ec2fd088a0c048b742fda09e0bf4831444d899e128a225c48307e9111617f82fb2279110e290851f0bb910d61f5808b0021109e1f5823e85b70b6c26481550b3a0f2a16dc42105b5107e0c48382883316dc2df840a87fb10ac1f587a487f7246464343e3801a02f21f0c6551d9a008c74c80031da10f760eb8c84879b000c74c415d81ae05721ccc70d1bf10d662ac83588713109c20f823e86a702fc033403f807e0eea0a7c28723e9034628d814f08ee0342190c5fb0bda0c821a3c6270b250b2623882c8866314dc44f432d879a07041e54307860e0d1c0e242f7896617bc614415182a21c52173c76b237d062e0c5818d0c0e2e6c76382e707823b0a173c607173606342a042a58a6e3772067c71f019e18b20c6c22d06a608b419682a505ce063415d86151e010a96196822d0316184c1528ef705ee3c72152c331065a0a94116818b07123bc417b8f1887130f7c30384b314aa21c446383c11df227a416281870c5a1c7493a871686630cb4116818b1dda0bdc786432d845a062c19683c11dd90cb6116832d054a)) (q (ReplayFast.packedGroup 6 0x942b082b3045a00042818fac845b12ac0ba822d00020afe0c481751eee3e640e5842507b62d3c7d582f304523c92159c3c5056313241c7420d804a07ee0008fa683db0e2432d82ec831f07b4401404587f647ac0ac4035808a00c4159849b006a01140c7803103f6008c4258ca70c9a008c134820d00060d3c82e420d84a63d0a0fdc25d062e413a0e8c8b91b21011601886550089068642580b4808b011401a8031067a19448264045806201140e8419d81ae06820a6c2b91b35011601a818f006201140ce814d03f62d3c1068655091e0afc81d8fd92092316c652838a841b2d3c0fd806d0caa40fc81d9049208a09a461980d7020212ac6df8d5e83f7195480d41a1895604020cec25d031d011601a803111be0e6201ac035031e01140d0803103a206740c78035008a068601180310c9a291c106419d806a063c35882bb03f606743cd81a1169e0b1409880c3070e36420d0c79b0d62182c90686a3058208040d081ff0efe1d8c73b866c83f749940cec4650061011602284790061011601a901d031e00c415d8461056100d601a8469008a00c432a83e5207901160188045000619440e880231e9101160c7803103f60674001804500463d041ef83670879011632680231e86182c0228608887b2d3c7a2419d89e21954232843d2466362c8228a3112fa35340ce86a3081a07fc3bf866a893711a401886552036000c0118f3089170c341d744698062407423484798ca2418a234c18f00620ac412e84618916413c1a7cbbf10b20a7c0c3834f07590ac6158903e869f09a41a7441b841230ba103c209065500d60c780350836118482c8003040e3cfa230c3990061106e01a807b031d00d6018803520b21954821802300063cfa12ec6b90572097459943e58046292201ac031006a106c159c65120c6008c0018f48806b00c401a906103f7000c7a38023029b195482540998aa635e201ac14d031e00c404c8023006a3ce40019052806b2d3c01a864d03f6008c6488ca705660f7c18b8269000612145298f42862f008c0018f368567413c82e829384d2094e42c8381177d07ee0118469203900d635b83190d3a00d41598e7303f6060412981c483f707ec149877f03fd02660188099169e05340c7803105861954232901b208a40fc824903b07be09a400184850fd63cd20a6c317031e106c6158031029a34921e9c1a503050c5e5d7818f0062195482183170f7241c218bc64d006109ee15c8b40841b000c7a140458d4606741048045183628740e281d903fd05360a68bbe831f00c413d8479031e1ac48f3820d04f64064230818f0d621cfc81482b1169e40d48158a5510f221d418b88491146232431e902685631954018420d84f640bc13d818f00620f4c3db86b12056000c799864d20661e6c0c883e5041a13ec158808687a70f4c018446184f6118481840b989b602e4246c43124bd122e326905c84730fbc11c448384d212cc604448184ce0932232c64d0caa411a230cbad031d10f62598b4f2091054609782bd02a20ce2158c65908fe0ac43b043e58d620f9213dc46104f600c2038c50300e1063e0c780312056195481280231ac90e4e28084a285472ed492682290a420cd2114c0cd0451092e21780d7017908a65da924d0b8605aa0dec6bb099e225c62f85010ade1644613418f849610f40c78393037a2d3c8f386b9045106f621e818f072606f4247860f1a6a343c1f7846505460dec0c38238836317840d88df688f3194481c4471803a11c2125c24b006111c606b92230249063e238818f2072194401842af8bc231f41574477803a062a238c46108e1092e328824a88eb0bc40e381c488e3063c20dc1d100610fce208898084db1e8c0d2424b800a418a0e8c6510caa41320c7c24b04da07440c783f3169e118481a90310966362c81543f3883600c20e8c26d031e07440188b4f07e611c40118d65205511c60e8818f00622d3c1f984618046001463443f387e60f4c14f84610c120e6432a9045209240fc0c4846d87be033a230c6b707331954821418f8732063c125c24b2051063e0c7826c887b001483042a3800a417a0c7c3f300622d3c3058c0b031e409c151902a831f182c0c7441b84f60f4a1f9c39320310e660de8baf205d07460e8826da0c2001481b41d18062074480c902920560e6481883df04da40bc1b38b4f206909b6815902920620f7c35b83f3204e2d3c81a8269090a061c1f3826d1fad0fce01a83d38caa40921ccd019175e40bc11d90270547193481984f1169e40d4134836705ee0f6c38e8df683a300c40e883930546001482d904f03120dec1a7cb4f20bd0a8e01b827a83a307441c9824b0c1608ec69a818f800a063a13fc4b31a2d063e82f904f0966063a13dc0050caa40fa11dc6b91855074612581bd00620e4c5a781d10453001482d905f06b6413a0e8cb4f006e2c041318655208a40fc824818907be12120decbaf0451063e15082690dba381c41f876b03a10116351860b0eb61d5c57e920c806311d40c782c5006211d40de8044846b12dc1358ce0808b41b40c7829f008a415411a906704f641ac11d81c884f7127c0184235883600c20c7c031193a11d2018c18f00620b1423a418f80620a7c11a906b203e11d4022906d04f6419c82b84f1163a23e44248cbb04fd053610482a2806300c40a6818f067b) (q (ReplayFast.packedGroup 6 0x19548928089027a066c32a8189082225d47f983e9008206348e383f104c1066e32a800f226904f6002822d0112063489881cb14e2206c40b8819105a472c0bd82fb22fe01040c68035160621dc0c4802f0112003c0ba813d201212d40cd849501961f8a0bdc25102f606ea09ec0d707320f6c6718011048606cc1d582e1027908b6007818d000a4622044c0050082008c0c68089035e022488a41fb881a0aca0a8c3db045a47e2044c4650112063489280a58caa45fa044c089031a0544052812f835e4452052c1fb0caa12d40078041031a46240c48911025e00d413192350f6a029478141fb831a44c40fd84b5001e010489a8edf025e0624131836c82a302240a88655046509862a280348467003c25a818d231e462417983fa83f712d4020818d0822471c2a2846082a312d4007913b226a0bcc03c40a587b60e82044c08902a21954892408982a20d54052815103f61954020818d0d620aac054826103fe1bb420780d7057a022401a8011018e08cc2a283db09d22e7489c40a582a211a405283558caa4452052c65508de003c020913b226a3b7c06b81890e820f6c0528355227111be02080210822063401a85450caa0fa48e3446982a207ee32a8ff282a306348bf800f031a07ec804913122ce193c358918b057a1e6c0a841fb808206340fd8461804200d20fdc18d201207ec8b3918f001e01040c68f032312062406b874107b602941aa918c83f7037c0c69167005e003c0c680a92262462453888191192463c06b81fb23f24634131923a88b31954326912a88af189c17c44259606357a207d221057a44ea1f8c97d09d2035c21f43e9896601e21d0c741246e032c0c38972801f0104010800e86db05843da881b07b61f9c5008740801f00140208023031a003c5d783e522650d2632a82a6801f003c0c6803506da0d2469a8655000a183c12483971afe44e46988269095611821cbc02300810db600283490caa0d24007818d006a01041b68023169e44942a2913904d212cc8f1860b0d4620ac206845686db008c1534349800a0634007834900820d6c01a82fb03962d3c8ed918c86930634020830f804644c2007c005001e063418781af8caa459a007c04106921ae406b8823074206bc044800e86930d2432a830e86930d240c680051a1e45fa1a4c30f0caa00140c68041006a0d241adc0191e050d2680484b5246a09bc1fd431b8822478a187c0410476008c185c00522290a9e3269136850f00148b34275809e206a0b6cbaf230d013e43b8b03077e0ef424a84970b4615e4286846f009d01e65a79138808301e4000818d008200d4002865506b505760028c3882af182c3bc8333059e4abc185866a829f000418740db8c9e3ea2047c56502da2be4910831b01b60fa416f877f053901e6002842480830014000804100f2055c04780990d6e037c7c48fa70312035c07a82cb0bda03cc2818fad05420eb41318269016e13447d5408f82ae0104000818d01be3e2435b82a71f323e8c04c808f01ae03d400e80bd05963a8425584d107e210447d58ce304d22362029c40f00a6184c0a7828704e9055e0ab80df00820db4000818d02ea3e9c0c4822900e22ed4216815d07b63eb414f84e91f5647446848b1c82af037c020836d08e501e60008041084a01e45d78f891e4a3e9c0c483830c9a3eb40b28fa880f31164000804102ea03e424f84690d3a00dc0ab801d05be0a747928fa71f5604141cb83a3060e0d2c1a48e7b0312126c0d9821d0f3601e442e8a2a893f1adc674445980023e64212800109ca00042128f25003a3a845f681fc85cb1e6c172808682cb35fc2818ad902ca116224dc1b314bd03861d180e123f1023e04c86b701ea00b416583f1011e0492239c0990d6e035c41184730859026635b809882af00747504135826a055a0a8c23302a111862a28793092e2c54230447987b647448c64041800a01021aac6b90c260a1c119877906a90106020801d08d300042728425831a30e21ccc3b107f501061c5804100023a82020c001084a18540c68fa30a8a11a47c48b4f1f5609a46448f251afe3e247d581751f5a0e641bd88a7030e01044854469884a119635c91e688c3445489c86dd227510962128388808313a4020443d84de3222212c18d00020fe47d18fa5082215148f181fd969e3eaa0e9c31903a607f40e243fb969e46321f2c655230d0f162598a7e831b0094002818c86b7009c7bb418d831a00a4634431390960a020c6c0250319029e25b80a6856f35fc858418d800a063468542618d720adc1898260869f135c0fa82bf8abe0e3a09ac2bd02690ace1ed87a4831b00140c6422d84c612120fdc0a9050e369a076cd8d01d906360158025003e0f141a781fb045a35fc0c68c4f04d20e4417d81cb23b108b635f835a83f70d3c60581fb0722193c0a582b283f7302c30a83c5045a00040fd84b31f3107ee605818d0c2a0d3c0fd8001057e3eb21e2cb4f18790d3e00f802b175a0d3c012823b1a6a08b415983c5081a108c1c48c4f187a12cc1cc8834878b1a8c305806925750e6642480010dba3eb21adc35b189d018e031913886b700047d38fad06b63eaa1c5c0011f490e260008f98845b08b41a7c02b004a193c1c8422d862e2ebc106822d062f00040128fa4845b009411682b380023ea2116c7b711aa346428f802b003e) (ReplayFast.packedGroup 6 0xdea077c0ef004a05345a1849c81df008c1ad8021004a05f402b817505360dec33a82111b3600d414f86530516151c17f860101de2edc2d7836103f20d7441e437b804a12721adc02300b200840128383225e44f48269149224615141bd8d9b24ca0a7c8af84f10932229c424804906b50e0e0108435004a006424e8d9b18c200d414f8187070611e617d8251107e475432a92731e2d10d6011843524ca008c1a28478886b008421a84812106424c843901b09e20d1451d86008903194c21ac023004a425432a90be870f0094656428b85160e0c88b4015870e39cc0cf8015104e149c087430fa34a194c89c405980460162175c2f31482303202cc0251a8e009402c830f24ca0dec32882ea86f745243269158861f0164932837a80b300946568021004a0c3c21a8035093a08446cd8c611a760a7c0c38059090219448af4059a28e45247fa914109e2151c300835f00b2445c8a291270d5e479a24ec2e105d5120615c84f11216229c424829f0ca23ff42409122886b0c3c01083452036424c84a8d9b09e20a7c30082b921050c3e0128021086a0c3c0a6837b804a0dea187c37b1b36318401a829f030e19541c182fb04a2211c581830f09e239ac0f49014886b008401283451b360a7c15c803505b6426c85f90bd04b313c430040698c2a01a210cc61703c619ba07bc6750869039e15c8c2f0432039c07b8258886b0d146b9802b0869122e000907888f3421c01284618caa429a21ac3450c9e421a01fc105082200fa1a2c345086a118223ac3db0956177221ac02304c10d16130802b0046000c3268f528327140c09892b503260d120e7c1cf1d0508c6118849884c3098421a90b90caa423a19ac40d24bd02ee15c82bb01762ed492684d3066911ce07c84cf01ae127461380bd0c0e166c1e74261886a193c32690888487108c30a86b711aa090c2f68260830330b40c0434d8c321ab41a6446f88461f0a234c4cf24bd11163298f5e886b10d4327844488c3000c7ac4445800600947ac4435800600947a6441f883e10d4853443f8052407221ad079004a342a20fc00520f600946d69078881f29644258ffc87e312ac6e143e9969e44b208ac4ab01a9044661980d7184e044405e811506a212821e3c4b505fe0152127cc73049d0eae8a2865323690e9e30b844702e6075c01643a1862a0824245439981c20e5e24d815b14bd0196104923300ca0eba046c111011a07fa032c30d00c907c60f883be8603061c18043238ca60c8a1c1c6550ca645ea071c0e322890dee32a82ea86db01a461a866c86b7457465d909485d70bac655864f23650c3e0f490128603206c423815f08ea0942179c267089d0bae3298caa848b3d940078f528067075c019806123da091460942e3897a2bb2144c28924010b8632a864d0ca2456216dc6550ca24252169c3f705a50b5e1e3860885a719446a4420183fe08041d742bd87b614da159c22702e50aae32a865121ad0a2e32a8651224509e630b87ca8087010c0b74261898a0b6a121c4c5060108c623382d283371e6c1184191858a09e20c4c423088901de03b83a682f709bc3e9415b85d60eaa0a8cda3071904de09b8e908183108c171400f82b6003a05dc2b901750226359819080a7072c8ed404195d2242a007c0050112014c0078041004644d2044c005001e063402980718caa4622029c00500a601040c6830f01121adc0298071001e01040c680c1013203d4165801902ea3c0c53880d7004208a440d8435017a0f6c43b82d722fd03060c6900881130224029c005008219540a8818900a603040bd80990046006489d80d700420a8405e83ad09a209a489c417b8caa01c40bd8040818319540a88071001e01040bd8023018105ee0118ff281831adc56c850309a20a2c153408f85f600d2038c18900a601040c682671452107c40d87e7033601c40478005018247940bd8034811f066c044c089031a023a038c053031228a440c91cb083e099c044818d011e001406091e500e1066e029841f031201040c681510caa00140cd8035004e4794281913a833728a440d87e704ce05ee011913b00322b6467f8ede82a3022402080050caa066a047c005230d01c6483803480a700140bd824300a61954155804080a71954020802300a6006476f40538082008c00791350312023c0c68071227600d40ba802f04c23fcc0548053227244d406b81510451098646f8260848705ec32a82428557008c88a4261a24a2fb403c4243811201040cdc023226505ee020818d0336459c0119131048605ec01a424381be0634130824304c206240078041031a05d400c8f0314e2072c40a881b1032231c3e888c9055640248e2840d169e463413782f319ca4744255917f07b60f22155c05308f208a2130c089031a461a121c071231d05ee044818d011e461a09ecb4f228902260208023000a05ec32a818d008204f401080350112090c0c4801902f63b7c1308ff3009244e41bd833d227509862a28383087a44ec5798d7e82f702241218041031a0064010803522620bec7818a710396205c40c882d239605ea121c00f031a462432a91348467009c01a40fb81ae03ec67185f30a42149c21f80bc827b0e5c09e419b801e06348c4413d800a066c32a813c845b2d3c785413d827a3b7c00c8040833704f40028041031a0d6a09ec005027a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c8fc4211842200ac8bf4211826200ac8c381e100560fea0f0d18f04d212cc3ed88a711da30a465091bf0d96312c3b586f31c0d04c609882c501ae009c061417780b20fdc0bb823301be19340be9180832712ac088417787ee08cc06f817702fb082419488e324660e841d7832b038a0a3c64b41778c9a464c2a2831b169e4672072c0732262028e014903e80e7009c015803480b3016435b807500e644c489d88d50956134489c82690c121f6c4768ca1189901ce015918f0d6e1edc4088c4b231a09a43ed88ed0766043202cc0a300e601d402c913b224a1edc20886b7169e31340728af280b3038c35b8baf10220164085c64d230101661fb84110c9a01648cf919901cb09a438f841701c901d635b807481eb009c0c940a3899e0d34059407381321adc05180e31dbe48cc07a82cb0bda01cc47186a503c20c8407dc77f0401038e01380cf84122efc42c829f030e0ea41d640a3854e11dc3db408b882225fa03fc04100f60176011807f01160d54045804100ba1adc0be9121014608446cd8c610f6e479c69d829f030e444c88d83df019e2d2a051c07f1a36022e045805d00fe01040518d9b18c21edc14f8187053619541d6826915e5028e045834900fd022e020805d0d6e01fc07182111b3631843db829f030e006469d8021014619540c583ad04c609a416b91e707d20f7c20883f3247a21c40e38b4f118e296431580d701ea022c058869908960d4433840a39a761edc35b8655212642347628ac323ce42141ef80a31bdd038e02e807f0082098400c864d0caa2ebc8a891571dca237c22c83df07e621c443a88c71192038c7fc80fb169e061c8e8915481c7099c6728b4f22a9022e04c82cb0116049202ec02300fe0fdc145802302fa05dc63081871b360a7c085807f07ee0104658805d01c505f632a807e82ef0b8403f410b80460b6c03f40f781ee42b203fc02502fa01fc8bc804100462ebc8b991670d6e2d3c8bb81771b3631843db91e7053e061c236916280ff008c0128041004200d40be8baf02161adc03f8d9b18c21edc65891e7053e061c1179131228e45048a2846d224d08be17d8251107e47549398019031501fe020802502fa2ebc0858021006a32fc1ae913122822d3c8a282690e3e0064770807f224e0f7c242818701f63fd416c8e33176501fe770803500fe185412b82d105323fd4091810514a1042e0be8041175e009485390bd021642dc0118d9b18c21edc844829f030e2b6c56783df23a223444248021011e09420bec02502fa008c145417d804a05f46cd80411962008c14f8c61030e04bc02e83aa825f42fc329908882170d14853404180460102077c545063501668c6864d2339010602c825d004a010407791190caa45c2077c0ef0082042c8458c61030e366c14f822f00ba4532085c6550216009402080ef18c2061c6cd829f045e01748d4410b8082009432a90b481df010401280ef0082009466d864f234d0106012810b04960bdc932812f045e366c14f8211004200d41ad9117223e44842a284f1008212643c5889f241a23c458e911a86b7006463081871b360a7c108865522f245dc77784f124e620544788b1d1a7645ca17bc10b004a420c32a909a8497042c68d810b004a05de88b864f22e9042e0128059021600840bb8d9b18c20a7c0c3824b169e0a6c32a805d22710a6e32a9086849731840c38d9b053e016401a90a722620bec128883f23aa2d3c333918c82ef05dc085834882ef00940858d9f226104f625983fa8217009402c829b027a008401a810b24ca1ac48f38b4f0caa193489591551ac62aaa085c059006a19542a281770422366c6308a1d053e061c5a7824b05ee042c24b88a7109232ec8ad912d1b16454a085c4ab0216017a17bc6550422366c14f8c61030e15141ad84f1008212643c5889f11421a5c43d8683086e0f640fdc1fb0801092e906878b00820d6a0bbc059006a19542a28177045e19348ab915122aa13c438f826905ee370c22c84ab096e006430a83cf04963fe2117cb4f00b105de32a8b4f00da19348ab912b22aa13c45e7413d8536009409e802100b200d463081871b360a7c5a7817700ba45120bbcc61030e366c14f8211143a0bec128883f23aa49cc0bb816104c609a426a8f152466035c11740978efe025a09ec29b004a01641bd86b123ce0d84893813d13d2061c5a7914504d21ed45ab8a82827b12cc09e437b8536009402c8361228e13c41bd8059004200640368b4f2282451438f8269070617bc6af43838c2a12ac25b83cf04963fd21bdd127169e451413484b324aa362c14f8b4122810d86012829b0042016401a835d85f600645a7864f1e26014c8d7404189e2010437e435b80ba456a14dc025068a499414d8059068a0d6c84690891b360a7c84984f1004200d4485889f11e22d3c58e909086b749946cd829f004200d417d8251108223c45a78655217a42dc85d84f116390a6e6a1834484830304120832e84b313c4480414da3c21f9c3bb4059804601641c340efa296193489f405980b2053402c8b4306f5016601280231a8e0094010817d006a366c14f802300b249943288653222e09648a3405981de10d4012802102fa00d402c8c61030e366c14f802300320a6c2a286551dd2104418d91c722ba12ac3098110853745ec23c914883f3194c843417d8046) (ReplayFast.packedGroup 6 0x1adc6cf8cb1231a09a409c91db053e0bc417d8185030600d410783c30aca00243b34063809a00e40318b4f0e7e01ac0e6407391da0b9c703406b8396195471a8e3922fe463413484b323b6058c17d827480c72d3c0268039039a01b40e5806304d204e40b1829f102a20646f686550306231c4649189030e02d48c791d108ea3282031c655231900e60268039169e007c03990a90f6e018c30f838480c701cc8548029203a0bec3db88d51a32147c2b08ec900c642bc32790ad03da05541c78451023a026404d8fdf019601aa039c07321562d040d18b570c9e0694856407380c610fc85790a10966123c17d864f215a02d4858871f049e098c14080d7016e02c42cb84dd0bf6149c04d406380da42ac014901d05f6193c85690af0c2a108c1fe80af24be0adc255871f049e0d3c1404039969e00e402680a7003e018c0d18b411a760a7c03983531a3101ce00f919502723c12031c01f00e61adc2b080290f6e235468c864f0a3e018c0f68155071e114408e859501361d8405f886c80e7007c8ca8f050396476c17d802920b100e65a7803880a70ff43bc82408073013439f807300a601b40688b41053e01b40d1801f007204e40c58d7f0349014e02680730e7e029c02980d1803e03440148ec081a3034413483f70396058c40d87d11c2600a48298d590966013a068c02920bd014e00f82fb007209a48e9883f00a63c1c77d84b30f6500e617d80df003e460c7258f0b039602343e88877160630cc05a9233234608048eb826304ca099c14080d7008e02dc05884ab02060d0c24a8497077a00e44e484ef0a720342053c01f009a01cc1fb8029014e044c82f8139053e06140c180c3001a0e32053c0a705f6476c0e380c1186648cc07d40a785f600a4785808d0fce30cc91982010c2a108c8f3877f079e39c406084ab008e0a048f0900c811b072c40d8831108e49cc0dd8251030e063a039c01f0052193c031d19d20ba2974784405984d62c5a026c04d222a01645a7909922c201cc00e8eed0056459c013916d17da018a02cc04d00b2237c8b44059809a445402c808d109645b2046d167213200740138eed209e0404031c64d1ffe05f48b54059809a00ac88a404d809a421c03280f6809b0164046804d1fe644c40319125014e32d45d79132814f023402c804d1fe644c4031913501a6029c3268165226d029e8928ff3014e44ea069d1331fe6018c65a912480c7018c46f913280c7018c89d864d034244da031c06d226a099c3ed8b4f11da2c5c89c404d811a016403191251fe6099c026861f1a6a44e425e87db10f223b41de86cb07b61c740d18c4d0c8901368928ff304ce0fdc00f8edf009a235468c80e50956147c8f087e5103221d40b083bf077a061c20683db021e055400980bf1c3205fa026cff3224a007c76f82671bae01341fb873f226612d43bb87e723c2013a053c267169e1f6c89c88ed19c9018e046805900c601b489a4063803e3fcc014903f00c6090c89940639dbe041413380632276046c3bb91390fce029a031cedf0c2a108c1e784ab23c21f943f3881911d6058c65081c700c50236015808d00b2007401388df01a6099c0858f030c9a094c784410b806a034c085918707f6099c25b814c8217034c133810b10961934129919c821700d41338253023204062a2843c81a74024326900b0626094a046c059011a08b401580d3011a2d3c16a900d230646348ca84b5120608ca069ccb100e600ac01386b7005e023416a8299201a460c8c68fab1206041420884ab094e154c0918a4b100e293412984412339023635f8299005602347928f991f4600747508bed0465023613480d304a61afc271808d020200747814101843e00747828eb91df63c2425a844117bd023606986bf09c609a40468253230e45fc10f868b17be38e471a82690fb6078445388790dda30a41d883bf082609c2046c26904a6023411940d3803a034c07ac18b0f6d034e015826900e6034c07a917f2012463c25e8bb30fce2ebc4758ca12311034e1348253011b042c5f6864d2015016602c81772266034c76f808d00da007c00d9135226240fc2a2884b227209a461980d7032204041f8913a82ef034c00e802700563c0c326817d1e11034e069808d02ee212c89c417781a605dc898802900b2067c8994177811a034c01783f7005a01e4036913504d21afc06b80d5095605dc3df884902c232ec0c3829f00ce05fa0bbc8ed0c9a44dc0d08ca12275034e046805901a6009c0158177033e01248c6419f84d21afc01780d701c2297c0c3819f02c20eb4080881b053e12ac5818dc7249905de0158027006a08442a2802701ae01240bb864d04c6081c8ce4211805600d42a286bf04d2035c0bbc02f01c2297c0c3819f02c21f2408040d38056461c013804901a6094c08cc64d2325023602c811902ee449476f80592266007c89880d7042244e4046828f14cd08466b18aab003640fa0bbc177003a3bea0bbc177042208b600e822c842309a43ed8269114e21e461483b109d20f6c926838119c505de00e8f04811b035c619808c823301640bb9133224a0464014807901ae00bc35f826901c2297c0c38161075a206c14f8b031776493208cd131082200bc06b864d226e48cc61982010746297c0c383c522720a3c05880b7023212ac1dc803482ef01640bb8210845f)) (q (ReplayFast.packedGroup 6 0x3e401c804d02160fdc08181078c2a041a081c04d0072040c129801d08e61f62085c039009a040c658806d00220ff430a808f020f1edc32440118056004412941038206013401c88df05a5040e026806d00720ff40248fb511be192c7dd408f871a02bc211811f06b20ac2024c24301f20e3405784230482047c2ca878903120e8c0a8403980720134024808f01a721ac067c027177e2164104829f030e094c0f4826306563ca2047c64d1f7901260038039009a012430a808f004e0fdc32a80d3109635fc7c08f8304d21f6c45392771abe045436b408f87ee00d432a8651011e206c42387710faa099c0048103081d023e2a2888b1606242c24b83d709560cd42004049800e00e4026806d00920fdc043c0271211012630a83f7006a15143268d0d1f8a19441698d7f1f9a13c424c889f114221ec4788683009210ec21c811304d21c7c6e184b1095e32ba024c1fb10c900e60268049007200a47d84039809201340368007004e00a47d98f790072006c75140398c2a072c3298fbb109635fc7db8fb904d213c43ed8163114e20546af803909310126026804900da007c01a8fb30c2a10c400e925f1ef212ac17d8649109635fc7db8fb904d21c7c1274049809a012479f8fb11d4a00ac7bd82fb0ca6072c8ed8fc310963efa024c06d009a001c083810b000e00ac30a842324be12ac0248f350ca63d244258d7f1e8a3d1c1348ac11abd0126211925f095602bc1fe800700920bec3298087019e023c26b81f516060e3c046855f1d5d033e74980cf084a0232043c65304ce48d43ed8c6b010d0126003802b0232012408841199d363c8413380550fb63e14453884b03423e0493b8f82820f01340368007020e042e01a8fb31d4618540858f270092067c7db410b80aa3eec6bf8b4f1f723edc93b882900b1041e01581071e86193c79a41078846497c255806d07fa09043b5802b02163dfc32981071f9e044e5a78fca8217108c015810b0e46193c088ce9b033e3e02085c42324be12ac015806d00a6042c133810f9e42194c797410b8bc6193c7c2410380923e02047c42324be12ac047405387fa0e3405784230482014c08f877d19a503ee88e925e81eb1a8c0ab40d387ee034a071c7b70dbe09ca069c0270c91033e797833d1e59021e7578ead031635fa01ec2090d561e6c043844908fe116c2dc82ef04e60ccc01e8712814f19547db404d8006001e0268007216607e40268007216600ac32890a6810306dc5da404d809a001c8b780810ca64452040d16f005619448b340558a8e0bfc175404d809a001c0408d4700aa029c328864d234232c414991a4814f009c8c8864b019e462a02ac0a70ca2029c02a900e814f464406990088103001c0268d47000e013404080a70ca2001c0268081014e403c32680e32341029e8c89009014e0ca4104825304c604c406b842d016e0bbc1d240ed804e0122040c01d0101034e1338253014f192c8c54081809a001c0538027006a020417f82f3108e1fe460686511e05029e02680072322015613382530c9a4682026c01f00aa194c053804d00aa194c069802b01da0b3489940ed80da449469d81a30052019c81f83c701cb035c7f940d3809a01b402a865316820a7c69d81a3000e00ac187912504d2315c3ed81c710f2182c1578d4d00de0c9c1b64055809a001c78781a3168234ec14f802b227a072c62e8407201d0136003804d0ca63c3c0e581b500aa461401482fd011a475c8ed887704c6099c8d2900f0c26011c08884ab0da2336202ac1cb036a00a417e91d723b6099c8d2806b201d01360158055226644d4026800701a64494014903f01da3fcc00a80f504d2039207ac0ed1fe6113c41f8cb1061e06743d940ed85e620fc0bd80e5996244e2069c0071a8200a407c82fd061e476c0e3842307fa02bc060925f06b216541c7404d800e0132068cce505ba2eca02ac007009a0154053809300564494014903f05fa151c1e384831fe644e406b80152466080414780b7016212ac08180ed1c9d029e0158ede812700ac6a0406b88461c8a02ac007009a00ac76f8615084600a41e7903f05fa12ac2a3805518123fcc134872322710136015913c802309a47db400984122efc42c829f0601001e0049099001201340d78009009a001c8b485610052007c8278eed00d61edc65888d51a3212ac28f80a703da02641c74007803e0024026864f22d62d3c00480d122c245b4259804d1dda072c0da9233186608041d18029209e029c06b8a5f030e25e41ed801114c20774049800700fa1a4a068c04d001206bc004804d0c2a108c00f80291dda413c327916b1096182492f84ab246630cc100877f1ce2030402380a79ffe0b5491a408f892e135c29a838e80d7193c8b5406383460f4a01cc4ab09220af42ee40098012013401c84608013018c0048039009a19540b64063969e0024026803900da2d0414f86550c3e46348bf826909661f6c47691bf18961dac7034009809a19540318009009a00e48c391890d6e237c8bf801b006a32c417d918d04d2474c41f87b302f612ac086900880c700e402680090caa4624031917f027a37b41fd82690f661f6c41f88ed0ee232848df881904b6463a031d1890c2a35fc218918f24be12ac425918d04d21c7c127801b011d0026031800901ea3c12004c04d00c600e432a81cb230e) (q (ReplayFast.packedGroup 6 0x44f405180df0a8e030c1af80e480ab230491d404980560122026c04d00d2001c12e8fa100b6106c02a405b800e09747d0864b1f39014e2fd809a809b013400380530836016c001806e80b7001c20d806d000e0ae4919805a80a7013403980031212000c09e806d000e02ec0294073809a001c015800308ca0542037c4650c9101a6001804d809a00240038069230a106c329912480d301b403792331a8e001c15c805b830a007c00383c1084601a42298c2d08160e3405591fb00b62bfa037c41b000d01360268065801201943258651231501968d0864d2321013600480928093001c61782b9117201bc04080e6807b0cbc229824080130974003c009009a00f47a987430012013401e8f53000e19447af40078012001c0328344807b0024026802b1e9a111401e804d0012001c1a2802b00923d5435b8561010e129c2548f5d095613a45d78b4f1eae3d6c1ef82a4809300f4026800700120d145a7808f1eb602d47ab84b31b163d7201ec04d001200ac7a68445009a00247a7800700120d1430a8d7f07fa01b41c680af084600a408f80390bd2155c2ca808501e6102c197800d030100e615f8426802b0b6c097401187fa0122004c03d009a033c026803d00e61924039803d002a013401c800700ea32c40a8808f001221dc008407582223e82039c01500f600540398075005632c4047801f005200f4026808b0ca63d247578a5d1fa5022e01e804d1e6a3e147c18e9b1efa3e0417f871f04d2093c06884ab0166043a03ac03d009a0532039c03d009a00e47d0802b00ab194c7ba403d8072013401e8f87002a001c02a87c11f0e01547b986b70ac201cc3db88d51a32007c255851f1d3a072c615881103da3e3c1c783df01321f642a440739f0e01cc02ac08b00a900f600a80750079021e3cd87b70d6e00a42b088d51a32038c3888b4103a100f60438015007a1edc35b804d0072001c04680971856204418f818b014e47f425580d3039619547db8fb304d20582069cf791f063df47c0841104d207c2053c04d063e00b204bc7b70d6e158446a8d190a3e30ac0f68155071e114408e859501361d8405f83790309021e0268039002a021c7cd8113011b019401e4087805200ac00f8f391eea3a7c17d81cb23b632c47cf403d809a00f40148086807b0054026808d175e001c01a8039007a1adc3db8cb102620c7c134818b0fb61ddc43c87e71766029c7d980f9012d029e32683f31f89025e0868f26811b001c01c804d002a00f4015801f175e2d3c08d8f8111aa3df413484ab07be1dba01ecf9d007a19347cd403d807a00ac7ba403d8c9e3e7200ac04d002a00f401380290f81005601e804d002a009c0148648802b001c01c804d021600f40468029002a3ec4013886a802b00545a7808e802b009c06f873f014e1b5c00a80d30f361ac404b82c10401034e06986551f663ee41ef83670271034e5a78118814f099c25a8cb50eee3414680804e811b013401e80291212009c01ec10b009a001c01e808d014e033e7cb80cf0ca23e2a067c02b0ca63dca053cf8d169e3e4c0478f8f07be0d9c05a8f94811700ac42c820907423e2c0c381a3038a00747c781c701163a72046c05500e73dcc3278f9080ab3e44015864d1f1500f6085804d000e01cc01e80551f86194c0678f7a80ab0154324805504a6099c0818f270ca23cba02ac02b00aa3cd43298f4880ab029c091801f0806184c02a82fb0ca63f5475781cb011a475c58182671abe064c79740559f0a3a6c7c1854705fe015427891cf1e42284c14f812a814f09a425987db114e21e49258c28807b01cc085804d000e051c01e80d31f6100f6003804d021601cc0a3803d169e023c08c8655014e04547d9403d800e013442c8209177e0e841298009030e068c0e2829f04ce21dc58181c702be205447880110d5600f412c817d1e5900461298269003a004475583f31f8d051e01581571e7e3dec17d8b4f1f7e476c00f814682af007c01581571e6a3a540e58b4f011e3d147a08269096605861ef854882af2d3c015801f011e046417d815704d212cc8ed91d3039620fc3d98ea682af19d468a8d111d563f1c05a808d07be3f443de887716060ef41dd84f110ca12b41184073809a01cc0a6815185a635243258fb4829b00ac09ec13d1efe194c7e7413d8c9e192c7c241239f02194c7e9407382160134003812300e504e65a78fb680e701cc3938fbc80e72d3c09c8b410c160a7c098826909661f6c03941398262045447241319f6e19347e5412382160134003802b02463ef43278f7a8247007c5a781231682182c14f8d7f02363e0c7c084f104fd048e08d811982323df208dc64f1e863f2c52e8ea882333e0408ac2690fba2952085c04d00723e1c08580291f36009c089c6551ee9042e79c810b1f42194c7ba802b022319447cd410b82163e740328f750caa0bec7cd8b4f1f3e476c0e5801f1d3d042e3268f9b0056193c7ba4107830e4742081d2331866080410481d906560cfc0e240f98956359a047cb5700c500e602680390c2a03e47c6806d07fa01247c587b70ca23e5a024c08f009103e60038039009a03e47c587c10c9a19447c880651f2d03e630a83fd00da3e3c1c680af084600ac1ed811f1ee612ac3298f97109635fc7c98f9509e20cc46af4039809a00e408583f701f2009c08340f98072) (ReplayFast.packedGroup 6 0x3164023820b12f60da4032408b804e00ca038c0d7004e019c05b80710656147c2f592070859019e01380d7003a059c0b48067042e027c0e240478d4e304c2fa80e91bd100ce01982911026022c0148046809f137405e40338116007c04b808b0016005c30b802501ae00cc02780291b2e31640ee812509120fd46ba8414812f022c012803c811700146a38017802e020635b8b9a802f005c04083192415020600b80230115005e0408017012e00141aa40a38bc207cc17c40978116009400b82868117005c0a740818c2e07aa038c0d7008e02dc058859718d9005e0388005002e008c1c54071800a005c038801d0102398c01183f90046009c0008fab01de3cea040c00b00ff008c1c44071802e0014015808e80cb035c061821680ab075408b846b03fd005e002801700fe44ca00bc017046e2d3c00286170102019403880550caa022a02ac00b004a00cc131855b054200047d5824d000220fc02a8fac811709240ba918d231e0a840e4846b01ae13a47fb4071841a01c2032c00b00ca0292043c2630065019600580648103185c124800b02ea44d4892913b22720a840e484e9072211ac216924d02860b1a03fc31707c901ee0f180ff03fd019601283888067185c23580d70c2e05cc22380b1016e07940f191f90b2e137428f813f018900b6012839080371e6c35882e50d2e088c22d85bf08b9005e00b81d72381005e00b801b007a005c0328175005a00cc1bb8371176900f68e081ad003e48ba019c61103c6089410a401b80ca184400d879d03c605bc0b981a7044d00b6351920d011622143ce845b08f6086200dd20d00ca1844109820303c60aca00bc017000a006c0128dec8037001400b91370c9a00948984017800a0e4400080da8017005c00586b70611002e00b800f001600240028023002e003c8438017031a003c230400b800a006c00580250059006e0198023003500b600b802d189d00ce0058017005a00141aa800b002e00b4143401b8016005c016814e8017002c011800b0032002c012807f0016020409b800500b6024c15080330caa463400d9188806744e489a801b8042021c03d828d024d002e00b800b007a009c019400b8036002a01ec017007a00141c886551871024e89d8655231d023e0118c3881030cf400b407f826e01fa03dc087184e098c2558c41049901465da924d028a110c283404fa45e05ba01ec03d0abe108c20584190b8e10b201ec61d00f500ce30e846b026e00b40ea811703fe0c5406b831d0656297c5de81c4805b1ae4040401780662cc400b8033005a133c9218021025a309a016c0170066133c17a803d00b6109c0168061004e0f8a01ec0170066187492180510a0200f2019c0170066185410d40338066005c00c802108e500ce00b84cf0bba11a4211848d00b600cc213802d805a15741c9403d899e00f40a4844d07da0d6201ec3eb083a0f22019c0170066009c01581bc8067005c019834d011d00ce00b84cf1a61005e0278137007a008c027803d002e18740ea806100b6009c1ee801d03ae118c215815b0f120a0c62c803302a607741be81ff12f6079c04f836f0e7a08fc1ce82ef0e31005e00b804e80d700141c5404f809e03b401e404f807a05d4049806b009d024e01e802302ea01ac00e80d7026a009c15182a909360e8c8fc825523cd023e0ba804f803a008c02785ed07d605ac0668bb4811722142e2920c80d7008c1f787c3011e11c201ec08b007a05d4046801f012601aa031c0050ca2352a01ec0930172016c30a808d08460e3492f90c300c600f46d183a30f11018e211805b015e02e492f861500c6430a049c46f011901ae03580250052024606b8398811f121c092408b8252022c046c0051a8d022e09b805b0c3a108c057838d24be0c9486181df1b46018e229838f047e16f403140878c3a05cc010804681030a0c14a825e80ff18740d6823880f701441bf83cf09ae109a028c421083a109c2aa40178f864704028801680eb001c12240738046001a037c133000d01b6020907c80d301fc003405d80ba001a032c1ab05110106020800680130024003864080c716dc216405b8c2a10bc26b83ce809f001c06b8471004e03841f78396809b108c07d404585420112024c7790ec61e741564015898e02f2004c0070006122a003c04d00120124003825d08363d7c3298f4c80130134003841b0092013c0048014809f000c0048049216600ac0fc404d80920d1407b404980920b0c0034049809a01240048649000e106c0a8404d8006012402680091a8d0136001800708360194024c04d000e013c024805b00c60aec7e040639f4a00ac7bd8063057248cc0bc825d003e073c03440638dda1834031405b8006016a034c653236e46e478d82b907be1c7c0e58183030e03c40af405b80b6013c003825d0ca6465a02dc04f000600ac899404f809a001c0248009009e016c034806d0ca60aec7ea406d80da0d9c1ef865304f63f22036c6530c063f4a034c0690576106c7c1406980d20d9c1ef82b908362d047be4069857248cc20d8179039e3e0202dc003009f0024026805b000e01b403484b30ca60fdc7288e55009e0ae400f881b03060244787406d80d2037c32982b9030a060c06181870196035c4a5900e80d3180c32991a480b70024024800700560ae49198179030606140e781872272)))) (q (q (ReplayFast.packedGroup 6 0x43c404a84e308a211542028409003e037c023809b01e6395c5d6811c808f3b44082809501be032c06c80a1047e1f9c3be88470b3e28f4219812121b20e8c03b403f804a194c6a884b5169e007c001803f1af60ef443c87bf004a3a647b68f6f03b608dc004403f80062d3c25a809507be0f5424a889d004a475474c8f6d1ed2076c305823b002a002201cc03b0ca600e45a7805721e900e601c802500a900e602f803b007200fc878403980be004406f803b004a123c3298d510c2a108c01283cb24be02bc6bf8c0b007217a402d85570efa021405380c1065e1a1c3b28e7717863d4201fc6150846194c87a87c3079635fc60580af24be43b487990d9007212ac38f82fb00b6093c1358fe48023017c01d8653007e01446588047002202e486f4047a222090c87240118d7e011c873804d0021011e1218025008d014632990e32212479c4258423071a02bc35c86b1220a497c3e1803921ba441c255910300b60bec38f80971fd100fe01d805f007e029401d805f00a2020e3298057804a3542028c3b711aa1adc00f80251a32158428f87b7185607b40aa838f08a204743be87610ece1a1c3388883068208f404e403f8ca643d487588d5003e009468c84ab1da2147c3db865321ea158430b861303da0024878838f013229947f2403b816a017c02890c721960aac01d90cd018600fc7668411077e21d44518429204a3dc40108f60807f432400180191ec100ee8648b950032432c864805f00a2431c15586b71856433c1ef8ecd1bde21cc3418871118e21ec20880570042059481290d5017600ec7f08b4f07ce041c869403b9bde21cc3fb87cf082200fc082803b0456020a05dc3d906ca1002041c10507fe10e421d8c0d01d6020c1ab839f0275014602890cd0176432c46f82aa8177014486680b988461f0c0084051a192014415580ba80a3212c86980b923ce1ac435c90c5016e433c5ca90d509e2432c028890b00424092028d0d5091e227c44e88f111822c7402c829f00a23f8205bcd3107de37dc29481b080bf017c05b40c389662d3c86940bba19602e60128b94816f434432690cb016b0094791404f81ae125424b84e90a6a10b407985c90bd20b3c027405f8c9e43bc02f864f0caa009487d40b3801e008c00440b1801219540119076814743e487e84b7014502ae7b483f7015600d44858101113e3c7c478805b01ae08a458e8427053e15c2055c0270caa3d82053c4e1038247ec20540a5804a018a043d0f1005240ac17d8087049d028e1378dbf24ed027e13780d080db01b47f68fe91fd605c47f7406d813e0f7c1de887910ea1fa445188c900da443c6af910480db01b467280a31db101b6137901900da309420f40a399ca2ecc81b409fa062440c8858ed720fe443493b826f18ee2eca04bc26b049d024e86c902b21be43b487990f11fca3b4413580d0811b000c7b6408b969e43f203fc64d0046017a03dc02300f3000c7b2406b80063c7a031c0031ecd017e0018f6a80ab437c023c0031ec500ce6a890f4805b1a8c18282ed0a0d002e005801f001600ac023802d00f5002e0198005003a002c5a78d468067001402a8033008e023c016403380162d3c02a806300650156002800b008e459c3288b4f22dd00ce023802c80170154019800b0046017a02ac033005600cc00e800500aa023c01940558066001403f803300f2001403d826b004e008c00083f900d6015479d407980f200cc002808e80f300cc00e80790066001403fc00100463eaa03cc07b011600cc0498097000a01e430b808d0542321c423887705c601fa046c0010046023203ccefb00f2062c25e8d7f02b23c3204bc26b0ca200148c28f0f17a6418a049c61d0f6e00cc031c02300c5022e013803280f7011c01980050002008c7c44033808e01ec00f802d006501ee045809700f502366bf8fac811701ec32a801902b901ee03d8047005a0c2a03dc0470caa00b4143407986063c1a023c247008d019e1ba803680ab15146444047808e005c1428362808f005c30b81d7022e01548e0817304fa316402280470622082c4bd4017811a009400b839a80bf0014638405584ee36d2022c61700f500ce0028001004a3e22016c617000a00cc0168033008a00140058ff31a8e04a446f9135226635fc89d82a1046a01e2022c0550066001400591251fe63b7c8988d47207e10443269137002a44d402f86b7021244ec022807880bf4494899805f077101560198021073500ce30b8032802f194c0468005002d00ce00280330f6e00cc02a86550002002c0338d7f004a01ac7928fa71f5a0cec0fe4067801646248c390091afe024c19d83fa80ab002c00080150c9e37b40128fa8802b2d3c00a4033800a194c32a9191002f00946a54015835a07bc60f829705d20be2005c055003a00cc02a8017001605d4033803300aa008c00b800b022e398c045802703ae0e9c62c80152382011c35283f508e1022e015805480cf1844303802301ae019c1f380b1016e00ac013832b0352484c045831d0c6a030a00ac0dd0029015600b80550119022e95a8503011603f421640158be6005204bc00500320e42045d2b515b2140c1ca921080ab00140458017004a0152045c005005901c60d680a280ab194c6a540338066005c0058055004601c202ac08b0066005c02a811703ae398c8e081730046) (ReplayFast.packedGroup 5 0x12400e8daf04be0b7c14e80bf03b20c1c3bf8e7b0d12479c3388837044100360058073001a00440078d6f002e003c03d401780e60034008800f00fe35ba008c3451aed00365a78baf175a00b43058c0b00e6004406c800d0361004606280c706e609b2006c00d08ad002e00c8011002e002c0c6800f214e006400880170016003c14d4019800a004200bc0170023004400ac01504f20104161805c802b09e402081f700d1004602f803b0caa0044191801521ee0064358879b23ce4384010801f004a0b3c8748535092622748e480291ace43e2014c79b01e9009632a90f70646009432a90fd06461ac48f390e10042007c24a889d15a243a2012cbad21f10086259808a803f195419186b123ce4384274845f053e1e6c19c90db1afe2bac30b860b096641ec87c8cbb04d22b2a00cd0f721fe006427890e880332d3c87f90f721fa006487c801f21c2185460590db21d2009424a927709563f9c2ee848d00b6035c21380bd01aa00840a08043176a10b403e82ee804b43fc87b889f113a23c44608b1d00b20a7c1968fe6803f43f40b890e8803343f487f90f7016e4384614889f113a23c48e4801907b60ec200ccdf703621c7459d8346802b1954191801511be438200ac6550646194c0128015011243fa00ac6530caa0c8c00a90e90d6e30ac018867500063d9400c8ed3003e195487483230d6e30ac87c83df0ca6005401284a509560ef443a88c910e61fdc3e78871118e000c7b280191da612a429a80310116195487484ed09e643e41ef83b706461adc6dd86530e3e47443648ca10c52061c19b83e705923f9c8e281b91819009600a80310a0643fc27490e90d6e30ac33a80031eca0064769801f803e2bac3db401fa1d243e41ef83b70d6e36ec00f91d1030e0f9c7f380d104d609bc86d824720f5007e38f83df119e23343de887711ea0f641de898107a21bdc23384bb0b6232ba00ad0e9004201e2008c011002a00a48154015804a000c0148f328023004401c805f0076194c00a801f010643d200fc01f007e00940358025169e023401280df0966000c0178009046e00f47b781711ed1007e01f8025003e0f3201fcfe5007e007c768403f891e2d3c87884b3076e00fc83c8617046e07ac235807121e64364876871f010d00fe06f802f805e00941db848f01ae00fc40d887716060ef402783db00a500fe0e5802f24e6058c0c38263045e297a00ac03f091e194c87a8b4f21e2009425a83b7003e3b44023804d21e6005411d824721da027c83c40159da243c404a80df21b2024c135860b002a48d483c404d969e02546bf8bad046e052c0cd82d506d5011e32990f5169e)) (q (ReplayFast.packedGroup 4 0xc005800d001e00740eb861712f6009c0b98d7f04160df413e877f058e37a48f686a50d1202043b286430442163415a80c8801f000c005800d0012001c0eb861712f6066401380ff02e608746678371006e019414b400d8006002c1868315008900260058003000e06540cb804b10b200740378c65030608140df81c303fe31bc1a589e910fd001e011800a8007002c004800d0046003c003800300e9003e01180070c9a3dac001c0031add0036004800f0021002600580b300160034004802700e6004c011801d169e0242004c00b004e00d40398009003a005c83c90e91fca3b4446f90eb169e04048784017801a002c0398027006a002400e86151afe005c5a783e10032006c87f910f220e0404840401b80e6006c058907a8037008c04680630202028a00cc01d00e618546bf8b4f07c23f9c7ee8fef1fd23fb401184f1000602aa00bc8df0013002c0068b4f0026005c0b28027006a00740398093004600240018a271eca3a6478f8bed1ed9005e5a78017004e1e6c35880230c12006c0e188a90769005e0398013004e008c00e8b4f012639fc0368a2680270c646d786b904be0b7c011802700e600740e980770366126c90a8017015202b40ff837d00ce07143b192630cd21984009811f08fa1a5200bc31903a601dc01392150d72) (q (ReplayFast.packedGroup 1 0x2c01180031f5e0004004c00b0046000c00a80330016008c00a80070ca201e487440078056002a001c00b0056001c001800b03520182003c009000e) (ReplayFast.packedGroup 0 0x600043288009000e023c0054003800a0022000c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35048 : (runProg 6 (evenMask 217) (s35048,get4 s35048 0) p35048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h69 h73 h75 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35048 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3455,Z7242,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨(R (R Z1893 u5 5) u33 33),Z5666,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),(R Z6497 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z377,Z3654,Z7499,Z377⟩,⟨Z1340,Z5191,Z1340,Z1340⟩,⟨(R u112 Z2065 112),Z5815,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u53 Z2801 53),Z6672,(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨(R Z667 u73 73),Z3861,Z7611,(R Z667 u73 73)⟩,⟨Z1486,Z5337,Z1486,Z1486⟩,⟨(R u75 Z2228 75),Z6137,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3028,Z6999,Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4903,(R Z7737 u99 99),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1629 32),Z5459,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6357,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3194,Z7115,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3510,Z7404,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1203 32),Z5070,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨Z2645,Z6543,Z2645,Z2645⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3701,(R Z7522 u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨Z1375,Z5215,Z1375,Z1375⟩,⟨Z2121,Z5867,Z2121,Z2121⟩,⟨(R Z2866 u54 54),(R Z6892 u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z718,Z3882,Z7641,Z718⟩,⟨Z1515,Z5376,Z1515,Z1515⟩,⟨(R u112 Z2273 112),Z6182,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3055,Z7041,Z3055,Z3055⟩⟩,⟨⟨Z1024,Z4920,(R Z7793 u99 99),Z1024⟩,⟨(R u96 Z1648 96),Z5489,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z6389,Z2401,Z2401⟩,⟨Z3261,Z7136,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3555,Z7426,(R u69 Z275 69)⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1993,Z5727,Z1993,Z1993⟩,⟨(R Z2676 u115 115),(R Z6580 u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z3761,Z7550,(R u75 Z557 75)⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨Z2159,Z6049,Z2159,Z2159⟩,⟨Z2958,(R Z6937 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z763 75),Z4747,Z7661,(R u75 Z763 75)⟩,⟨(R u96 Z1547 96),Z5404,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6298,Z2311,Z2311⟩,⟨(R u53 Z3107 53),Z7076,(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨(R u69 Z1076 69),Z4946,(R u69 Z1076 69),(R u69 Z1076 69)⟩,⟨Z1749,Z5581,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6422,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,Z7156,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z310,Z3614,(R Z7459 u99 99),Z310⟩,⟨(R (R Z1306 u73 73) u81 81),Z5143,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2028 u99 99),Z5764,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2775 118),Z6616,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z621,Z3831,Z7589,Z621⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2185,Z6090,Z2185,Z2185⟩,⟨Z2991,Z6974,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4777,(R Z7688 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1580 32),Z5434,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z6319,Z2338,Z2338⟩,⟨(R Z3152 u117 117),Z7095,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u118 Z1137 118),Z4996,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1830,Z5629,Z1830,Z1830⟩,⟨(R u48 Z2467 48),Z6468,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,Z7215,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3462,(R Z7257 u99 99),(R u68 Z185 68)⟩,⟨Z1187,Z5058,Z1187,Z1187⟩,⟨(R u69 Z1912 69),Z5680,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6508,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨(R u68 Z385 68),Z3665,Z7504,(R u68 Z385 68)⟩,⟨Z1347,Z5197,Z1347,Z1347⟩,⟨(R u112 Z2073 112),Z5836,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2822,Z6701,Z2822,Z2822⟩⟩,⟨⟨Z678,Z3866,Z7617,Z678⟩,⟨Z1498,Z5345,Z1498,Z1498⟩,⟨Z2242,Z6144,Z2242,Z2242⟩,⟨Z3035,(R Z7005 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z993,Z4907,(R Z7770 u99 99),Z993⟩,⟨(R u32 Z1634 32),Z5467,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),Z6361,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3207,(R Z7119 u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3517,Z7413,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1212 32),Z5083,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1960 118),Z5704,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6556,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3708,(R Z7532 u99 99),Z497⟩,⟨(R u75 Z1389 75),Z5222,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5872,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6897,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z723,Z3886,Z7645,Z723⟩,⟨Z1519,Z5383,Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R Z6197 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3074,Z7046,Z3074,Z3074⟩⟩,⟨⟨(R u68 Z1029 68),Z4924,Z7800,(R u68 Z1029 68)⟩,⟨(R u96 Z1652 96),Z5499,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6397,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7141 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3561,Z7431,(R u69 Z282 69)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z1997,Z5742,Z1997,Z1997⟩,⟨Z2680,(R Z6590 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3793,(R Z7569 u99 99),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨Z2167,Z6054,Z2167,Z2167⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6950 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4754,Z7666,Z777⟩,⟨(R u96 Z1557 96),Z5412,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z6304,Z2315,Z2315⟩,⟨Z3115,Z7081,Z3115,Z3115⟩⟩,⟨⟨Z1100,Z4955,Z1100,Z1100⟩,⟨(R (R Z1760 u66 66) u97 97),Z5588,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z6449,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z7162,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z3618,Z7464,(R u69 Z330 69)⟩,⟨Z1316,Z5147,Z1316,Z1316⟩,⟨(R u48 Z2035 48),Z5770,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),Z6628,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3847,(R Z7597 u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z2997,Z6981,Z2997,Z2997⟩⟩,⟨⟨Z927,Z4799,(R Z7698 u99 99),Z927⟩,⟨(R u96 Z1599 96),Z5438,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨(R Z3157 u117 117),Z7101,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u118 Z1141 118),Z5007,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1856,Z5642,Z1856,Z1856⟩,⟨(R u112 Z2472 112),Z6480,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3420,Z7220,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3467,Z7269,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨Z1931,Z5689,Z1931,Z1931⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u68 Z398 68),Z3675,Z7509,(R u68 Z398 68)⟩,⟨Z1353,Z5203,Z1353,Z1353⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨(R (R Z2835 u115 115) u117 117),Z6710,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z694,Z3874,Z7631,Z694⟩,⟨Z1503,Z5353,Z1503,Z1503⟩,⟨(R u48 Z2249 48),Z6157,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3044,Z7010,Z3044,Z3044⟩⟩,⟨⟨(R Z1014 u4 4),Z4912,(R Z7775 u99 99),(R Z1014 u4 4)⟩,⟨(R u32 Z1639 32),Z5475,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),(R Z6368 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3228,Z7124,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z261,Z3524,Z7417,Z261⟩,⟨(R u32 Z1219 32),Z5091,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1969 118),Z5711,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2668,Z6564,Z2668,Z2668⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3719,(R Z7537 u99 99),(R (R Z506 u66 66) u73 73)⟩,⟨(R u75 Z1396 75),Z5228,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2142,Z5942,Z2142,Z2142⟩,⟨(R u113 Z2930 113),Z6902,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z740,Z4737,(R Z7652 u99 99),Z740⟩,⟨(R u32 Z1523 32),Z5393,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6208,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3080,Z7068,Z3080,Z3080⟩⟩,⟨⟨(R u68 Z1035 68),Z4929,Z7813,(R u68 Z1035 68)⟩,⟨(R u96 Z1656 96),Z5508,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z6406,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7145,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3575,Z7436,Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5124,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z6597 u99 99),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨(R Z588 u11 11),Z3800,Z7574,(R Z588 u11 11)⟩,⟨(R u32 Z1420 32),Z5263,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,Z6063,Z2172,Z2172⟩,⟨Z2978,(R Z6962 u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4768,Z7674,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1561 96),Z5418,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3132,(R Z7086 u99 99),Z3132,Z3132⟩⟩,⟨⟨Z1122,Z4980,Z1122,Z1122⟩,⟨Z1770,Z5602,Z1770,Z1770⟩,⟨(R u48 Z2459 48),Z6456,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3378,Z7170,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z3633,Z7470,(R u69 Z340 69)⟩,⟨Z1328,Z5167,Z1328,Z1328⟩,⟨(R u48 Z2044 48),Z5776,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6644,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u69 Z646 69),Z3852,(R Z7602 u99 99),(R u69 Z646 69)⟩,⟨Z1466,Z5309,Z1466,Z1466⟩,⟨Z2203,Z6121,Z2203,Z2203⟩,⟨Z3006,Z6985,Z3006,Z3006⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4817,Z7705,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),Z5444,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6340,Z2346,Z2346⟩,⟨(R Z3180 u54 54),Z7106,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1161,Z5016,Z1161,Z1161⟩,⟨(R u68 Z1863 68),Z5652,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2476 112),Z6485,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,Z7228,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3493,Z7398,(R u69 (R u65 Z221 65) 69)⟩,⟨Z1197,Z5066,Z1197,Z1197⟩,⟨(R Z1948 u54 54),Z5694,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2556 113),(R Z6536 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z3683,(R Z7513 u99 99),Z472⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5859,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2840,Z6888,Z2840,Z2840⟩⟩,⟨⟨Z703,Z3878,Z7636,Z703⟩,⟨Z1510,Z5363,Z1510,Z1510⟩,⟨(R u48 Z2259 48),Z6168,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3050 u115 115),Z7020,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z1019,Z4916,(R Z7783 u99 99),Z1019⟩,⟨(R u96 Z1644 96),Z5483,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6377,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3236,(R Z7128 u99 99),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3534,Z7422,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5096,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1978,Z5718,Z1978,Z1978⟩,⟨Z2672,(R Z6571 u99 99),Z2672,Z2672⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3756,Z7542,(R (R Z510 u66 66) u73 73)⟩,⟨(R u75 Z1400 75),Z5239,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2150,Z6035,Z2150,Z2150⟩,⟨(R u113 Z2937 113),(R Z6908 u99 99),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z748,Z4743,(R Z7657 u99 99),Z748⟩,⟨(R u32 Z1533 32),Z5400,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z6224,Z2302,Z2302⟩,⟨Z3101,Z7072,Z3101,Z3101⟩⟩,⟨⟨(R u53 Z1051 53),Z4934,Z7831,(R u53 Z1051 53)⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z6416 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3595,(R Z7454 u99 99),(R u3 Z305 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5138,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2024 u99 99),Z5751,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2771 118),Z6601,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z3827,(R Z7579 u99 99),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1430 32),Z5267,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2181,(R Z6068 u99 99),Z2181,Z2181⟩,⟨Z2986,Z6969,Z2986,Z2986⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4773,Z7684,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1576 32),Z5430,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R Z6315 u99 99),Z2332,Z2332⟩,⟨Z3141,Z7091,Z3141,Z3141⟩⟩,⟨⟨(R u118 Z1130 118),Z4985,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5616,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z6460 u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3394,Z7190,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z353,Z3641,(R Z7492 u99 99),Z353⟩,⟨Z1336,Z5184,Z1336,Z1336⟩,⟨(R u48 Z2050 48),Z5788,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2790 53),Z6657,(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨Z654,Z3857,Z7606,Z654⟩,⟨Z1482,Z5330,Z1482,Z1482⟩,⟨(R Z2214 u11 11),Z6130,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6990,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z944 3),Z4869,Z7710,(R u3 Z944 3)⟩,⟨(R u96 Z1607 96),Z5453,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z6348,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3189 118),Z7110,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1174,Z5036,Z1174,Z1174⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z6492,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3447,Z7234,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3456,Z7253,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1184,Z5055,Z1184,Z1184⟩,⟨Z1899,Z5667,Z1899,Z1899⟩,⟨(R u112 Z2485 112),(R Z6498 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z378 u4 4),Z3656,Z7501,(R Z378 u4 4)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨(R u112 Z2067 112),Z5816,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2802 53),Z6692,(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨Z671,Z3862,Z7612,Z671⟩,⟨Z1489,Z5340,Z1489,Z1489⟩,⟨(R u75 Z2231 75),Z6138,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3029,(R Z7001 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4904,(R Z7738 u99 99),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1630 32),Z5460,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),Z6358,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u118 Z3202 118),Z7116,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3512,Z7410,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u32 Z1206 32),Z5071,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1956 118),Z5701,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2646,Z6544,Z2646,Z2646⟩⟩,⟨⟨(R Z482 u9 9),Z3703,Z7523,(R Z482 u9 9)⟩,⟨(R Z1381 u11 11),Z5216,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5868,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2867 118),Z6893,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z719,Z3883,Z7642,Z719⟩,⟨Z1516,Z5377,Z1516,Z1516⟩,⟨(R u112 Z2274 112),Z6185,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3056,Z7042,Z3056,Z3056⟩⟩,⟨⟨(R u68 Z1025 68),Z4921,(R Z7794 u99 99),(R u68 Z1025 68)⟩,⟨(R u96 Z1649 96),Z5493,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3262,(R Z7137 u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3557,Z7427,(R u69 Z276 69)⟩,⟨(R u96 Z1244 96),Z5106,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1994,Z5733,Z1994,Z1994⟩,⟨(R Z2677 u115 115),(R Z6585 u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3762,Z7551,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u75 Z1405 75),Z5253,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2162,Z6050,Z2162,Z2162⟩,⟨Z2959,Z6946,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z767 75),Z4748,Z7663,(R u75 Z767 75)⟩,⟨(R u96 Z1548 96),Z5405,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6300,Z2312,Z2312⟩,⟨Z3108,Z7078,Z3108,Z3108⟩⟩,⟨⟨(R u69 Z1082 69),Z4951,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨Z1752,Z5583,Z1752,Z1752⟩,⟨(R u112 Z2434 112),Z6436,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,Z7157,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z320,Z3615,(R Z7460 u99 99),Z320⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨(R Z2029 u99 99),Z5765,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 Z2776 118),Z6620,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z622,Z3832,Z7590,Z622⟩,⟨(R u96 Z1445 96),Z5287,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2186,Z6092,Z2186,Z2186⟩,⟨Z2993,Z6976,Z2993,Z2993⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4778,Z7689,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5435,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,Z6320,Z2339,Z2339⟩,⟨(R Z3153 u117 117),Z7097,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1138,Z4997,Z1138,Z1138⟩,⟨(R Z1840 u4 4),Z5637,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u48 Z2468 48),Z6469,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3415,Z7217,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3463,(R Z7261 u99 99),(R u68 Z186 68)⟩,⟨Z1189,Z5059,Z1189,Z1189⟩,⟨(R (R Z1918 u97 97) u117 117),Z5681,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6509,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u68 Z386 68),Z3668,Z7505,(R u68 Z386 68)⟩,⟨Z1349,Z5198,Z1349,Z1349⟩,⟨(R u112 Z2074 112),Z5837,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,Z6704,Z2823,Z2823⟩⟩,⟨⟨Z679,Z3868,Z7620,Z679⟩,⟨Z1499,Z5347,Z1499,Z1499⟩,⟨(R u48 Z2243 48),Z6148,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,(R Z7006 u99 99),Z3037,Z3037⟩⟩,⟨⟨Z1002,Z4908,(R Z7772 u99 99),Z1002⟩,⟨(R u32 Z1636 32),Z5468,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6362,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3211,Z7120,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3519,(R Z7414 u99 99),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u32 Z1215 32),Z5085,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1962 118),Z5705,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6557,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z498,Z3710,(R Z7533 u99 99),Z498⟩,⟨Z1390,Z5224,Z1390,Z1390⟩,⟨Z2136,Z5879,Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z6898,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z4733,Z7648,Z724⟩,⟨(R u32 Z1520 32),Z5384,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z6198 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3075,Z7050,Z3075,Z3075⟩⟩,⟨⟨Z1030,Z4926,Z7802,Z1030⟩,⟨(R u96 Z1653 96),Z5502,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6401,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7142 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3564,Z7432,(R u69 Z283 69)⟩,⟨Z1255,Z5118,Z1255,Z1255⟩,⟨Z1999,Z5743,Z1999,Z1999⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z6591 u99 99),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨Z565,Z3794,Z7570,Z565⟩,⟨(R u32 Z1414 32),Z5260,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,Z6058,Z2169,Z2169⟩,⟨(R (R Z2970 u50 50) u57 57),Z6951,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4757,Z7669,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,Z6306,Z2317,Z2317⟩,⟨(R u53 Z3120 53),Z7082,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z1101,Z4959,Z1101,Z1101⟩,⟨(R (R Z1761 u66 66) u97 97),Z5597,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),Z6450,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,Z7167,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z334,Z3619,Z7465,Z334⟩,⟨Z1317,Z5158,Z1317,Z1317⟩,⟨(R u48 Z2038 48),Z5771,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6632,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3848,(R Z7598 u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,Z6114,Z2192,Z2192⟩,⟨Z2998,Z6982,Z2998,Z2998⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4800,(R Z7701 u99 99),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1600 96),Z5439,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6328,Z2343,Z2343⟩,⟨Z3158,Z7103,Z3158,Z3158⟩⟩,⟨⟨Z1142,Z5011,Z1142,Z1142⟩,⟨(R u68 Z1857 68),Z5646,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2473 112),Z6481,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7221,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3488,Z7270,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1194,Z5063,Z1194,Z1194⟩,⟨Z1942,Z5690,Z1942,Z1942⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6525,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z403,Z3677,Z7510,Z403⟩,⟨Z1354,Z5206,Z1354,Z1354⟩,⟨(R (R Z2105 u9 9) u33 33),Z5851,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6884,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z695,Z3875,Z7633,Z695⟩,⟨Z1505,Z5357,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z6158,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3046 u115 115),Z7012,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z1015 u4 4),Z4913,(R Z7778 u99 99),(R Z1015 u4 4)⟩,⟨(R u32 Z1640 32),Z5476,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),Z6372,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3232,Z7125,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z262,Z3528,Z7419,Z262⟩,⟨(R u32 Z1221 32),Z5092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1970 118),Z5712,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2669,Z6568,Z2669,Z2669⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3733,(R Z7538 u99 99),(R (R Z507 u66 66) u73 73)⟩,⟨Z1397,Z5230,Z1397,Z1397⟩,⟨Z2144,Z5943,Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6904,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z745 u11 11),Z4738,(R Z7653 u99 99),(R Z745 u11 11)⟩,⟨(R u32 Z1530 32),Z5394,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2292,Z6209,Z2292,Z2292⟩,⟨Z3086,Z7069,Z3086,Z3086⟩⟩,⟨⟨Z1037,Z4930,Z7814,Z1037⟩,⟨(R u96 Z1657 96),Z5525,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6409,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7146,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3578,(R Z7444 u99 99),Z293⟩,⟨Z1281,Z5127,Z1281,Z1281⟩,⟨Z2007,Z5747,Z2007,Z2007⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z6598 u99 99),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3808,Z7575,(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1424 32),Z5264,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2177,Z6064,Z2177,Z2177⟩,⟨Z2982,Z6963,Z2982,Z2982⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4769,Z7675,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1573 32),Z5422,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨Z3134,Z7087,Z3134,Z3134⟩⟩,⟨⟨(R u118 Z1125 118),Z4981,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u3 Z1772 3),Z5603,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2460 48),(R Z6457 u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3380,Z7171,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z3635,Z7485,(R u69 Z341 69)⟩,⟨Z1330,Z5173,Z1330,Z1330⟩,⟨(R u48 Z2045 48),Z5785,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6648,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z647,Z3854,(R Z7603 u99 99),Z647⟩,⟨Z1476,Z5311,Z1476,Z1476⟩,⟨Z2206,Z6122,Z2206,Z2206⟩,⟨Z3009,Z6986,Z3009,Z3009⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4848,Z7706,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),Z5445,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨Z3181,Z7107,Z3181,Z3181⟩⟩,⟨⟨Z1164,Z5020,Z1164,Z1164⟩,⟨(R u68 Z1864 68),Z5653,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2477 112),Z6488,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,(R Z7229 u99 99),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3495,Z7399,(R u69 (R u65 Z225 65) 69)⟩,⟨Z1198,Z5067,Z1198,Z1198⟩,⟨(R Z1950 u54 54),Z5696,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2557 113),Z6537,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3684,Z7514,Z475⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2110,Z5861,Z2110,Z2110⟩,⟨(R Z2861 u54 54),Z6889,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z704,Z3879,Z7637,Z704⟩,⟨Z1511,Z5368,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z6174,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3051 u115 115),Z7021,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u68 Z1021 68),Z4917,(R Z7784 u99 99),(R u68 Z1021 68)⟩,⟨(R u96 Z1645 96),Z5484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6380,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3248,Z7129,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3540,Z7423,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1988,Z5719,Z1988,Z1988⟩,⟨Z2673,(R Z6572 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R u75 Z544 75),Z3758,Z7543,(R u75 Z544 75)⟩,⟨Z1401,Z5240,Z1401,Z1401⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨(R u113 Z2939 113),Z6909,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z749 u11 11),Z4744,(R Z7658 u99 99),(R Z749 u11 11)⟩,⟨(R u32 Z1534 32),Z5401,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,Z6228,Z2307,Z2307⟩,⟨Z3103,(R Z7073 u99 99),Z3103,Z3103⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4935,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5547,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6417,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3596,(R Z7455 u99 99),(R u3 Z307 3)⟩,⟨(R Z1302 u81 81),Z5139,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2025 u99 99),Z5752,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2772 118),Z6604,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u68 Z605 68),Z3828,Z7580,(R u68 Z605 68)⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2182,Z6070,Z2182,Z2182⟩,⟨Z2987,Z6971,Z2987,Z2987⟩⟩,⟨⟨Z883,Z4774,Z7685,Z883⟩,⟨(R u32 Z1577 32),Z5431,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,(R Z6316 u99 99),Z2333,Z2333⟩,⟨Z3144,Z7092,Z3144,Z3144⟩⟩,⟨⟨(R u118 Z1131 118),Z4990,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u48 Z2464 48),Z6461,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3395,Z7194,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z356,Z3644,Z7493,Z356⟩,⟨Z1337,Z5185,Z1337,Z1337⟩,⟨(R u112 Z2058 112),Z5797,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,Z6660,Z2795,Z2795⟩⟩,⟨⟨(R u69 Z658 69),Z3858,Z7608,(R u69 Z658 69)⟩,⟨Z1483,Z5331,Z1483,Z1483⟩,⟨Z2218,(R Z6133 u99 99),Z2218,Z2218⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6992 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z953 3),Z4873,Z7711,(R u3 Z953 3)⟩,⟨(R u96 Z1608 96),Z5454,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6352,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3191,Z7111,Z3191,Z3191⟩⟩,⟨⟨Z1175,Z5041,Z1175,Z1175⟩,⟨(R u53 Z1874 53),Z5658,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u112 Z2481 112),Z6493,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,Z7235,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3458,Z7255,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1185,Z5056,Z1185,Z1185⟩,⟨(R u69 Z1901 69),Z5671,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u112 Z2487 112),Z6502,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z379 u4 4),Z3658,Z7502,(R Z379 u4 4)⟩,⟨Z1342,Z5193,Z1342,Z1342⟩,⟨(R u112 Z2070 112),Z5832,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,Z6696,Z2807,Z2807⟩⟩,⟨⟨Z676,Z3863,Z7615,Z676⟩,⟨Z1490,Z5342,Z1490,Z1490⟩,⟨(R u75 Z2234 75),Z6139,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3031,(R Z7002 u99 99),Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4905,(R Z7740 u99 99),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1632 32),Z5463,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6359,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3203,Z7117,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3514,Z7411,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1209 32),Z5072,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,Z5702,Z1957,Z1957⟩,⟨Z2647,Z6548,Z2647,Z2647⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3704,Z7524,(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1385 u11 11),Z5217,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5870,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u118 Z2869 118),Z6894,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z720,Z3884,(R Z7643 u99 99),Z720⟩,⟨Z1517,Z5381,Z1517,Z1517⟩,⟨(R u112 Z2275 112),Z6192,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3067,(R Z7044 u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z1027 68),Z4922,(R Z7795 u99 99),(R u68 Z1027 68)⟩,⟨(R u96 Z1650 96),Z5494,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6393,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3264,(R Z7138 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3559,Z7428,(R u69 Z277 69)⟩,⟨(R u96 Z1245 96),Z5107,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1995,Z5737,Z1995,Z1995⟩,⟨(R Z2678 u115 115),(R Z6586 u99 99),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3763,Z7567,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u75 Z1406 75),Z5257,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2164,Z6051,Z2164,Z2164⟩,⟨Z2962,Z6947,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z768 75),Z4749,Z7664,(R u75 Z768 75)⟩,⟨(R u96 Z1549 96),Z5407,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z6301,Z2313,Z2313⟩,⟨Z3109,Z7079,Z3109,Z3109⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z4953,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1755,Z5586,Z1755,Z1755⟩,⟨(R u112 Z2435 112),Z6438,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,Z7159,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z3616,Z7461,(R u69 Z328 69)⟩,⟨Z1309,Z5145,Z1309,Z1309⟩,⟨Z2030,Z5767,Z2030,Z2030⟩,⟨(R u118 Z2777 118),Z6624,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z628,Z3842,Z7594,Z628⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2187,Z6098,Z2187,Z2187⟩,⟨Z2994,Z6978,Z2994,Z2994⟩⟩,⟨⟨Z920,Z4779,Z7690,Z920⟩,⟨(R u32 Z1582 32),Z5436,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,Z6322,Z2340,Z2340⟩,⟨(R Z3155 u117 117),Z7099,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u118 Z1139 118),Z5001,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1843 u4 4),Z5638,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2469 48),Z6472,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3417,(R Z7218 u99 99),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3464,(R Z7262 u99 99),(R u68 Z187 68)⟩,⟨Z1190,Z5060,Z1190,Z1190⟩,⟨Z1924,Z5684,Z1924,Z1924⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u68 Z391 68),Z3671,Z7506,(R u68 Z391 68)⟩,⟨Z1350,Z5200,Z1350,Z1350⟩,⟨(R u112 Z2076 112),Z5840,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,Z6705,Z2833,Z2833⟩⟩,⟨⟨Z680,Z3869,Z7621,Z680⟩,⟨Z1501,Z5351,Z1501,Z1501⟩,⟨(R u48 Z2247 48),Z6153,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3038,(R Z7007 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z1004,Z4910,(R Z7773 u99 99),Z1004⟩,⟨(R u32 Z1637 32),Z5472,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z6364,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3223,Z7121,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3521,Z7415,(R u69 Z244 69)⟩,⟨(R u32 Z1216 32),Z5089,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1966 118),Z5706,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6560,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z501,Z3715,(R Z7535 u99 99),Z501⟩,⟨(R u75 Z1394 75),Z5225,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2138,Z5895,Z2138,Z2138⟩,⟨(R u113 Z2927 113),Z6899,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z738,Z4734,Z7649,Z738⟩,⟨(R u32 Z1521 32),Z5385,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z6200 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3077,Z7051,Z3077,Z3077⟩⟩,⟨⟨(R u68 Z1031 68),Z4927,Z7805,(R u68 Z1031 68)⟩,⟨(R u96 Z1654 96),Z5505,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6402,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7143 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3566,Z7433,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5119,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2001,Z5744,Z2001,Z2001⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z6592 u99 99),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z3797,Z7571,(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1418 32),Z5261,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z6061,Z2170,Z2170⟩,⟨(R (R Z2971 u50 50) u57 57),Z6959,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4760,Z7670,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1559 96),Z5416,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z6308,Z2318,Z2318⟩,⟨Z3121,Z7083,Z3121,Z3121⟩⟩,⟨⟨(R Z1119 u54 54),Z4960,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5598,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),Z6452,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z335,Z3620,Z7466,Z335⟩,⟨Z1324,Z5160,Z1324,Z1324⟩,⟨(R u48 Z2039 48),Z5773,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6640,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3849,(R Z7599 u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2197,Z6118,Z2197,Z2197⟩,⟨Z2999,(R Z6983 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z931 u81 81),Z4805,(R Z7702 u99 99),(R Z931 u81 81)⟩,⟨(R u96 Z1601 96),Z5440,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6334,Z2344,Z2344⟩,⟨Z3164,Z7104,Z3164,Z3164⟩⟩,⟨⟨Z1148,Z5014,Z1148,Z1148⟩,⟨(R u68 Z1859 68),Z5649,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2474 112),Z6482,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,Z7224,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3489,Z7271,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1195,Z5064,Z1195,Z1195⟩,⟨(R Z1945 u54 54),Z5692,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6528,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z459,Z3679,Z7511,Z459⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2838 u115 115),Z6886,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z697,Z3876,(R Z7634 u99 99),Z697⟩,⟨Z1507,Z5360,Z1507,Z1507⟩,⟨(R u48 Z2254 48),Z6159,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3047 u115 115),Z7013,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1016,Z4914,(R Z7779 u99 99),Z1016⟩,⟨(R u32 Z1642 32),Z5478,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6373,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,Z7126,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z263,Z3531,Z7420,Z263⟩,⟨(R u96 Z1229 96),Z5093,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨Z2670,(R Z6569 u99 99),Z2670,Z2670⟩⟩,⟨⟨(R Z508 u73 73),Z3735,Z7539,(R Z508 u73 73)⟩,⟨(R u75 Z1398 75),Z5236,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2145,Z5951,Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z6906,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u11 11),Z4740,(R Z7654 u99 99),(R Z746 u11 11)⟩,⟨(R u32 Z1531 32),Z5397,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3099,Z7070,Z3099,Z3099⟩⟩,⟨⟨Z1042,Z4932,Z7816,Z1042⟩,⟨(R u96 Z1658 96),Z5531,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z6412,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7148,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3589,Z7445,(R Z299 u66 66)⟩,⟨Z1284,Z5133,Z1284,Z1284⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z6599 u99 99),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨(R Z591 u4 4),Z3823,Z7576,(R Z591 u4 4)⟩,⟨(R u32 Z1425 32),Z5265,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2178,(R Z6065 u99 99),Z2178,Z2178⟩,⟨Z2984,Z6964,Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4770,Z7682,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1574 32),Z5423,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,(R Z6313 u99 99),Z2328,Z2328⟩,⟨Z3137,Z7088,Z3137,Z3137⟩⟩,⟨⟨Z1126,Z4982,Z1126,Z1126⟩,⟨(R u3 Z1774 3),Z5607,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2461 48),(R Z6458 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,Z7172,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z3637,Z7487,(R u69 Z342 69)⟩,⟨Z1333,Z5177,Z1333,Z1333⟩,⟨(R u48 Z2047 48),Z5786,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2787,Z6649,Z2787,Z2787⟩⟩,⟨⟨(R u69 Z652 69),Z3855,(R Z7604 u99 99),(R u69 Z652 69)⟩,⟨Z1479,Z5312,Z1479,Z1479⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨Z936,Z4854,Z7708,Z936⟩,⟨(R u96 Z1605 96),Z5447,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨(R Z3182 u54 54),Z7108,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1167,Z5022,Z1167,Z1167⟩,⟨(R Z1865 u99 99),Z5654,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2478 112),Z6489,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3441,Z7230,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3496,(R Z7402 u99 99),(R u69 (R u65 Z226 65) 69)⟩,⟨Z1199,Z5068,Z1199,Z1199⟩,⟨Z1951,Z5697,Z1951,Z1951⟩,⟨(R u113 Z2558 113),Z6540,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3697,Z7515,Z478⟩,⟨Z1359,Z5213,Z1359,Z1359⟩,⟨Z2112,Z5862,Z2112,Z2112⟩,⟨(R Z2864 u54 54),Z6890,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z707,Z3880,Z7639,Z707⟩,⟨Z1513,Z5374,Z1513,Z1513⟩,⟨(R u48 Z2261 48),Z6177,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3052,Z7034,Z3052,Z3052⟩⟩,⟨⟨Z1022,Z4918,(R Z7791 u99 99),Z1022⟩,⟨(R u96 Z1646 96),Z5487,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6385,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3252,Z7133,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3542,Z7424,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5100,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1990,Z5720,Z1990,Z1990⟩,⟨Z2674,(R Z6574 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u75 Z545 75),Z3759,Z7544,(R u75 Z545 75)⟩,⟨(R u75 Z1402 75),Z5241,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2156,Z6041,Z2156,Z2156⟩,⟨Z2942,Z6910,Z2942,Z2942⟩⟩,⟨⟨(R u75 Z761 75),Z4745,(R Z7659 u99 99),(R u75 Z761 75)⟩,⟨(R u32 Z1535 32),Z5402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z6230,Z2309,Z2309⟩,⟨Z3104,Z7074,Z3104,Z3104⟩⟩,⟨⟨Z1070,Z4936,Z1070,Z1070⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5548,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6418,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,Z7154,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z308,Z3608,(R Z7457 u99 99),Z308⟩,⟨(R (R Z1304 u73 73) u81 81),Z5140,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2026 u99 99),Z5760,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 Z2773 118),Z6608,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u68 Z606 68),Z3829,Z7581,(R u68 Z606 68)⟩,⟨(R u32 Z1432 32),Z5277,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6080,Z2183,Z2183⟩,⟨Z2988,Z6972,Z2988,Z2988⟩⟩,⟨⟨Z894,Z4775,Z7686,Z894⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z6317,Z2334,Z2334⟩,⟨Z3147,Z7093,Z3147,Z3147⟩⟩,⟨⟨Z1133,Z4991,Z1133,Z1133⟩,⟨Z1820,Z5624,Z1820,Z1820⟩,⟨(R u48 Z2465 48),Z6464,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,Z7202,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z357,Z3649,Z7494,Z357⟩,⟨Z1338,Z5186,Z1338,Z1338⟩,⟨(R u112 Z2061 112),Z5799,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,Z6664,Z2796,Z2796⟩⟩,⟨⟨(R u69 Z659 69),Z3859,Z7609,(R u69 Z659 69)⟩,⟨Z1484,Z5333,Z1484,Z1484⟩,⟨(R u75 Z2219 75),(R Z6134 u99 99),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6997,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z967,Z4900,Z7716,Z967⟩,⟨(R u32 Z1627 32),Z5455,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6353,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3192 118),Z7112,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z1178,Z5044,Z1178,Z1178⟩,⟨(R u53 Z1879 53),Z5662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u112 Z2482 112),Z6494,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7237,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z3460,Z7256,(R u68 Z184 68)⟩,⟨Z1186,Z5057,Z1186,Z1186⟩,⟨(R u69 Z1906 69),Z5679,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u113 Z2508 113),Z6504,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3660,(R Z7503 u99 99),(R u68 Z380 68)⟩,⟨Z1343,Z5194,Z1343,Z1343⟩,⟨(R u112 Z2071 112),Z5834,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2821,Z6700,Z2821,Z2821⟩⟩,⟨⟨Z677,Z3864,Z7616,Z677⟩,⟨Z1497,Z5343,Z1497,Z1497⟩,⟨(R Z2236 u99 99),Z6140,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3032,(R Z7003 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z989,Z4906,(R Z7769 u99 99),Z989⟩,⟨(R u32 Z1633 32),Z5466,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6360,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3204 118),Z7118,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3515,Z7412,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u32 Z1210 32),Z5077,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1958 118),Z5703,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2648,Z6553,Z2648,Z2648⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3706,(R Z7531 u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨Z1388,Z5219,Z1388,Z1388⟩,⟨(R (R Z2134 u73 73) u97 97),Z5871,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2891,Z6895,Z2891,Z2891⟩⟩,⟨⟨Z721,Z3885,Z7644,Z721⟩,⟨Z1518,Z5382,Z1518,Z1518⟩,⟨(R u112 Z2279 112),Z6193,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3073,Z7045,Z3073,Z3073⟩⟩,⟨⟨Z1028,Z4923,Z7799,Z1028⟩,⟨(R u96 Z1651 96),Z5498,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6396,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7139 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3560,Z7430,(R u69 Z281 69)⟩,⟨(R u96 Z1247 96),Z5110,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨(R Z2679 u115 115),(R Z6588 u99 99),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3764,Z7568,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1408,Z5258,Z1408,Z1408⟩,⟨Z2166,Z6053,Z2166,Z2166⟩,⟨Z2965,Z6948,Z2965,Z2965⟩⟩,⟨⟨Z774,Z4751,Z7665,Z774⟩,⟨(R u96 Z1556 96),Z5411,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6302,Z2314,Z2314⟩,⟨(R u53 Z3114 53),Z7080,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z1095,Z4954,Z1095,Z1095⟩,⟨(R Z1759 u97 97),Z5587,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2436 112),Z6440,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,Z7160,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3617,Z7462,(R u69 Z329 69)⟩,⟨Z1315,Z5146,Z1315,Z1315⟩,⟨(R u48 Z2032 48),Z5768,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2778 118),Z6625,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z634,Z3843,Z7596,Z634⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2188,Z6102,Z2188,Z2188⟩,⟨Z2995,Z6979,Z2995,Z2995⟩⟩,⟨⟨Z924,Z4782,(R Z7697 u99 99),Z924⟩,⟨Z1598,Z5437,Z1598,Z1598⟩,⟨Z2341,Z6324,Z2341,Z2341⟩,⟨(R Z3156 u117 117),Z7100,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u118 Z1140 118),Z5006,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1844 u4 4),Z5640,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2471 48),Z6477,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3418,Z7219,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3465,(R Z7264 u99 99),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨Z1929,Z5686,Z1929,Z1929⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u68 Z392 68),Z3672,Z7508,(R u68 Z392 68)⟩,⟨Z1352,Z5202,Z1352,Z1352⟩,⟨Z2083,Z5847,Z2083,Z2083⟩,⟨(R (R Z2834 u115 115) u117 117),Z6708,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z692,Z3873,Z7630,Z692⟩,⟨Z1502,Z5352,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z6156,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3041,(R Z7008 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R Z1010 u4 4),Z4911,(R Z7774 u99 99),(R Z1010 u4 4)⟩,⟨(R u32 Z1638 32),Z5474,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),(R Z6365 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3225,Z7122,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z247,Z3522,Z7416,Z247⟩,⟨(R u32 Z1218 32),Z5090,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1967 118),Z5707,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2665,Z6561,Z2665,Z2665⟩⟩,⟨⟨Z504,Z3716,(R Z7536 u99 99),Z504⟩,⟨Z1395,Z5226,Z1395,Z1395⟩,⟨Z2139,Z5930,Z2139,Z2139⟩,⟨(R u113 Z2928 113),Z6900,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z739,Z4736,Z7651,Z739⟩,⟨(R u32 Z1522 32),Z5389,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z6205,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3078,Z7052,Z3078,Z3078⟩⟩,⟨⟨(R u68 Z1034 68),Z4928,Z7812,(R u68 Z1034 68)⟩,⟨(R u96 Z1655 96),Z5507,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z6404,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7144 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3572,(R Z7435 u99 99),Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5122,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2002,Z5745,Z2002,Z2002⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z6596 u99 99),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z3799,Z7572,(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1419 32),Z5262,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨Z2973,Z6961,Z2973,Z2973⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4763,Z7672,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1560 96),Z5417,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6309,Z2319,Z2319⟩,⟨(R Z3128 u57 57),Z7085,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z1121 u54 54),Z4979,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5601,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),Z6453,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3375,Z7169,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z336,Z3632,Z7467,Z336⟩,⟨Z1327,Z5162,Z1327,Z1327⟩,⟨(R u48 Z2041 48),Z5775,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6641,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3850,(R Z7601 u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z6120,Z2201,Z2201⟩,⟨Z3005,Z6984,Z3005,Z3005⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4808,(R Z7704 u99 99),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1602 96),Z5442,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z6338,Z2345,Z2345⟩,⟨(R Z3179 u54 54),Z7105,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1160,Z5015,Z1160,Z1160⟩,⟨(R u68 Z1860 68),Z5651,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2475 112),Z6484,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,Z7225,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3491,Z7282,(R u68 (R Z192 u67 67) 68)⟩,⟨Z1196,Z5065,Z1196,Z1196⟩,⟨Z1946,Z5693,Z1946,Z1946⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6530,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z471,Z3680,Z7512,Z471⟩,⟨Z1356,Z5209,Z1356,Z1356⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5857,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6887,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z702,Z3877,Z7635,Z702⟩,⟨Z1509,Z5362,Z1509,Z1509⟩,⟨(R u48 Z2255 48),Z6160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3049 u115 115),Z7015,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u68 Z1018 68),Z4915,(R Z7781 u99 99),(R u68 Z1018 68)⟩,⟨(R u96 Z1643 96),Z5480,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6376,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3235,Z7127,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z267,Z3533,Z7421,Z267⟩,⟨(R u96 Z1232 96),Z5095,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,Z5716,Z1977,Z1977⟩,⟨Z2671,(R Z6570 u99 99),Z2671,Z2671⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3741,Z7540,(R (R Z509 u66 66) u73 73)⟩,⟨Z1399,Z5237,Z1399,Z1399⟩,⟨Z2146,Z6029,Z2146,Z2146⟩,⟨(R u113 Z2936 113),Z6907,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z747 u11 11),Z4742,(R Z7656 u99 99),(R Z747 u11 11)⟩,⟨(R u32 Z1532 32),Z5398,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,Z6221,Z2300,Z2300⟩,⟨Z3100,Z7071,Z3100,Z3100⟩⟩,⟨⟨Z1044,Z4933,Z7822,Z1044⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z6414 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z300,Z3591,(R Z7453 u99 99),Z300⟩,⟨Z1293,Z5137,Z1293,Z1293⟩,⟨Z2019,Z5749,Z2019,Z2019⟩,⟨(R (R u53 Z2705 53) u54 54),(R Z6600 u99 99),(R (R u53 Z2705 53) u54 54),(R (R u53 Z2705 53) u54 54)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z3826,Z7577,(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1426 32),Z5266,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2180,(R Z6066 u99 99),Z2180,Z2180⟩,⟨Z2985,Z6965,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4771,Z7683,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1575 32),Z5427,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R Z6314 u99 99),Z2329,Z2329⟩,⟨Z3138,Z7089,Z3138,Z3138⟩⟩,⟨⟨(R u118 Z1128 118),Z4984,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u3 Z1783 3),Z5611,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2462 48),(R Z6459 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,Z7189,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3639,Z7489,(R Z351 u67 67)⟩,⟨Z1335,Z5183,Z1335,Z1335⟩,⟨(R u48 Z2048 48),Z5787,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z2789 53),Z6650,(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨(R u69 Z653 69),Z3856,Z7605,(R u69 Z653 69)⟩,⟨Z1480,Z5314,Z1480,Z1480⟩,⟨(R Z2211 u11 11),Z6129,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6989,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z942 3),Z4868,Z7709,(R u3 Z942 3)⟩,⟨(R u96 Z1606 96),Z5449,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z6346,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3184 u54 54),(R Z7109 u99 99),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1173,Z5028,Z1173,Z1173⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z6490,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,Z7231,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3509,Z7403,(R u69 (R u65 Z227 65) 69)⟩,⟨Z1200,Z5069,Z1200,Z1200⟩,⟨(R u118 Z1953 118),Z5699,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2628,Z6541,Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3699,Z7519,(R (R Z480 u2 2) u9 9)⟩,⟨Z1360,Z5214,Z1360,Z1360⟩,⟨Z2115,Z5865,Z2115,Z2115⟩,⟨Z2865,Z6891,Z2865,Z2865⟩⟩,⟨⟨Z714,Z3881,Z7640,Z714⟩,⟨Z1514,Z5375,Z1514,Z1514⟩,⟨(R u112 Z2269 112),Z6180,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3054,Z7040,Z3054,Z3054⟩⟩,⟨⟨(R u68 Z1023 68),Z4919,(R Z7792 u99 99),(R u68 Z1023 68)⟩,⟨(R u96 Z1647 96),Z5488,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,Z6388,Z2399,Z2399⟩,⟨Z3260,Z7134,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3553,(R Z7425 u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5101,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1992,Z5724,Z1992,Z1992⟩,⟨(R Z2675 u115 115),(R Z6576 u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z3760,Z7545,(R u75 Z548 75)⟩,⟨(R u75 Z1403 75),Z5242,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2158,Z6042,Z2158,Z2158⟩,⟨Z2946,Z6916,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z762 75),Z4746,Z7660,(R u75 Z762 75)⟩,⟨(R u96 Z1546 96),Z5403,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z6293,Z2310,Z2310⟩,⟨Z3105,Z7075,Z3105,Z3105⟩⟩,⟨⟨(R u69 Z1071 69),Z4940,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5550,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6420,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z309,Z3613,(R Z7458 u99 99),Z309⟩,⟨(R (R Z1305 u73 73) u81 81),Z5141,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2027,Z5762,Z2027,Z2027⟩,⟨(R u118 Z2774 118),Z6613,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z618,Z3830,(R Z7588 u99 99),Z618⟩,⟨(R u96 Z1440 96),Z5278,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2184,Z6088,Z2184,Z2184⟩,⟨Z2989,(R Z6973 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4776,Z7687,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1579 32),Z5433,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6318,Z2335,Z2335⟩,⟨Z3150,Z7094,Z3150,Z3150⟩⟩,⟨⟨(R u118 Z1134 118),Z4995,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1821,Z5625,Z1821,Z1821⟩,⟨(R u48 Z2466 48),Z6465,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R Z7206 u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),Z3652,Z7495,(R Z375 u4 4)⟩,⟨Z1339,Z5189,Z1339,Z1339⟩,⟨(R u112 Z2064 112),Z5813,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,Z6668,Z2797,Z2797⟩⟩,⟨⟨(R u69 Z664 69),Z3860,Z7610,(R u69 Z664 69)⟩,⟨Z1485,Z5336,Z1485,Z1485⟩,⟨(R u75 Z2225 75),(R Z6136 u99 99),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3026,Z6998,Z3026,Z3026⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4902,(R Z7733 u99 99),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1628 32),Z5458,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6356,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u118 Z3193 118),Z7114,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1180,Z5048,Z1180,Z1180⟩,⟨(R u53 Z1885 53),Z5665,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u112 Z2483 112),Z6496,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R Z7239 u99 99),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35048 ok35048)
